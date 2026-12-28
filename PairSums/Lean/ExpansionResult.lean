import LocalSigns
namespace Wedge.Stretch
open Lift Lift.Merge
variable {s : Seed} {f : Nat → Nat} {a b c p q u v w U V W n : Nat} {o : Nat → Prop}

theorem arrowShift {d : Nat} (per : Period o q d) (l : q<n) (g : Arrow o u v w n) :
    Arrow o u v w (n+d) := by
  have e (i : Nat) : jump o (n+d+i) = jump o (n+i) := by
    rw [show n+d+i=n+i+d by omega,jumpPer per _ (by omega)]
  unfold Arrow
  rwa [jumpPer per _ l,per _ (by omega),e,e,e]

theorem soloMinimum {d : Nat} (l : q<n) (a : Solo o p u v w n) (d0 : 0<d)
    (r : Period o q d) : p≤d :=
  Nat.le_of_not_gt (fun x => a.2 _ d0 x (arrowShift r l a.1))

theorem carrySolo (e : Expansion s f a b c p)
    (bl : Blocks (loss s.a s.b s.c) (loss a b c) f) (k : Along s f u v w U V W)
    (z : Solo (loss s.a s.b s.c) s.p u v w n) : Solo (loss a b c) p U V W (f n) := by
  refine ⟨(carryArrow e.map bl k z.1.1).mpr z.1,?_⟩
  intro i l t a1
  obtain ⟨m,eq,x⟩ := bl.only e.map a1.1
  rw [eq,carryArrow e.map bl k x] at a1
  have y := e.map.mono m n
  have j := e.map.mono (n+s.p) m
  rw [e.addP] at j
  apply z.2 (m-n) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega : n≤m)]

def Arrangement (a b c u v w : Nat) :=
  (u=a ∧ v=b ∧ w=c) ∨ (u=a ∧ v=c ∧ w=b) ∨
  (u=b ∧ v=c ∧ w=a) ∨ (u=c ∧ v=a ∧ w=b)

theorem lockMinimum (h : region a b c) (z : Arrangement a b c U V W)
    (r : Period (loss a b c) q (U+V)) (l : q<n) (k : ClosedPair (loss a b c) U V W n)
    (d : Nat) (t : Period (loss a b c) q d) : U+V≤d ∨ d=0 := by
  obtain ⟨g,rfl,rfl,rfl,sm,_⟩ := Single.setup h (allInputs _ _ _ h).1
  have ab := g.hb
  have bc := g.hc
  have j : Trio g U V W := by
    unfold Arrangement at z
    constructor <;> (try unfold Dir) <;> omega
  have v := forceShift sm j (jumpPer r) l k (jumpPer t)
  by_cases e : d=0
  · exact .inr e
  exact .inl (Nat.le_of_dvd (by omega) v)

theorem lifted (bs : s.Base) (e : Expansion s f a b c p)
    (h : region a b c) (z : Arrangement a b c U V W) (eq : p=U+V)
    (k : Along s f u v w U V W)
    (good : s.lockTest u v w n=true ∨ s.soloTest u v w n=true) :
    Exact a b c p (f s.q) (f s.Q) := by
  obtain ⟨_,_,p1,p2,p3,_⟩ := Ledger.setup h (allInputs _ _ _ h).1
  have gt : 0<p := by unfold Arrangement at z;omega
  have sg := sgBlocks e.map bs.pa bs.pb bs.pc p1 p2 p3 e.A e.B e.C
  have bl := lossBlocks sg
  have ot := bl.transport e.map e.addP bs.out
  refine exactFrom h gt ot (sg.transport e.map e.addP bs.sg) ?_
  intro d d0 per
  rcases good with g|g
  · obtain ⟨l,t⟩ := s.lockSpec bs g
    have r := ot.1
    rw [eq] at r ⊢
    exact (lockMinimum h z r (e.map.inc _ _ l) (carryLock e.map bl k t) d per).resolve_right (by omega)
  obtain ⟨l,t⟩ := s.soloSpec bs g
  exact soloMinimum (e.map.inc _ _ l) (carrySolo e bl k t) d0 per

theorem zoneTest {k : Nat} (k2 : 2≤k) (x : 2*a<b) (y : b<c) (g : 2*(b-2*a)<c-b)
    (lo : k*(c-b)+(b-2*a)<b-a) (hi : b-a<(k+1)*(c-b)) : region a b c := by
  have div : (b-a)/(c-b)=k := Nat.div_eq_of_lt_le (by omega) hi
  have t := Nat.div_add_mod' (b-a) (c-b)
  rw [div] at t
  unfold region
  rw [div]
  omega

end Wedge.Stretch
