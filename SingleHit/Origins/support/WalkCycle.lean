import WalkBalance
namespace Wedge.Walk
open Single Ledger

variable {o : Nat → Prop} {p q u v w n m i k N : Nat}

def Dot (o : Nat → Prop) (u w n : Nat) := Red o u w n ∨ Blue o u w n

theorem move (s : Only o p q u v w) (l : q≤n) (x : Dot o u w n) :
    Blue o u w (n+(u+w)) ∨ Red o u w (n+(v+w)) := by
  rcases x with h|h
  · exact moveRed s l h
  have e (j : Nat) (k : q≤j) : Blue o u w j ↔ Red o v w (j+u) := by
    rw [Blue,Red,show j+u+(v+w)=j+w+(u+v) by omega,s.per _ (by omega)]
  rcases moveRed s.swap (by omega) ((e n l).mp h) with a|a
  · right
    obtain ⟨g,d⟩ := a
    rw [show n+u+(v+w)+v=n+(v+w)+(u+v) by omega,s.per _ (by omega)] at g
    exact ⟨g,by rwa [show n+(v+w)+(u+w)=n+u+(v+w)+w by omega]⟩
  left
  exact (e _ (by omega)).mpr (by rwa [show n+(u+w)+u=n+u+(u+w) by omega])

theorem unique (s : Only o p q u v w) (y : Red o u w n) (z : Blue o u w n) : False :=
  s.tri.law.push _ y.1 z.1

theorem same (s : Only o p q u v w) (l : q≤n) (k : q≤m) (e : n%p=m%p) :
    (Red o u w n ↔ Red o u w m) ∧ (Blue o u w n ↔ Blue o u w m) := by
  refine ⟨redMod s.stage.per l k e,?_⟩
  have z (d : Nat) (h : 0<d) : o (n+d)=o (m+d) :=
    Lift.Merge.tailResidue (q:=q) (s.stage.per.later (by omega)) (by omega)
      (by omega) (Lift.Merge.plusMod d e)
  rw [Blue,Blue,z _ s.pu,z _ s.pw]

def span (E F l t : Nat) := t*F+(l-t)*E

structure Loop (o : Nat → Prop) (p q u v w N : Nat) (f z : Nat → Nat) : Prop where
  pos : 0<N
  size : N≤p
  per : Period z 0 N
  phase : ∀ i, f (i+N)%p=f i%p
  late : ∀ i, q≤f i
  color : ∀ i, (z i=0 ∧ Blue o u w (f i)) ∨ (z i=1 ∧ Red o u w (f i))
  step : ∀ i, f (i+1)=f i+(if z (i+1)=0 then u+w else v+w)

theorem loopExists (s : Only o p q u v w) : ∃ N f z, Loop o p q u v w N f z := by
  classical
  obtain ⟨r,l,b⟩ := (s.both q (by omega)).1
  let f : Nat → Nat := Nat.rec r (fun _ x => if Blue o u w (x+(u+w)) then x+(u+w) else x+(v+w))
  have eq (i : Nat) : f (i+1) =
      if Blue o u w (f i+(u+w)) then f i+(u+w) else f i+(v+w) := rfl
  have ok (i : Nat) : q≤f i ∧ Dot o u w (f i) := by
    induction i with
    | zero => exact ⟨l,.inl b⟩
    | succ i ih =>
      rw [eq]
      split
      next h => exact ⟨by omega,.inr h⟩
      next h => exact ⟨by omega,.inl ((move s ih.1 ih.2).resolve_left h)⟩
  have rep : ∃ i j, i<j ∧ j≤p ∧ f i%p=f j%p := by
    apply Classical.byContradiction
    intro h
    have := Lift.Merge.cap (p+1) p (fun i => f i%p)
      (fun _ _ => Nat.mod_lt _ s.stage.1) (by
        intro i j a d e
        rcases Nat.lt_trichotomy i j with x|x|x
        · exact False.elim (h ⟨i,j,x,by omega,e⟩)
        · exact x
        exact False.elim (h ⟨j,i,x,by omega,e.symm⟩))
    omega
  obtain ⟨i,j,y,t,h⟩ := rep
  let N := j-i
  let F := fun n => f (i+n)
  let z := fun n => if Blue o u w (F n) then 0 else 1
  have later (n : Nat) : q≤F n := (ok _).1
  have nxt (n : Nat) : F (n+1) =
      if Blue o u w (F n+(u+w)) then F n+(u+w) else F n+(v+w) := eq _
  have phase (n : Nat) : F (n+N)%p=F n%p := by
    induction n with
    | zero => unfold F N;rw [Nat.zero_add,Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt y),h]
    | succ n ih =>
      have := later (n+N)
      have := later n
      rw [Nat.add_right_comm n 1 N,nxt,nxt,propext (same s (by omega) (by omega)
        (Lift.Merge.plusMod (u+w) ih)).2]
      split <;> exact Lift.Merge.plusMod _ ih
  refine ⟨N,F,z,by unfold N;omega,by unfold N;omega,?_,phase,later,?_,?_⟩
  · intro n _
    unfold z
    rw [propext (same s (later _) (later _) (phase n)).2]
  · intro n
    have u1 : Dot o u w (F n) := (ok _).2
    unfold z
    split
    next a => exact .inl ⟨rfl,a⟩
    next a => exact .inr ⟨rfl,u1.resolve_right a⟩
  intro n
  unfold z
  rw [nxt]
  split
  next a => rfl
  next a =>
    have x := (move s (later n) ((ok (i+n)).2)).resolve_left a
    rw [ite_eq_right (unique s x),ite_eq_right (by decide : (1:Nat)≠0)]

end Wedge.Walk
