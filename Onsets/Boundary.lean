import Lift
namespace Wedge.Lift
open Necklace
variable {o : Nat → Prop} {u v w p q n m : Nat}

def Enter (o : Nat → Prop) (u n : Nat) := ¬jump o n ∧ jump o (n+u)

theorem jumpPer (r : Period o q p) : Period (jump o) (q+1) p := by
  intro t l
  unfold jump old
  rw [r t (by omega),show t+p-1=t-1+p by omega,r _ (by omega),
    and_iff_right (by omega : 0<t+p),and_iff_right (by omega : 0<t)]

theorem enterPer (r : Period o q p) (u : Nat) : Period (Enter o u) (q+1) p := by
  intro t l
  unfold Enter
  rw [jumpPer r _ l,show t+p+u=t+u+p by omega,jumpPer r _ (by omega)]

theorem periodEq {f : Nat → Prop} (r : Period f q p) (a : q≤n) (b : q≤m)
    (d : (p:Int) ∣ (n:Int)-m) : f n = f m := by
  have aux {i j : Nat} (k : i≤j) (l : q≤i) (e : (p:Int) ∣ (j:Int)-i) : f j=f i := by
    rw [← Int.natCast_sub k,Int.ofNat_dvd] at e
    have := r.mul ((j-i)/p) _ l
    rwa [Nat.div_mul_cancel e,Nat.add_sub_of_le k] at this
  rcases Nat.le_total m n with y|y
  · exact aux y b d
  have e := Int.dvd_neg.mpr d
  rw [show -((n:Int)-m)=(m:Int)-n by omega] at e
  exact (aux y a e).symm

theorem entry (s : Stage o p q) (a : Triangle o q u v w)
    (pu : 0<u) (pv : 0<v) (pw : 0<w)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) :
    ∃ t, q+1≤t ∧ Enter o u t := by
  apply Classical.byContradiction
  intro none
  have per := jumpPer s.per
  have r : Period (fun n => ¬jump o n) (q+1) u :=
    Period.stepClosed s.1 (fun n l => congrArg Not (per n l))
      (fun n l x y => none ⟨n,l,x,y⟩)
  obtain ⟨i,h,z⟩ : ∃ i, q≤i ∧ o i := by
    by_cases j : o (q+u+v+w)
    · exact ⟨_,by omega,j⟩
    rcases (a.law _).mp j with x|x|x
    · exact ⟨_,by omega,x.2⟩
    · exact ⟨_,by omega,x.2⟩
    · exact ⟨_,by omega,x.2⟩
  obtain ⟨j,l,y,k⟩ := adjacent z (a.law.push _ z)
  have g := changeBlock a.law pu pv pw y k
  have b : Board o u v w := ⟨a.law,pu,pv,pw⟩
  have changes (t : Nat) : jump o (j+1+t*u) := by
    have e := r.mul t (j+1) (by omega)
    apply Classical.byContradiction
    change (¬jump o (j+1+t*u))=(¬jump o (j+1)) at e
    rw [e]
    intro c
    exact c (by simp [jump,old,y,k])
  have alternate (t : Nat) : read o (j+1) u (t+1) ↔ ¬read o (j+1) u t := by
    have t1 := changes (t+1)
    unfold Necklace.read
    rw [Nat.succ_mul,← Nat.add_assoc] at t1 ⊢
    exact b.opposite (e:=1) (.inl ⟨rfl,rfl⟩) (changes t) t1
  have pd : 0<D u v w := Nat.gcd_pos_of_pos_left _ (by omega)
  have f := (s.2 q _ pd).mpr ⟨Nat.dvd_gcd A B,Nat.le_refl _⟩
  have u2 : Period o (j+1) (2*u) := by
    intro t ht
    obtain ⟨m,_,e⟩ := blockOrbit a pu pv pw f (by omega : q≤j+1) g t ht
    have e0 := e 0
    simp only [Nat.zero_mul,Nat.add_zero] at e0
    rw [e 2,e0]
    exact propext (by rw [show m+2=m+1+1 by omega,alternate,alternate,Classical.not_not])
  have d := ((s.2 _ _ (by omega : 0<2*u)).mp u2).1
  have x := Nat.dvd_sub (Nat.dvd_add A B) d
  exact C (by rwa [show u+v+(u+w)-2*u=v+w by omega] at x)

theorem noLeft {i k : Int} (b : Board o u v w) (r : Period o q (D u v w))
    (l : q+1≤n) (y : Enter o u n) (x : X o u v w i (n+u))
    (d : (D u v w:Int) ∣ k-(i-1)) (z : X o u v w k m) : m≤q := by
  apply Nat.le_of_not_lt
  intro h
  have e := Int.dvd_sub (Int.dvd_add z.phase (Int.dvd_mul_of_dvd_left (c:=(u:Int)) d)) x.phase
  rw [Int.sub_mul,Int.sub_mul,Int.one_mul,Int.natCast_add,
    show (m:Int)-k*u+(k*u-(i*u-u))-(n+u-i*u)=m-n by omega] at e
  apply y.1
  rw [periodEq (jumpPer r) l h (by rw [← Int.neg_sub];exact Int.dvd_neg.mpr e)]
  exact z.changed b

theorem boundedEntry {i : Int} (b : Board o u v w) (r : Period o q (D u v w))
    (l : q+1≤n) (y : Enter o u n) (x : X o u v w i (n+u)) :
    -(q:Int)-D u v w≤i ∧ i≤q+1 := by
  have p : 0<D u v w := Nat.gcd_pos_of_pos_left _ (by have := b.pu;omega)
  constructor
  · apply Int.le_of_not_gt
    intro h
    obtain ⟨j,_,z⟩ := x.cross (i-1+D u v w) (by omega)
    have e := noLeft b r l y x (k:=i-1+D u v w)
      (by rw [show i-1+(D u v w:Int)-(i-1)=D u v w by omega];exact Int.dvd_refl _) z
    have := z.bounds b
    omega
  apply Int.le_of_not_gt
  intro h
  obtain ⟨j,_,z⟩ := x.cross (i-1) (by omega)
  have e := noLeft b r l y x (k:=i-1) (by simp) z
  have := z.bounds b
  omega

end Wedge.Lift
