import SingleMain

namespace Wedge.Single
open Lift Lift.Merge

variable {o : Nat → Prop} {q p u v w n m i : Nat}

theorem redLink (h : Only o p q u v w) (r : Red o u w n) :
    o (n+(u+w-v)) :=
  Classical.byContradiction fun z => r.2 ((h.tri.swap.along r.1).mpr z)

/-- A red mark either meets blue at the other sum or continues in the remaining direction. -/
theorem moveRed (h : Only o p q u v w) (l : q≤n) (r : Red o u w n) :
    Blue o u w (n+(u+w)) ∨ Red o u w (n+(v+w)) := by
  have y := redLink h r
  have := h.tri.te
  by_cases z : o (n+2*w)
  · left
    constructor
    · rw [show n+(u+w)+u=n+(u+w-v)+(u+v) by omega,h.per _ (by omega)]
      exact y
    rw [show n+(u+w)+w=n+2*w+u by omega]
    exact h.tri.law.push _ z
  right
  constructor
  · exact (h.tri.along r.1).mpr (fun b => z (h.tri.square l r.1 b y))
  rw [show n+(v+w)+(u+w)=n+2*w+(u+v) by omega,h.per _ (by omega)]
  exact z

theorem turnAtSum (h : Only o p q u v w) (N : Nat) :
    ∃ n, q≤n ∧ N≤n ∧ Red o u w n ∧ Blue o u w (n+(u+w)) := by
  obtain ⟨t,lo,r⟩ := (h.both (N+q) (by omega)).1
  apply Classical.byContradiction
  intro bad
  have chain (j : Nat) : Red o u w (t+j*(v+w)) := by
    induction j with
    | zero => simpa using r
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (moveRed h (by omega) ih).resolve_left (fun z => bad ⟨_,by omega,by omega,ih,z⟩)
  exact h.noColumn (by omega : q≤t) (fun i => (chain i).1)

theorem residuesDistinct (h : Only o p q u v w) : (u+w)%p ≠ (v+w)%p := by
  intro eq
  obtain ⟨n,l,r⟩ := (h.both q (by omega)).1
  have s := Nat.div_add_mod' (u+w) p
  have t := Nat.div_add_mod' (v+w) p
  have d := Nat.dvd_sub (Nat.dvd_add h.hit (Nat.dvd_mul_left p ((u+w)/p)))
    (Nat.dvd_mul_left p ((v+w)/p))
  have : p ∣ u+u := by
    rwa [show u+v+(u+w)/p*p-(v+w)/p*p=u+u by omega] at d
  have v1 := (h.stage.2 q _ (by have := h.pu;omega : 0<u+u)).mpr ⟨this,by omega⟩
  exact r.gap h l (by rw [Nat.add_assoc,v1 _ l];exact r.1)

theorem redMod (h : Period o q p) (l : q≤n) (k : q≤m) (e : n%p=m%p) :
    Red o u w n ↔ Red o u w m := by
  have d := Int.dvd_sub (Int.ofNat_dvd.mpr (Nat.dvd_mul_left p (n/p)))
    (Int.ofNat_dvd.mpr (Nat.dvd_mul_left p (m/p)))
  have := Nat.div_add_mod' n p
  have := Nat.div_add_mod' m p
  have y : (p:Int) ∣ (n:Int)-m := by
    rwa [show (↑(n/p*p):Int)-↑(m/p*p)=(n:Int)-m by omega] at d
  unfold Red
  rw [periodEq h l k y,periodEq h (by omega : q≤n+(u+w)) (by omega : q≤m+(u+w))
    (by rwa [show (↑(n+(u+w)):Int)-↑(m+(u+w))=(n:Int)-m by omega])]

theorem residualContacts (h : Only o p q u v w) :
    let l := (u+w)%p
    0<l ∧ l<p ∧ NearMark o q u w l ∧ NearMark o q u w (p-l) := by
  intro l
  have lt : l<p := Nat.mod_lt _ h.stage.1
  have pos : 0<l := Nat.pos_of_ne_zero (fun e => h.miss1 (Nat.dvd_of_mod_eq_zero e))
  obtain ⟨n,lo,_,r,b⟩ := turnAtSum h 0
  have v1 := Nat.div_add_mod' (u+w) p
  have a : n+(u+w)-l=n+(u+w)/p*p := by unfold l;omega
  have d : (n+(u+w)-l)%p=n%p := by rw [a,Nat.add_mul_mod_self_right]
  have d' : (n+(u+w)+(p-l))%p=n%p := by
    rw [show n+(u+w)+(p-l)=n+(u+w)/p*p+p by omega,Nat.add_mod_right,Nat.add_mul_mod_self_right]
  refine ⟨pos,lt,⟨false,n+(u+w),by omega,b,(redMod h.stage.per (by omega) lo d).mpr r⟩,
    true,n+(u+w)+(p-l),by omega,(redMod h.stage.per (by omega) lo d').mpr r,?_⟩
  rwa [Nat.add_sub_cancel]

end Wedge.Single
