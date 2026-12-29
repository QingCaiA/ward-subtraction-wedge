import OuterCut

namespace Wedge.Param
open Road Single Lift.Merge

variable (w : Param) {p q m : Nat}

theorem outerLimit (s : SoloCase w.play p q w.a w.c w.b m) :
    m*w.unitG≤w.W-min (2*w.x) w.r := by
  by_cases le : 2*w.x≤w.r
  · have e : w.c=w.b+w.W := by have := w.geometry;omega
    obtain ⟨n,l,h,x⟩ := offsetTrap s (.inr e) w.base
    have z := w.lateCapacity s l h x
    rw [Nat.min_eq_left le,show w.depth=w.x by unfold depth;omega] at *
    exact z
  rw [Nat.min_eq_right (by omega : w.r≤2*w.x)]
  have ga : w.unitG ∣ w.a := dirDiv s.trio.one
  have gb : w.unitG ∣ w.b := dirDiv s.trio.three
  have gc : w.unitG ∣ w.c := dirDiv s.trio.two
  have gw : w.unitG ∣ w.W := by rw [← w.geometry.2.2.2.2.2.1];exact Nat.dvd_sub gc gb
  have gr : w.unitG ∣ w.r := by
    rw [show w.r=w.P-w.k*w.W by have e : w.P=w.k*w.W+w.r := w.eq;omega,← w.geometry.2.2.2.2.2.2.1]
    exact Nat.dvd_sub (Nat.dvd_sub gb ga) (Nat.dvd_mul_left_of_dvd gw _)
  apply tipBound s.only s.swap.ratio gc ga gb s.gp (Nat.dvd_sub gw gr) (N:=w.base) w.r
  intro n b h
  obtain ⟨i,u,_,r⟩ := w.outerGate n b h
  unfold sourceC at u
  have t : w.r≤i := by omega
  exact ⟨i-w.r,by omega,by rwa [Nat.add_sub_cancel' t]⟩

end Wedge.Param
