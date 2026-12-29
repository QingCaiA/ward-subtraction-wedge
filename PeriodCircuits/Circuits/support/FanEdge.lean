import FanPeriod

namespace Wedge.Fan
variable {f : Fan} {j i p q Q : Nat}

theorem endBand (h : f.T≤j) (l : i<f.W) :
    f.band j i ↔ f.z≤i%f.r := by
  have := f.geo
  have r : 0<f.r := by omega
  have e := Nat.div_add_mod' i f.r
  have d := Nat.mod_lt i r
  constructor
  · rintro ⟨n,_,_,a,b⟩
    have u : i/f.r<n := Nat.lt_of_mul_lt_mul_right (by omega : i/f.r*f.r<n*f.r)
    have c := Nat.mul_le_mul_right f.r u
    rw [Nat.succ_mul] at c
    omega
  intro m
  have a : i/f.r<f.h := by
    by_cases k : i/f.r<f.h
    · exact k
    have := Nat.mul_le_mul_right f.r (show f.h≤i/f.r by omega);omega
  refine ⟨i/f.r+1,Nat.succ_pos _,Nat.le_trans (Nat.mul_le_mul_right _ a) h,?_,?_⟩ <;>
    rw [Nat.succ_mul] <;> omega

theorem flatWord (s : f.s=0) (h : f.endRow≤j) (l : i<f.W) :
    f.O (j*f.H+i) ↔ i%f.r<f.z := by
  have := f.geo
  have x := f.atA j (firstCell l)
  rw [Nat.zero_mul,Nat.zero_add,Nat.add_zero,(flat s (by omega : f.T≤j) l).1,
    endBand (Nat.le_refl _) l, Nat.not_le] at x
  exact x

theorem edgeWord (d : f.r=2*f.x+f.s) (u : f.h=2) (h : f.endRow≤j) (l : i<f.W) :
    f.O (j*f.H+i) ↔ i<f.x ∨ (f.r≤i ∧ i<f.r+f.x) ∨ 2*f.r≤i := by
  have g := f.geo
  rw [u] at g
  have x := f.atA j (firstCell l)
  rw [Nat.zero_mul,Nat.zero_add,Nat.add_zero,U,D,narrowBand (by omega)] at x
  rw [x]
  unfold first second
  omega

theorem edgeFirst (e : ¬f.interior) (h : f.endRow≤j) (l : i<f.W) (y : f.O (j*f.H+i)) :
    f.O (j*f.H+i+(f.a+f.b)) := by
  have g := f.geo
  unfold interior at e
  have d : f.r=2*f.x+f.s := by omega
  have u : f.z+i<f.W ∧ f.band (j+(f.k-1)) (f.z+i) ∨
      f.W≤f.z+i ∧ f.first (f.z+i-f.W) := by
    by_cases s : f.s=0
    · left
      have a := (flatWord s h l).mp y
      have z := Nat.div_add_mod' i f.r
      have v : i/f.r<f.h := (Nat.div_lt_iff_lt_mul (by omega : 0<f.r)).mpr (by omega)
      have w := Nat.mul_le_mul_right f.r v
      rw [Nat.succ_mul] at w
      refine ⟨by omega, i/f.r+1,Nat.succ_pos _,?_,?_,?_⟩
      · exact Nat.le_trans (Nat.mul_le_mul_right _ v) (by omega : f.h*f.k≤j+(f.k-1))
      · rw [Nat.succ_mul];omega
      rw [Nat.succ_mul];omega
    have t : f.h=2 := by omega
    have z := (edgeWord d t h l).mp y
    rw [t] at g
    by_cases b : f.z+i<f.W
    · left
      exact ⟨b,(narrowBand (by omega)).mpr (by omega)⟩
    right
    unfold first;omega
  rw [show j*f.H+i+(f.a+f.b)=j*f.H+f.c+(f.a+i-f.W) by omega]
  rcases u with ⟨u,w⟩|⟨u,w⟩
  · have a := Nat.succ_mul (f.k-1) f.W
    rw [show (f.k-1).succ=f.k by omega] at a
    rw [show f.a+i-f.W=(f.k-1)*f.W+(f.z+i) by omega,
      f.atD _ (show f.cell (f.k-1) (f.z+i) from ⟨u,.inl (by omega)⟩)]
    exact .inl w
  rw [show f.a+i-f.W=f.k*f.W+(f.z+i-f.W) by omega,
    f.atD _ (show f.cell f.k (f.z+i-f.W) by unfold cell;omega)]
  exact .inr ⟨w,by omega⟩

theorem edgePeriod (u : ¬f.interior) (e : Exact f.a f.b f.c p q Q) :
    p ∣ f.a+f.b ∧ p ∣ f.W := by
  have := f.geo
  have v : Period f.O (f.endRow*f.H) f.H := f.sharp.1.later f.startLe
  have a : Period f.O (f.endRow*f.H) (f.a+f.b) := by
    apply Period.stepClosed (by omega : 0<f.H) v
    intro n l y
    apply Classical.byContradiction
    intro x
    have b := f.phase n l ⟨y,x⟩
    have z := edgeFirst u ((Nat.le_div_iff_mul_le (by omega : 0<f.H)).mpr l) b
    rw [Nat.div_add_mod'] at z
    exact x (z y)
  have d := (((e.2 _ _ (by omega : 0<f.a+f.b)).1).mp a).1
  exact ⟨d,by rw [show f.W=f.H-(f.a+f.b) by omega];exact Nat.dvd_sub (f.commonStart e).1 d⟩

theorem alongRow (e : Exact f.a f.b f.c p q Q) (i : Nat) (d : Nat) (t : p ∣ d) :
    f.O (f.endRow*f.H+i+d)=f.O (f.endRow*f.H+i) := by
  obtain ⟨k,b⟩ := t
  have h : Period f.O q p := ((e.2 q p e.1).1).mpr ⟨Nat.dvd_refl _,by omega⟩
  rw [b,Nat.mul_comm p]
  exact h.mul k _ (by have := f.startLe;have := (f.commonStart e).2;omega)

theorem otherEdge (u : ¬f.interior) (e : Exact f.a f.b f.c p q Q) (s : 0<f.s) :
    ¬p ∣ f.b+f.c := by
  have g := f.geo
  unfold interior at u
  have v : f.h=2 := by omega
  have d : f.r=2*f.x+f.s := by omega
  rw [v] at g
  have w := (edgePeriod u e).2
  intro t
  have z : p ∣ f.r := by
    rw [show f.r=f.b+f.c-f.H-f.k*f.W by omega]
    exact Nat.dvd_sub (Nat.dvd_sub t (f.commonStart e).1) (Nat.dvd_mul_left_of_dvd w f.k)
  have b : p ∣ f.r-f.s := by
    rw [show f.r-f.s=3*f.r-f.W by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd z _) w
  have x := alongRow e 0 _ b
  rw [Nat.add_zero] at x
  have a := edgeWord d v (Nat.le_refl f.endRow) (by omega : 0<f.W)
  have c := edgeWord d v (Nat.le_refl f.endRow) (by omega : f.r-f.s<f.W)
  rw [Nat.add_zero] at a
  rw [x,a] at c
  omega

theorem axisR (u : ¬f.interior) (e : Exact f.a f.b f.c p q Q) (s : f.s=0) :
    p ∣ f.r := by
  have := f.geo
  have w := (edgePeriod u e).2
  have y : Period f.O (f.endRow*f.H) f.W := by
    apply ((e.2 _ _ (by omega : 0<f.W)).1).mpr
    exact ⟨w,by have := f.startLe;have := (f.commonStart e).2;omega⟩
  have get (i : Nat) : f.O (f.endRow*f.H+i) ↔ i%f.r<f.z := by
    have z := y.mul (i/f.W) (f.endRow*f.H+i%f.W) (by omega)
    rw [Nat.add_assoc, Nat.mul_comm (i/f.W),Nat.mod_add_div] at z
    rw [z,flatWord s (Nat.le_refl _) (Nat.mod_lt _ (by omega))]
    have dr : f.r ∣ f.W := ⟨f.h,by rw [Nat.mul_comm];omega⟩
    rw [Nat.mod_mod_of_dvd _ dr]
  have r : Period f.O (f.endRow*f.H) f.r := by
    intro n l
    rw [show n=f.endRow*f.H+(n-f.endRow*f.H) by omega,Nat.add_assoc]
    apply propext
    rw [get,get,Nat.add_mod_right]
  exact (((e.2 _ _ (by omega : 0<f.r)).1).mp r).1

end Wedge.Fan

