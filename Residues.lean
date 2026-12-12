import Rows

namespace Wedge.Param
variable (w : Param)

theorem multiple : w.W ∣ w.L := Nat.dvd_mul_left _ _

theorem strip (m t : Nat) (hd : w.W ∣ m) :
    (m ≤ t → t < m+w.W → t % w.W = t-m) ∧
    (t < m → m ≤ t+w.W → t % w.W = t+w.W-m) := by
  have h : ∀ u, m ≤ u → u < m+w.W → u % w.W = u-m := by
    intro u h₁ h₂
    have e := Nat.add_mod (u-m) m w.W
    rw [Nat.sub_add_cancel h₁, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt (show u-m < w.W by omega)] at e
    exact e
  refine ⟨h t, fun h₁ h₂ => ?_⟩
  have p := h (t+w.W) h₂ (by omega)
  rwa [Nat.add_mod_right] at p

theorem behind (t : Nat) :
    w.W ≤ t → (t-w.x-w.y) % w.W = t % w.W ∧ (t-w.y-w.x) % w.W = t % w.W := by
  intro ht
  have e := Nat.add_mod_right (t-w.W) w.W
  rw [Nat.sub_add_cancel ht] at e
  have := w.size
  rw [show t-w.x-w.y = t-w.W by omega, show t-w.y-w.x = t-w.W by omega]
  exact ⟨e.symm,e.symm⟩

theorem offset (t : Nat) (ht : w.x ≤ t) :
    (w.x ≤ t % w.W → (t-w.x) % w.W = t % w.W - w.x) ∧
    (t % w.W < w.x → (t-w.x) % w.W = t % w.W + w.y) := by
  have := w.size
  have e := Nat.add_mod (t-w.x) w.x w.W
  rw [Nat.sub_add_cancel ht, Nat.mod_eq_of_lt (show w.x < w.W by have := w.hy; omega)] at e
  have z := Nat.mod_lt (t-w.x) (show 0 < w.W by have := w.hy; omega)
  by_cases h : (t-w.x)%w.W+w.x < w.W
  · rw [Nat.mod_eq_of_lt h] at e
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : w.W ≤ (t-w.x)%w.W+w.x),
        Nat.mod_eq_of_lt (by omega : (t-w.x)%w.W+w.x-w.W < w.W)] at e
    omega

theorem ahead (t : Nat) (ht : w.y ≤ t) :
    (t+w.x)%w.W = (t-w.y)%w.W ∧
    (t % w.W < w.y → (t-w.y)%w.W = t%w.W+w.x) ∧
    (w.y ≤ t % w.W → (t-w.y)%w.W = t%w.W-w.y) := by
  have := w.size
  have e := Nat.add_mod_right (t-w.y) w.W
  rw [show t-w.y+w.W = t+w.x by omega] at e
  have f := Nat.add_mod t w.x w.W
  rw [Nat.mod_eq_of_lt (show w.x < w.W by have := w.hy; omega),e] at f
  have z := Nat.mod_lt t (show 0 < w.W by have := w.hy; omega)
  refine ⟨e, ?_⟩
  by_cases h : t%w.W+w.x < w.W
  · rw [Nat.mod_eq_of_lt h] at f
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : w.W ≤ t%w.W+w.x),
        Nat.mod_eq_of_lt (by omega : t%w.W+w.x-w.W < w.W)] at f
    omega

end Wedge.Param
