import Residues

namespace Wedge.Param
variable (w : Param)
set_option maxHeartbeats 3500000

theorem movingA (m : Nat) (hd : w.W ∣ m) (hb : m+3*w.W ≤ w.L) :
    w.ruleA (w.grow m) (w.grow (m+w.W)) := by
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have htR := w.ht
  obtain ⟨hl, he, hw, _⟩ := w.size
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x-w.y) w.multiple
    have f3 := w.strip w.L (t+w.P-w.x) w.multiple
    simp only [grow, growA, growB, growC, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x-w.y) w.multiple
    simp only [grow, growA, growB, growC, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.strip w.L (t) w.multiple
    have f4 := w.strip w.W t (Nat.dvd_refl _)
    have f5 := w.strip m (t) hd
    have f6 := w.strip (m+w.W) (t) (Nat.dvd_add hd (Nat.dvd_refl _))
    simp only [grow, growA, growB, growC, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.strip w.L (t) w.multiple
    have f4 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [grow, growA, growB, growC, U, V, Z, mex3]
    grind (splits := 85) -ring only

theorem movingB (m : Nat) (hd : w.W ∣ m) (hb : m+3*w.W ≤ w.L) :
    w.ruleB (w.grow m) (w.grow (m+w.W)) := by
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have htR := w.ht
  obtain ⟨hl, he, hw, _⟩ := w.size
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x) w.multiple
    have f3 := w.strip w.L (t+w.P-w.x-w.x) w.multiple
    simp only [grow, growA, growB, growC, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.offset t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := w.strip w.W t (Nat.dvd_refl _)
    have f6 := w.strip m (t) hd
    have f7 := w.strip (m+w.W) (t) (Nat.dvd_add hd (Nat.dvd_refl _))
    simp only [grow, growA, growB, growC, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.offset t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [grow, growA, growB, growC, U, V, Z, mex3]
    grind (splits := 85) -ring only

theorem movingC (m : Nat) (hd : w.W ∣ m) (hb : m+3*w.W ≤ w.L) :
    w.ruleC (w.grow m) (w.grow (m+w.W)) := by
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have htR := w.ht
  obtain ⟨hl, he, hw, _⟩ := w.size
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x-w.y) w.multiple
    have f3 := w.strip w.L (t+w.P-w.y-w.x) w.multiple
    have f4 := Nat.mod_eq_of_lt (by omega : t+w.x < w.W)
    simp only [grow, growA, growB, growC, U, V, Z, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.ahead t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := w.strip w.W t (Nat.dvd_refl _)
    have f6 := w.strip m (t) hd
    have f7 := w.strip (m+w.W) (t) (Nat.dvd_add hd (Nat.dvd_refl _))
    have f8 := w.strip (m+2*w.W) (t) (Nat.dvd_add hd (Nat.dvd_mul_left _ _))
    simp only [grow, growA, growB, growC, U, V, Z, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.ahead t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [grow, growA, growB, growC, U, V, Z, mex3]
    grind (splits := 85) -ring only

end Wedge.Param
