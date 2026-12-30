import Residues

namespace Wedge.Param
variable (w : Param)
set_option maxHeartbeats 3500000

theorem firstA :
    w.ruleA (voidRow) (w.grow 0) := by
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
    simp only [voidRow, grow, growA, U, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x-w.y) w.multiple
    simp only [voidRow, grow, growA, U, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.strip w.L (t) w.multiple
    have f4 := w.strip w.W t (Nat.dvd_refl _)
    simp only [voidRow, grow, growA, U, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.strip w.L (t) w.multiple
    have f4 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [voidRow, grow, growA, U, mex3]
    grind (splits := 85) -ring only

theorem firstB :
    w.ruleB (voidRow) (w.grow 0) := by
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
    simp only [voidRow, grow, growA, growB, U, V, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.offset t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := w.strip w.W t (Nat.dvd_refl _)
    simp only [voidRow, grow, growA, growB, U, V, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.offset t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [voidRow, grow, growA, growB, U, V, mex3]
    grind (splits := 85) -ring only

theorem firstC :
    w.ruleC (voidRow) (w.grow 0) := by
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
    simp only [grow, growA, growB, growC, U, V, Z, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.ahead t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [voidRow, grow, growA, growB, growC, U, V, Z, mex3]
    grind (splits := 85) -ring only

end Wedge.Param
