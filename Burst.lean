import Residues

namespace Wedge.Param
variable (w : Param)
set_option maxHeartbeats 3500000

theorem burstA :
    w.ruleA (w.seam) (w.flash) := by
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  obtain ⟨hl, he, hw, _⟩ := w.size
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x-w.y) w.multiple
    have f3 := w.strip w.L (t+w.P-w.x) w.multiple
    simp only [seam, flash, seamC, flashA, endB, endC, gap, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x-w.y) w.multiple
    simp only [seam, flash, seamC, flashA, endB, endC, gap, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.strip w.L (t) w.multiple
    have f4 := w.strip w.W t (Nat.dvd_refl _)
    simp only [seam, flash, seamC, flashA, endB, endC, gap, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.strip w.L (t) w.multiple
    have f4 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [seam, flash, growA, seamC, flashA, endB, endC, gap, U, V, Z, mex3]
    grind (splits := 85) -ring only

theorem burstB :
    w.ruleB (w.seam) (w.flash) := by
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  obtain ⟨hl, he, hw, _⟩ := w.size
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x) w.multiple
    have f3 := w.strip w.L (t+w.P-w.x-w.x) w.multiple
    simp only [seam, flash, seamC, flashA, flashB, endB, endC, gap, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.offset t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := w.strip w.W t (Nat.dvd_refl _)
    simp only [seam, flash, seamC, flashA, flashB, endB, endC, gap, U, V, Z, mex3, Nat.add_sub_cancel]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.offset t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [seam, flash, seamC, flashA, flashB, endB, endC, gap, U, V, Z, mex3]
    grind (splits := 85) -ring only

theorem burstC :
    w.ruleC (w.seam) (w.flash) := by
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  obtain ⟨hl, he, hw, _⟩ := w.size
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have f1 := Nat.mod_eq_of_lt (by omega : t < w.W)
    have f2 := w.strip w.L (t+w.P-w.x-w.y) w.multiple
    have f3 := w.strip w.L (t+w.P-w.y-w.x) w.multiple
    have f4 := Nat.mod_eq_of_lt (by omega : t+w.x < w.W)
    simp only [flash, flashA, flashB, endB, endC, gap, U, V, Z, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.ahead t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := w.strip w.W t (Nat.dvd_refl _)
    simp only [flash, flashA, flashB, endB, endC, gap, U, V, Z, mex3]
    grind (splits := 85) -ring only
  · intro t ht hu
    have f1 := w.behind t
    have f2 := Nat.mod_lt t (show 0 < w.W by omega)
    have f3 := w.ahead t (by omega)
    have f4 := w.strip w.L (t) w.multiple
    have f5 := Nat.mod_eq_of_lt (by omega : t+w.x-w.P < w.W)
    simp only [seam, flash, seamC, flashA, flashB, endB, endC, gap, U, V, Z, mex3]
    grind (splits := 85) -ring only

end Wedge.Param
