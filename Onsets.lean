import Rows
import Primitive

namespace Wedge.Param
variable (w : Param)

/- Work first with a block number j and a forward offset i < H.
   Its three rows are read in reverse column order. -/
private def read (R : Row) (i : Nat) := w.block R.A R.B R.C i

private theorem at_block (j : Nat) {i : Nat} (hi : i < w.H) :
    w.word (j*w.H+i) = w.read (w.row j) i ∧
    w.tail (j*w.H+i) = w.read w.fixed i := by
  have hp : w.H > 0 := by omega
  have pos : (j*w.H+i)/w.H = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.add_zero]
  have rem : (j*w.H+i)%w.H = i := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  unfold word tail
  rw [pos, rem]
  exact ⟨rfl, rfl⟩

private theorem shifts :
    (w.k-2)*w.H + w.H = (w.k-1)*w.H ∧ (w.k-1)*w.H + w.H = w.k*w.H ∧
    (w.k-2)*w.W + w.W = w.L-w.W ∧ (w.k-1)*w.W = w.L-w.W := by
  have hk := w.hk
  have h1 : (w.k-2).succ = w.k-1 := by omega
  have h2 : (w.k-1).succ = w.k := by omega
  have t : (w.k-1)*w.W = w.L-w.W := by rw [Nat.sub_mul, Nat.one_mul]; rfl
  rw [← Nat.succ_mul, ← Nat.succ_mul, ← Nat.succ_mul, h1, h2, t]
  simp

private theorem prev_lt {i j b : Nat} (hi : i < w.H) (hj : j < b) :
    j*w.H + i < b*w.H := by
  have h := Nat.mul_le_mul_right w.H hj
  rw [Nat.succ_mul] at h
  omega

private theorem last_band {t : Nat} (lo : w.L-w.W ≤ t) (hi : t < w.L) :
    t%w.W = t-(w.L-w.W) := by
  have hs := w.size
  have eq : t = (w.k-1)*w.W + (t-(w.L-w.W)) := by
    rw [w.shifts.2.2.2]; omega
  rw [eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : t-(w.L-w.W) < w.W)]
  omega

private theorem flash_out (i : Nat) :
    w.read w.flash i = 0 ↔ w.read w.fixed i = 0 := by
  dsimp [read, block, flash, fixed]
  unfold flashA flashB endA endB U gap
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  by_cases h : i < w.P
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases e : w.L ≤ w.P-1-i
    · have eq : w.P-1-i = w.k*w.W + (w.P-1-i-w.L) := by
        change w.P-1-i = w.L+(w.P-1-i-w.L)
        omega
      have m : (w.P-1-i)%w.W = w.P-1-i-w.L := by
        rw [eq, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega : w.P-1-i-w.L < w.W)]
        omega
      grind
    · grind
  · grind

private theorem flash_sg (i : Nat) (h : w.r = 0 ∨ 2*w.P - w.x + w.r ≤ i) :
    w.read w.flash i = w.read w.fixed i := by
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  dsimp [read, block, flash, fixed]
  unfold flashA flashB endA endB gap
  grind

private theorem seam_out (i : Nat) (h : w.r = 0 ∨ 2*w.P + w.y + w.r ≤ i) :
    w.read w.seam i = 0 ↔ w.read w.fixed i = 0 := by
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  dsimp [read, block, seam, fixed]
  by_cases e : i < w.P
  · rw [ite_eq_left e, ite_eq_left e]
    unfold growA endA gap U
    by_cases l : w.L-w.W ≤ w.P-1-i
    · have m := w.last_band l (by omega)
      grind
    · grind
  · unfold seamC
    grind

private theorem seam_sg (i : Nat) (h : w.r = 0) (l : w.W ≤ i) :
    w.read w.seam i = w.read w.fixed i := by
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  dsimp [read, block, seam, fixed]
  unfold growA endA gap seamC
  grind

private theorem grow_out (i : Nat) (h : w.r = 0) (l : 2*w.P + w.W + w.y ≤ i) :
    w.read (w.grow ((w.k-2)*w.W)) i = 0 ↔ w.read w.fixed i = 0 := by
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  have hm := w.shifts
  dsimp [read, block, grow, fixed]
  unfold growC endC gap
  grind

private theorem sg_slot {j i : Nat} (hi : i < w.H) (hq : w.qG ≤ j*w.H+i) :
    w.read (w.row j) i = w.read w.fixed i := by
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have hk := w.hk
  have hm := w.shifts
  unfold qG at hq
  unfold row
  split
  · have := w.prev_lt hi (show j < w.k-1 by omega)
    split at hq <;> omega
  · split
    · have e : j = w.k-1 := by omega
      subst j
      apply w.seam_sg <;> split at hq <;> omega
    · split
      · subst j
        apply w.flash_sg
        split at hq <;> omega
      · rfl

private theorem out_slot {j i : Nat} (hi : i < w.H) (hq : w.qO ≤ j*w.H+i) :
    w.read (w.row j) i = 0 ↔ w.read w.fixed i = 0 := by
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have hk := w.hk
  have hm := w.shifts
  unfold qO a at hq
  unfold row
  split
  · have := w.prev_lt hi (show j < w.k-1 by omega)
    by_cases e : j < w.k-2
    · have := w.prev_lt hi e
      split at hq <;> omega
    · have e' : j = w.k-2 := by omega
      subst j
      apply w.grow_out <;> split at hq <;> omega
  · split
    · have e : j = w.k-1 := by omega
      subst j
      apply w.seam_out
      split at hq <;> omega
    · split
      · exact w.flash_out i
      · rfl

private theorem sg_agree {n : Nat} (h : w.qG ≤ n) : w.word n = w.tail n := by
  have hs := w.size
  have hy := w.hy
  have hi := Nat.mod_lt n (show 0 < w.H by omega)
  have e : n/w.H*w.H + n%w.H = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [← e, (w.at_block _ hi).1, (w.at_block _ hi).2]
  exact w.sg_slot hi (by omega)

private theorem out_agree {n : Nat} (h : w.qO ≤ n) :
    w.word n = 0 ↔ w.tail n = 0 := by
  have hs := w.size
  have hy := w.hy
  have hi := Nat.mod_lt n (show 0 < w.H by omega)
  have e : n/w.H*w.H + n%w.H = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [← e, (w.at_block _ hi).1, (w.at_block _ hi).2]
  exact w.out_slot hi (by omega)

/- For SG values the last mismatch is in A of block k−1 (r=0)
   or in B of block k (r>0). -/
private theorem last_sg : w.word (w.qG-1) ≠ w.tail (w.qG-1) := by
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have hk := w.hk
  unfold qG
  split
  · have e := w.at_block (w.k-1) (by omega : w.W-1 < w.H)
    rw [show (w.k-1)*w.H+w.W-1 = (w.k-1)*w.H+(w.W-1) by omega,
      e.1, e.2, row, ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp [read, block, seam, fixed]
    have m := w.last_band (by omega : w.L-w.W ≤ w.P-1-(w.W-1)) (by omega)
    unfold growA endA U gap
    grind
  · have e := w.at_block w.k (by omega : 2*w.P-w.x+w.r-1 < w.H)
    rw [show w.k*w.H+2*w.P-w.x+w.r-1 = w.k*w.H+(2*w.P-w.x+w.r-1) by omega,
      e.1, e.2, row, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    dsimp [read, block, flash, fixed]
    unfold flashB endB gap
    grind

/- For outcomes the mismatch is in C of block k−2 or k−1.
   In both cases a 3 takes the place of a tail zero. -/
private theorem last_out : w.word (w.qO-1) = 3 ∧ w.tail (w.qO-1) = 0 := by
  have hs := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have hk := w.hk
  have hm := w.shifts
  unfold qO a
  split
  · have e := w.at_block (w.k-2) (by omega : 2*w.P+w.W+w.y-1 < w.H)
    rw [show (w.k-1)*w.H+w.W-(w.P-w.x)-1 =
        (w.k-2)*w.H+(2*w.P+w.W+w.y-1) by omega,
      e.1, e.2, row, ite_eq_left (by omega)]
    dsimp [read, block, grow, fixed]
    have m : (w.H-1-(2*w.P+w.W+w.y-1)-w.y)%w.W = 0 := by
      rw [show w.H-1-(2*w.P+w.W+w.y-1)-w.y = (w.k-2)*w.W by omega, Nat.mul_mod_left]
    unfold growC endC gap Z
    grind
  · have e := w.at_block (w.k-1) (by omega : 2*w.P+w.y+w.r-1 < w.H)
    rw [show w.k*w.H-w.P+w.x+w.r-1 =
        (w.k-1)*w.H+(2*w.P+w.y+w.r-1) by omega,
      e.1, e.2, row, ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp [read, block, seam, fixed]
    have m : (w.H-1-(2*w.P+w.y+w.r-1)-w.y)%w.W = 0 := by
      rw [show w.H-1-(2*w.P+w.y+w.r-1)-w.y = (w.k-1)*w.W by omega, Nat.mul_mod_left]
    unfold seamC endC gap Z
    grind

private theorem repeat_tail {d : Nat} (h : w.H ∣ d) (n : Nat) :
    w.tail (n+d) = w.tail n := by
  obtain ⟨m,rfl⟩ := h
  unfold tail
  rw [Nat.add_mul_mod_self_left]

/-- Exact onset and all positive periods of the losing positions. -/
theorem outcome (s d : Nat) (hd : 0 < d) :
    (∀ n, s ≤ n → (w.word (n+d) = 0 ↔ w.word n = 0)) ↔ w.H ∣ d ∧ w.qO ≤ s := by
  constructor
  · intro h
    have mult : w.H ∣ d := by
      apply w.primitive (s+w.qO)
      intro n hn
      rw [← w.out_agree (by omega : w.qO ≤ n+d), ← w.out_agree (by omega : w.qO ≤ n)]
      exact h n (by omega)
    refine ⟨mult, ?_⟩
    apply Classical.byContradiction
    intro early
    have eq := h (w.qO-1) (by omega)
    rw [w.out_agree (by omega : w.qO ≤ w.qO-1+d), w.repeat_tail mult,
      w.last_out.1, w.last_out.2] at eq
    omega
  · rintro ⟨mult, late⟩ n hn
    rw [w.out_agree (by omega : w.qO ≤ n+d), w.out_agree (by omega : w.qO ≤ n),
      w.repeat_tail mult]

/-- Exact onset and all positive periods of the full word. -/
theorem grundy (s d : Nat) (hd : 0 < d) :
    (∀ n, s ≤ n → w.word (n+d) = w.word n) ↔ w.H ∣ d ∧ w.qG ≤ s := by
  constructor
  · intro h
    have mult : w.H ∣ d := ((w.outcome s d hd).mp (fun n hn => by rw [h n hn])).1
    refine ⟨mult, ?_⟩
    apply Classical.byContradiction
    intro early
    have eq := h (w.qG-1) (by omega)
    rw [w.sg_agree (by omega : w.qG ≤ w.qG-1+d), w.repeat_tail mult] at eq
    exact w.last_sg eq.symm
  · rintro ⟨mult, late⟩ n hn
    rw [w.sg_agree (by omega : w.qG ≤ n+d), w.sg_agree (by omega : w.qG ≤ n),
      w.repeat_tail mult]

end Wedge.Param

