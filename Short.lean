import Windows

namespace Wedge.Param
variable (w : Param)

private theorem seam_loss (i : Nat) (hi : i < w.H) :
    (loss w.a w.b w.c ((w.k-1)*w.H+i+w.H) = loss w.a w.b w.c ((w.k-1)*w.H+i)) ↔
    (w.r ≤ i ∧ (i < w.c ∨ w.c+w.r ≤ i)) := by
  have hk := w.hk
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have hs := w.size
  have ej : (w.k-1)*w.H+w.H = w.k*w.H := by
    rw [← Nat.succ_mul, show (w.k-1).succ = w.k by omega]
  have e₁ : w.row (w.k-1) = w.seam := by unfold row; grind only
  have e₂ : w.row w.k = w.flash := by unfold row; grind only
  unfold loss
  rw [w.formula,Nat.add_right_comm,ej,w.read_word _ _ hi,w.read_word _ _ hi,e₁,e₂,eq_iff_iff]
  dsimp [readRow, block, seam, flash, c]
  by_cases u : i < w.P
  · rw [ite_eq_left u,ite_eq_left u]
    have hm := w.strip w.L (w.P-1-i) w.multiple
    unfold growA flashA gap U
    grind (splits := 30) -ring only
  rw [ite_eq_right u,ite_eq_right u]
  by_cases v : i < 2*w.P
  · rw [ite_eq_left v,ite_eq_left v]
    unfold flashB endB gap
    grind (splits := 30) -ring only
  rw [ite_eq_right v,ite_eq_right v]
  have hm := w.strip w.L (w.H-1-i-w.y) w.multiple
  unfold seamC endC Z gap
  grind (splits := 30) -ring only

/-- All outcome disagreements at the proposed shift in the transition
    block. The two intervals are empty when the remainder vanishes. -/
theorem two_strips (i : Nat) (hi : i < w.H) :
    let n := (w.k-1)*w.H+i
    (loss w.a w.b w.c (n+w.H) ≠ loss w.a w.b w.c n) ↔
      (i < w.r ∨ (w.c ≤ i ∧ i < w.c+w.r)) := by
  dsimp only [Ne]
  rw [w.seam_loss i hi]
  omega

/-- A false indication of periodicity with the actual least period. -/
theorem false_echo (hr : 0 < w.r) :
    let s := (w.k-1)*w.H+w.r
    s+w.c = w.qO ∧ echo (loss w.a w.b w.c) (w.c-w.r) s w.H ∧
    ∀ j, j < w.r → loss w.a w.b w.c (s+(w.c-w.r)+j+w.H) ≠
      loss w.a w.b w.c (s+(w.c-w.r)+j) := by
  have hk := w.hk
  have hs := w.size
  have he := w.hr
  have hh := w.hy
  have ec : w.c = 2*w.P+w.y := rfl
  have ej : (w.k-1)*w.H+w.H = w.k*w.H := by
    rw [← Nat.succ_mul, show (w.k-1).succ = w.k by omega]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [qO,ite_eq_right (by omega)]
    omega
  · intro n hn hu
    have e : n = (w.k-1)*w.H+(n-(w.k-1)*w.H) := by omega
    rw [e]
    exact (w.seam_loss _ (by omega)).mpr (by omega)
  · intro j hj
    rw [show (w.k-1)*w.H+w.r+(w.c-w.r)+j = (w.k-1)*w.H+(w.c+j) by omega]
    exact (w.two_strips _ (by omega)).mpr (by omega)

theorem tight_window (hr : w.r = 1) (l : Nat) :
    (∀ s d, 0 < d → echo (loss w.a w.b w.c) l s d →
      ∀ n, s ≤ n → loss w.a w.b w.c (n+d) = loss w.a w.b w.c n) ↔ w.c ≤ l := by
  have := w.geometry
  constructor
  · intro h
    apply Classical.byContradiction
    intro hl
    obtain ⟨_,h₁,h₂⟩ := w.false_echo (by omega)
    exact h₂ 0 (by omega) (h ((w.k-1)*w.H+w.r) w.H (by omega)
      (fun n hn hu => h₁ n hn (by omega)) _ (by omega))
  · intro hl s d _ h
    apply (loss_shift _ _ _ s d (by omega) (by omega) (by omega)).mp
    exact fun n hn hu => h n hn (by omega)

end Wedge.Param
