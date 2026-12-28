import Formula
import Reverse
import Input

namespace Wedge.Param

variable (w : Param)

def floorO := w.k*w.H + w.c - w.gap
def floorG := w.floorO + w.a

theorem atA {i t : Nat} (ht : i+t+1 = w.P) :
    nim w.a w.b w.c (w.k*w.H+i) = w.flashA t := by
  have := w.size
  have := w.hy
  rw [w.last _ (by omega)]
  unfold readRow block
  rw [ite_eq_left (by omega), show w.P-1-i=t by omega]
  rfl

theorem atB {i t : Nat} (ht : w.P ≤ i) (he : i+t+1 = 2*w.P) :
    nim w.a w.b w.c (w.k*w.H+i) = w.flashB t := by
  have := w.size
  have := w.hy
  rw [w.last _ (by omega)]
  unfold readRow block
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show 2*w.P-1-i=t by omega]
  rfl

theorem atC {i t : Nat} (ht : 2*w.P ≤ i) (he : i+t+1 = w.H) :
    nim w.a w.b w.c (w.k*w.H+i) = w.flashC t := by
  rw [w.last _ (by omega)]
  unfold readRow block
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show w.H-1-i=t by omega]
  rfl

theorem band (z : Nat) (hz : w.gap ≤ z) (hx : z < w.x) (hr : w.r+z < w.W) :
    Hole (loss w.a w.b w.c) (w.k*w.H+w.c-z-1) w.a w.b w.c := by
  have h := w.geometry
  have hs := w.size
  have h₁ := w.hr
  have h₂ := w.hy
  have h₃ := w.hx
  have hg : 2*w.x ≤ w.r+z := by unfold gap at hz; omega
  have law₀ := law h.1 (by omega : w.a < w.b) h.2.2.1
  let n := w.k*w.H+w.c-z-1
  have hm : w.W ∣ w.L-w.W := Nat.dvd_sub w.multiple (Nat.dvd_refl _)
  have hn : w.W ∣ w.L-2*w.W := Nat.dvd_sub w.multiple (Nat.dvd_mul_left _ _)
  have e₁ : loss w.a w.b w.c (n-w.b) := by
    unfold loss
    rw [show n-w.b=w.k*w.H+(w.W-z-1) by omega, w.atA (t := w.P-w.W+z) (by omega)]
    have e := (w.strip _ (w.P-w.W+z) hm).1 (by omega) (by omega)
    unfold flashA growA gap U
    grind (splits := 25) -ring only
  have e₂ : loss w.a w.b w.c (n+w.b-w.c) := by
    unfold loss
    rw [show n+w.b-w.c=w.k*w.H+(w.b-z-1) by omega,
      w.atB (t := w.x+z) (by omega) (by omega)]
    unfold flashB gap V
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega : z < w.W)]
    grind (splits := 25) -ring only
  have e₃ : ¬loss w.a w.b w.c (n+w.a) := by
    unfold loss
    rw [show n+w.a=w.k*w.H+(w.H-z-1) by omega,w.atC (t := z) (by omega) (by omega)]
    unfold flashC
    grind (splits := 25) -ring only
  have e₄ : ¬loss w.a w.b w.c (n+w.c-w.a-w.a) := by
    unfold loss
    rw [show n+w.c-w.a-w.a=w.k*w.H+(2*w.P+2*w.W-z-1) by omega,
      w.atC (t := w.P+w.y-w.x-2*w.W+z) (by omega) (by omega)]
    have e := (w.strip _ (w.P+w.y-w.x-2*w.W+z-w.y) hn).1 (by omega) (by omega)
    unfold flashC Z
    grind (splits := 25) -ring only
  have aux (i : Nat) (hi : i = w.W ∨ i = 2*w.W) :
      ¬loss w.a w.b w.c (w.k*w.H+(w.P+i-z-1)) := by
    have hd : w.W ∣ w.L-i := by rcases hi with rfl|rfl; exact hm; exact hn
    unfold loss
    rw [w.atB (t := w.P-i+z) (by omega) (by omega)]
    have e := (w.strip _ (w.P-i+z-w.x) hd).1 (by omega) (by omega)
    unfold flashB V
    grind (splits := 25) -ring only
  have e₅ : ¬loss w.a w.b w.c (n+w.c-w.a-w.b) := by
    rw [show n+w.c-w.a-w.b=w.k*w.H+(w.P+2*w.W-z-1) by omega]
    exact aux _ (.inr rfl)
  have e₆ : ¬loss w.a w.b w.c (n+w.c-w.a-w.c) := by
    rw [show n+w.c-w.a-w.c=w.k*w.H+(w.P+w.W-z-1) by omega]
    exact aux _ (.inl rfl)
  have e₇ : loss w.a w.b w.c (n+w.c-w.a) := by
    have := law₀ (n+w.c-w.a)
    grind only
  exact ⟨(law₀ n).mpr (.inr (.inl ⟨by omega,e₁⟩)),e₃,
    (law₀ (n+w.b)).mpr (.inr (.inr ⟨by omega,e₂⟩)),
    (law₀ (n+w.c)).mpr (.inl ⟨by omega,e₇⟩)⟩

theorem lower (s d : Nat) (hd : 0 < d) :
    (Period (loss w.a w.b w.c) s d → w.floorO ≤ s) ∧
    (Period (nim w.a w.b w.c) s d → w.floorG ≤ s) := by
  have h := w.geometry
  have hs := w.size
  have := w.hr
  have := w.ht
  have := w.hx
  have := w.hy
  have m : w.gap < w.x := by unfold gap; omega
  have z := w.band w.gap (Nat.le_refl _) m (by unfold gap; omega)
  have hb : w.a < w.b := by omega
  have l := law h.1 hb h.2.2.1
  have aux (t : Nat) (ht : Period (loss w.a w.b w.c) t d) : w.floorO ≤ t := by
    unfold floorO
    exact Classical.byContradiction fun hn =>
      l.exclude hb h.2.2.1 hd (ht.later (by omega)) z
  refine ⟨aux s,fun hp => ?_⟩
  have := aux _ (pullback h.1 hb h.2.2.1 hp)
  unfold floorG
  unfold floorO at *
  omega

end Wedge.Param
