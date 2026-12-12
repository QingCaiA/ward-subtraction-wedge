import Formula
import Onsets

namespace Wedge

def loss (a b c n : Nat) := nim a b c n = 0

def echo {α : Sort _} (f : Nat → α) (l s d : Nat) :=
  ∀ n, s ≤ n → n < s+l → f (n+d) = f n

/-- A pair of equal length-l windows, fully observed among the first N heaps. -/
def seen {α : Sort _} (f : Nat → α) (l N : Nat) :=
  ∃ s d, 0 < d ∧ s+d+l ≤ N ∧ echo f l s d

theorem propagate {α : Sort _} (f : Nat → α) (l s d : Nat)
    (step : ∀ n, l ≤ n → (∀ i, n-l ≤ i → i < n → f (i+d) = f i) → f (n+d) = f n) :
    echo f l s d ↔ ∀ n, s ≤ n → f (n+d) = f n := by
  refine ⟨?_,fun h n hn _ => h n hn⟩
  intro h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases he : n < s+l
    · exact h n hn he
    exact step n (by omega) fun i hi hi' => ih i hi' (by omega)

theorem full_shift (a b c s d : Nat) (ha : 0 < a) (hb : a < b) (hc : b < c) :
    echo (nim a b c) c s d ↔ ∀ n, s ≤ n → nim a b c (n+d) = nim a b c n := by
  apply propagate
  intro n hn h
  have one (i : Nat) (h₁ : 0 < i) (h₂ : i ≤ c) :
      nim a b c (n+d-i) = nim a b c (n-i) := by
    rw [show n+d-i = n-i+d by omega]
    exact h _ (by omega) (by omega)
  conv => lhs; rw [nim]
  conv => rhs; rw [nim]
  simp only [one a ha (by omega), one b (by omega) (by omega), one c (by omega) (Nat.le_refl _),
    ha, show 0 < b by omega, show 0 < c by omega,
    show a ≤ n by omega, show b ≤ n by omega, hn, show a ≤ n+d by omega,
    show b ≤ n+d by omega, show c ≤ n+d by omega]

theorem loss_shift (a b c s d : Nat) (ha : 0 < a) (hb : a < b) (hc : b < c) :
    echo (loss a b c) c s d ↔ ∀ n, s ≤ n → loss a b c (n+d) = loss a b c n := by
  apply propagate
  intro n hn h
  have one (i : Nat) (hi : i = a ∨ i = b ∨ i = c) :
      nim a b c (n+d-i) = 0 ↔ nim a b c (n-i) = 0 := by
    rw [show n+d-i = n-i+d by omega]
    exact Iff.of_eq (h _ (by omega) (by omega))
  apply propext
  unfold loss
  rw [losing,losing]
  apply not_congr
  constructor
  · rintro ⟨i,hi,h₁,_,he⟩
    exact ⟨i,hi,h₁,by omega,(one i hi).mp he⟩
  · rintro ⟨i,hi,h₁,_,he⟩
    exact ⟨i,hi,h₁,by omega,(one i hi).mpr he⟩

theorem first_seen {α : Sort _} (f : Nat → α) (l p q N : Nat) (hp : 0 < p)
    (crit : ∀ s d, 0 < d → (echo f l s d ↔ p ∣ d ∧ q ≤ s)) :
    seen f l N ↔ q+p+l ≤ N := by
  constructor
  · rintro ⟨s,d,hd,he,hw⟩
    obtain ⟨hm,hq⟩ := (crit s d hd).mp hw
    have := Nat.le_of_dvd hd hm
    omega
  · exact fun h => ⟨q,p,hp,h,(crit _ _ hp).mpr ⟨Nat.dvd_refl p,(Nat.le_refl _)⟩⟩

namespace Param
variable (w : Param)

theorem cycleG (s d : Nat) (hd : 0 < d) :
    (∀ n, s ≤ n → nim w.a w.b w.c (n+d) = nim w.a w.b w.c n) ↔ w.H ∣ d ∧ w.qG ≤ s := by
  rw [w.formula]
  exact w.grundy s d hd

theorem cycleO (s d : Nat) (hd : 0 < d) :
    (∀ n, s ≤ n → (nim w.a w.b w.c (n+d) = 0 ↔ nim w.a w.b w.c n = 0)) ↔
      w.H ∣ d ∧ w.qO ≤ s := by
  rw [w.formula]
  exact w.outcome s d hd

theorem windowG (s d : Nat) (hd : 0 < d) :
    echo (nim w.a w.b w.c) w.c s d ↔ w.H ∣ d ∧ w.qG ≤ s := by
  have := w.geometry
  rw [full_shift _ _ _ _ _ (by omega) (by omega) (by omega)]
  exact w.cycleG s d hd

theorem windowO (s d : Nat) (hd : 0 < d) :
    echo (loss w.a w.b w.c) w.c s d ↔ w.H ∣ d ∧ w.qO ≤ s := by
  have := w.geometry
  rw [loss_shift _ _ _ _ _ (by omega) (by omega) (by omega)]
  simp only [loss,eq_iff_iff]
  exact w.cycleO s d hd

theorem first_pair (N : Nat) :
    (seen (nim w.a w.b w.c) w.c N ↔ w.qG+w.H+w.c ≤ N) ∧
    (seen (loss w.a w.b w.c) w.c N ↔ w.qO+w.H+w.c ≤ N) := by
  have := w.geometry
  exact ⟨first_seen _ _ _ _ _ (by omega) w.windowG,
    first_seen _ _ _ _ _ (by omega) w.windowO⟩

end Param
end Wedge
