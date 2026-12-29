import Game

namespace Wedge

def loss (a b c n : Nat) := nim a b c n = 0

def echo {α : Sort _} (f : Nat → α) (l s d : Nat) :=
  ∀ n, s ≤ n → n < s+l → f (n+d) = f n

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

end Wedge
