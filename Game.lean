import Rows

namespace Wedge

/-- Compute mex for three entries. An absent option is encoded by 4. -/
def missing (u v z : Nat) :=
  if u ≠ 0 ∧ v ≠ 0 ∧ z ≠ 0 then 0 else
  if u ≠ 1 ∧ v ≠ 1 ∧ z ≠ 1 then 1 else
  if u ≠ 2 ∧ v ≠ 2 ∧ z ≠ 2 then 2 else 3

theorem missing_spec (u v z : Nat) : mex3 (missing u v z) u v z ∧ missing u v z ≤ 3 := by
  unfold mex3 missing
  grind (splits := 25) -ring only

theorem mex_unique {i j u v z : Nat} (hi : mex3 i u v z) (hj : mex3 j u v z) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := hj.2 _ h
    have := hi.1
    omega
  · exact h
  · have := hi.2 _ h
    have := hj.1
    omega

/-- Normal play with no overshoot. This recurrence is independent of the row formula. -/
def nim (a b c n : Nat) : Nat :=
  missing (if 0 < a ∧ a ≤ n then nim a b c (n-a) else 4)
    (if 0 < b ∧ b ≤ n then nim a b c (n-b) else 4)
    (if 0 < c ∧ c ≤ n then nim a b c (n-c) else 4)
termination_by n
decreasing_by all_goals omega

def reachable (a b c n z : Nat) : Prop :=
  ∃ d, (d = a ∨ d = b ∨ d = c) ∧ 0 < d ∧ d ≤ n ∧ nim a b c (n-d) = z

theorem normalSG (a b c n : Nat) :
    nim a b c n ≤ 3 ∧ ¬reachable a b c n (nim a b c n) ∧
    ∀ z, z < nim a b c n → reachable a b c n z := by
  have H := missing_spec
    (if 0 < a ∧ a ≤ n then nim a b c (n-a) else 4)
    (if 0 < b ∧ b ≤ n then nim a b c (n-b) else 4)
    (if 0 < c ∧ c ≤ n then nim a b c (n-c) else 4)
  rw [← nim] at H
  refine ⟨H.2, ?_, ?_⟩
  · rintro ⟨d,h,hp,hl,he⟩
    have := H.1.1
    rcases h with rfl|rfl|rfl <;> grind only
  · intro z hz
    have bound := H.2
    rcases H.1.2 z hz with h|h|h
    · exact ⟨a,by simp,by grind only,by grind only,by grind only⟩
    · exact ⟨b,by simp,by grind only,by grind only,by grind only⟩
    · exact ⟨c,by simp,by grind only,by grind only,by grind only⟩

theorem losing (a b c n : Nat) :
    nim a b c n = 0 ↔ ¬reachable a b c n 0 := by
  have H := normalSG a b c n
  constructor
  · intro e
    rw [← e]
    exact H.2.1
  · intro h
    exact Nat.eq_zero_of_not_pos fun hp => h (H.2.2 0 hp)

namespace Param
variable (w : Param)

theorem geometry :
    0 < w.a ∧ 2*w.a < w.b ∧ w.b < w.c ∧ w.c < 3*w.a ∧
    w.b-2*w.a = w.x ∧ w.c-w.b = w.W ∧ w.b-w.a = w.P ∧ w.H = w.a+w.c := by
  have := w.size
  have := w.hx
  have := w.hy
  unfold a b c
  omega

def get (n d : Nat) := if d ≤ n then w.word (n-d) else 4

theorem solve (h : ∀ n, mex3 (w.word n) (w.get n w.a) (w.get n w.b) (w.get n w.c)) :
    nim w.a w.b w.c = w.word := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have := w.geometry
    have aux : ∀ d, 0 < d →
        (if 0 < d ∧ d ≤ n then nim w.a w.b w.c (n-d) else 4) = w.get n d := by
      intro d hd
      unfold get
      by_cases hdn : d ≤ n
      · rw [ite_eq_left ⟨hd,hdn⟩, ite_eq_left hdn, ih _ (by omega)]
      · simp [hdn]
    rw [nim, aux _ (by omega), aux _ (by omega), aux _ (by omega)]
    exact mex_unique (missing_spec _ _ _).1 (h n)

end Param
end Wedge
