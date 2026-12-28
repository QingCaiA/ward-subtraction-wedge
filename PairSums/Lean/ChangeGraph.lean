import CopyFork
namespace Wedge.Lift.Merge
variable {g : View} {n : Nat}

/-- The target only needs closure along actual edges and one continuing turn. -/
structure Goal (g : View) (P : Nat → Prop) : Prop where
  closed : ∀ {n d}, P n → Dir g.game d → g.diff (n+d) → P (n+d)
  turn : ∀ {n}, P n → ∃ d e, Dir g.game d ∧ Dir g.game e ∧ d≠e ∧
    g.diff (n+d) ∧ g.diff (n+d+e)

/-- An actual finite continuation to P. No labels or residue identifications are made. -/
inductive ToGoal (g : View) (P : Nat → Prop) : Nat → Prop where
  | here {n : Nat} : P n → ToGoal g P n
  | back {n d : Nat} : Dir g.game d → g.diff (n+d) → ToGoal g P (n+d) → ToGoal g P n

variable {P : Nat → Prop}

theorem ToGoal.nextStep (h : ToGoal g P n) (b : Goal g P) :
    ∃ d, Dir g.game d ∧ g.diff (n+d) ∧ ToGoal g P (n+d) := by
  cases h with
  | here y =>
    obtain ⟨d,_,a,_,_,x,_⟩ := b.turn y
    exact ⟨d,a,x,.here (b.closed y a x)⟩
  | back a x t => exact ⟨_,a,x,t⟩

theorem toOrigin (x : g.diff n) (t : ToGoal g P n) :
    ∃ i, i<g.gap ∧ g.diff i ∧ ToGoal g P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<g.gap
    · exact ⟨_,l,x,t⟩
    obtain ⟨j,d,rfl,a,y⟩ := View.predecessor x (by omega)
    have := a.pos
    exact ih j (by omega) y (.back a x t)

end Wedge.Lift.Merge
