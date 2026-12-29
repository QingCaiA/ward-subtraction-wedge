import R41Main
namespace Wedge.Lift.Merge

def apartAt (o : Nat → Prop) (k n : Nat) := o n ≠ (k≤n ∧ o (n-k))

structure View where
  game : Play
  gap : Nat
  small : gap≤game.a

namespace View

def diff (g : View) := apartAt g.game.O g.gap
def bend (g : View) (n d : Nat) := ∃ e, Dir g.game e ∧ d≠e ∧ g.diff (n+d+e)
def Z (g : View) (n r : Nat) := g.game.Z ((n:Int)-r)
def side (g : View) (r s : Nat) := (r=0 ∧ s=g.gap) ∨ (s=0 ∧ r=g.gap)

variable {g : View} {n m d e f r s : Nat}

theorem DirMin (a : Dir g.game d) : g.gap≤d := by
  have := g.small
  have := g.game.hb
  have := g.game.hc
  unfold Dir at a
  omega

theorem diffZ : g.diff n ↔ g.Z n 0≠g.Z n g.gap := by
  unfold diff apartAt Z
  rw [Int.natCast_zero,Int.sub_zero,nowZ]
  by_cases h : g.gap≤n
  · rw [and_iff_right h,← Int.natCast_sub h,nowZ]
  have k : ¬g.game.Z ((n:Int)-g.gap) := fun y => by have := g.game.nonnegZ y;omega
  grind only

theorem side.symm (h : g.side r s) : g.side s r := Or.symm h

theorem side.compare (h : g.side r s) : g.diff n ↔ g.Z n r≠g.Z n s := by
  rw [diffZ]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Iff.rfl
  exact ne_comm

theorem diff.winner (x : g.diff n) : ∃ r s, g.side r s ∧ g.Z n r ∧ ¬g.Z n s := by
  rw [diffZ] at x
  by_cases h : g.Z n 0
  · exact ⟨0,g.gap,.inl ⟨rfl,rfl⟩,h,fun z => x (propext (iff_of_true h z))⟩
  exact ⟨g.gap,0,.inr ⟨rfl,rfl⟩,Classical.byContradiction (fun z => x (propext (iff_of_false h z))),h⟩

theorem exclude (a : Dir g.game d) (x : g.Z n r) : ¬g.Z (n+d) r :=
  a.ex x (by omega)

theorem changeSide (x : g.side r s) (a : Dir g.game d) (h : g.Z n r) (y : g.diff (n+d)) :
    g.Z (n+d) s := by
  have z := exclude a h
  rw [x.compare] at y
  grind only

theorem child (x : g.side r s) (a : Dir g.game d) (h : g.Z n r) (y : g.Z (n+d) s) :
    g.diff (n+d) := by
  rw [x.compare]
  exact fun e => exclude a h (e.symm ▸ y)

theorem sideZ (k : g.side r s) (x : g.diff n) (h : g.Z n r)
    (y : g.diff m) (opp : g.game.O n ↔ ¬g.game.O m) : g.Z m s := by
  have z (i : Nat) : g.Z i 0 ↔ g.game.O i := by unfold Z;rw [Int.natCast_zero,Int.sub_zero,nowZ]
  rw [diffZ] at x y
  rw [← z,← z] at opp
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only

theorem predecessor (h : g.diff n) (l : g.gap≤n) :
    ∃ m d, n=m+d ∧ Dir g.game d ∧ g.diff m := by
  apply Classical.byContradiction
  intro no
  have eq (d : Nat) (a : Dir g.game d) :
      g.game.Z ((n:Int)-d)=g.game.Z ((n:Int)-g.gap-d) := by
    by_cases k : d≤n
    · have j : ¬g.diff (n-d) := fun z => no ⟨_,_,by omega,a,z⟩
      rw [diffZ,Z,Z,Int.natCast_sub k,Int.natCast_zero,Int.sub_zero,
        show (n:Int)-d-g.gap=n-g.gap-d by omega] at j
      exact Classical.byContradiction j
    exact propext (iff_of_false (fun x => by have := g.game.nonnegZ x;omega)
      (fun x => by have := g.game.nonnegZ x;omega))
  apply diffZ.mp h
  unfold Z
  rw [Int.natCast_zero,Int.sub_zero,propext (g.game.zLaw (by omega)),propext (g.game.zLaw
    (show 0≤(n:Int)-g.gap by omega)),eq _ (.inl rfl),eq _ (.inr (.inl rfl)),eq _ (.inr (.inr rfl))]

end View
end Wedge.Lift.Merge
