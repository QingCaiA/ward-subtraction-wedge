import Carry
namespace Wedge.Lift.Merge

variable {g : View} {P R : Nat → Prop} {n d e q : Nat}

theorem turnOrMiddle (b : Goal g P) (sm : g.game.Narrow) (x : g.diff n)
    (a : Dir g.game d) (y : g.diff (n+d)) (r : ToGoal g P (n+d)) :
    g.bend n d ∨ d=g.game.b := by
  apply Classical.or_iff_not_imp_left.mpr
  intro z
  obtain ⟨e,t,j,_⟩ := r.nextStep b
  by_cases h : d=e
  · subst e
    exact onlyMiddle sm a x y j z
  exact False.elim (z ⟨e,t,h,j⟩)

theorem sharedStep (a : Goal g P) (b : Goal g R) (sm : g.game.Narrow)
    (x : g.diff n) (t : ToGoal g P n) (r : ToGoal g R n) :
    ∃ d, Dir g.game d ∧ g.diff (n+d) ∧ ToGoal g P (n+d) ∧ ToGoal g R (n+d) := by
  obtain ⟨d,k,j,u⟩ := t.nextStep a
  obtain ⟨e,l,i,v⟩ := r.nextStep b
  rcases turnOrMiddle a sm x k j u with z|z
  · exact ⟨_,k,j,u,(carry r b x).1 d k j z⟩
  rcases turnOrMiddle b sm x l i v with h|h
  · exact ⟨_,l,i,(carry t a x).1 e l i h,v⟩
  rw [h,← z] at v
  exact ⟨_,k,j,u,v⟩

theorem sharedLate (a : Goal g P) (b : Goal g R) (sm : g.game.Narrow)
    (s : ∃ i, g.diff i ∧ ToGoal g P i ∧ ToGoal g R i) (q : Nat) :
    ∃ n, q<n ∧ g.diff n ∧ ToGoal g P n ∧ ToGoal g R n := by
  suffices ∀ k : Nat, ∃ n, k≤n ∧ g.diff n ∧ ToGoal g P n ∧ ToGoal g R n from this (q+1)
  intro k
  induction k with
  | zero =>
    obtain ⟨i,j,u,v⟩ := s
    exact ⟨i,by omega,j,u,v⟩
  | succ k ih =>
    obtain ⟨i,h,j,r,u⟩ := ih
    obtain ⟨d,v,w,p1,p2⟩ := sharedStep a b sm j r u
    have := v.pos
    exact ⟨_,by omega,w,p1,p2⟩

def Spreads (g : View) (P : Nat → Prop) (q : Nat) :=
  ∀ n, q<n → g.diff n → ToGoal g P n →
    ∀ d, Dir g.game d → g.diff (n+d) → ToGoal g P (n+d)

theorem commonGoal (a : Goal g P) (b : Goal g R) (sm : g.game.Narrow)
    (s : ∃ i, g.diff i ∧ ToGoal g P i ∧ ToGoal g R i)
    (f : Spreads g P q) : ∃ m, P m ∧ R m := by
  obtain ⟨n,l,j,x,y⟩ := sharedLate a b sm s q
  have last (m : Nat) (u : ToGoal g P m) (v : R m) : ∃ k, P k ∧ R k := by
    induction u with
    | here p => exact ⟨_,p,v⟩
    | back c d _ ih => exact ih (b.closed v c d)
  induction y with
  | here z => exact last _ x z
  | back c d _ ih =>
    have := c.pos
    exact ih (by omega) d (f _ l j x _ c d)

end Wedge.Lift.Merge
