import Parallel
namespace Wedge.Lift.Merge

variable {p : Play} {u v w q n m d e f t : Nat} {i j k z : Int}

theorem forcedDirection (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (small : p.Narrow) (x : X p.O u v w i n) (a : Dir p d)
    (h : jump p.O (n+d)) (g : Good p u q (n+d) (i+wt u d)) (no : ¬Bend p n d) :
    d=p.b := by
  obtain ⟨e,ae,j1,_⟩ := Good.anyNext r b (a.step r x h) g
  by_cases eq : d=e
  · subst e
    exact straight r small x a h j1 no
  exact False.elim (no ⟨e,ae,eq,j1⟩)

theorem joinGood (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (small : p.Narrow) (h : Ahead p u v w q n) (x : X p.O u v w i n)
    (a : Dir p d) (j1 : jump p.O (n+d)) (y : Good p u q (n+d) (i+wt u d))
    (c : Dir p f) (j3 : jump p.O (n+f)) (g : Good p u q (n+f) (i+wt u f)) :
    Meet p u q (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  by_cases ad : Bend p n d
  · exact converge r b h x a j1 ad c j3 g
  by_cases af : Bend p n f
  · obtain ⟨s,l1,l2⟩ := converge r b h x c j3 af a j1 y
    exact ⟨s,l2,l1⟩
  have eq := (forcedDirection r b small x a j1 y ad).trans (forcedDirection r b small x c j3 g af).symm
  subst f
  obtain ⟨s,z⟩ := y
  exact ⟨s,z,z⟩

theorem inductionStep (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (small : p.Narrow) (x : X p.O u v w i n) (l : n≤q)
    (ih : ∀ m, n<m → ∀ j, X p.O u v w j m → Follow p u q m j ∧ Same p u q m j k) :
    Follow p u q n i ∧ Same p u q n i k := by
  have h : Ahead p u v w q n := fun m a j y => (ih m a j y).1
  constructor
  · intro g d a t bd
    obtain ⟨f,c,j3,go⟩ := g.next l
    obtain ⟨s,y,_⟩ := converge r b h x a t bd c j3 go
    exact ⟨s,y⟩
  intro e1 e2 he1 he2
  cases he1 with
  | stop => omega
  | @step _ d _ _ a j1 t1 =>
    cases he2 with
    | stop => omega
    | @step _ f _ _ c j3 t2 =>
      obtain ⟨z,l1,l2⟩ := joinGood r b small h x a j1 ⟨_,t1⟩ c j3 ⟨_,t2⟩
      have := a.pos
      have := c.pos
      have y1 := (ih _ (by omega) _ (a.step r x j1)).2 _ _ t1 l1
      have y2 := (ih _ (by omega) _ (c.step r x j3)).2 _ _ l2 t2
      exact y1.trans y2

theorem noSplit (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (small : p.Narrow) (no : ¬Live p.O u v w k) (x : X p.O u v w i n) :
    Follow p u q n i ∧ Same p u q n i k := by
  suffices ∀ h : Nat, ∀ m, q<m+h → ∀ j, X p.O u v w j m →
      Follow p u q m j ∧ Same p u q m j k from this (q+1) n (by omega) i x
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m l j y
    by_cases e : q<m
    · constructor
      · intro _ d _ _ _
        exact ⟨_,.stop (by omega)⟩
      intro z t g v1
      exact (g.tail r b no y e).trans (v1.tail r b no y e).symm
    apply inductionStep r b small y (by omega)
    exact fun m1 l1 => ih (h-1) (by omega) m1 (by omega)

theorem connected (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (small : p.Narrow) : Solid (Live p.O u v w) := by
  intro i j k a c l t
  apply Classical.byContradiction
  intro no
  have h := (noSplit r b small no .root).2 _ _ (fromLive r a q) (fromLive r c q)
  have g : i≠k := fun e => no (e ▸ a)
  omega

theorem alwaysFollow (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (x : X p.O u v w i n) : Follow p u q n i := by
  suffices ∀ h : Nat, ∀ m, q<m+h → ∀ j, X p.O u v w j m →
      Follow p u q m j from this (q+1) n (by omega) i x
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m l j y g d a t bd
    by_cases e : q<m
    · exact ⟨_,.stop (by omega)⟩
    have ahead : Ahead p u v w q m := fun m1 l1 => ih (h-1) (by omega) m1 (by omega)
    obtain ⟨f,c,j3,go⟩ := g.next (by omega)
    obtain ⟨s,z,_⟩ := converge r b ahead y a t bd c j3 go
    exact ⟨s,z⟩

end Wedge.Lift.Merge
