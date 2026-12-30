import Branches
namespace Wedge.Lift.Merge

/-- A finite continuation starting at the specified labelled event and ending strictly past q. -/
inductive Leads (p : Play) (u q : Nat) : Nat → Int → Int → Prop where
  | stop {n i} : q<n → Leads p u q n i i
  | step {n d i z} : Dir p d → jump p.O (n+d) →
      Leads p u q (n+d) (i+wt u d) z → Leads p u q n i z

def Good (p : Play) (u q n : Nat) (i : Int) := ∃ z, Leads p u q n i z
def Meet (p : Play) (u q n : Nat) (i : Int) (m : Nat) (j : Int) :=
  ∃ z, Leads p u q n i z ∧ Leads p u q m j z

def Follow (p : Play) (u q n : Nat) (i : Int) :=
  Good p u q n i → ∀ d, Dir p d → jump p.O (n+d) → Bend p n d →
    Good p u q (n+d) (i+wt u d)

def Same (p : Play) (u q n : Nat) (i k : Int) :=
  ∀ z z', Leads p u q n i z → Leads p u q n i z' → (z<k ↔ z'<k)

variable {p : Play} {u v w q n m d e f : Nat} {i j k z : Int}

theorem Good.back (a : Dir p d) (h : jump p.O (n+d))
    (g : Good p u q (n+d) (i+wt u d)) : Good p u q n i := by
  obtain ⟨t,l⟩ := g
  exact ⟨t,.step a h l⟩

theorem Good.next (g : Good p u q n i) (l : n≤q) :
    ∃ d, Dir p d ∧ jump p.O (n+d) ∧ Good p u q (n+d) (i+wt u d) := by
  obtain ⟨_,y⟩ := g
  cases y with
  | stop => omega
  | @step d _ _ _ a h t => exact ⟨_,a,h,_,t⟩

theorem Good.anyNext (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (x : X p.O u v w i n) (g : Good p u q n i) :
    ∃ d, Dir p d ∧ jump p.O (n+d) ∧ Good p u q (n+d) (i+wt u d) := by
  by_cases h : n≤q
  · exact g.next h
  have := b.pu
  have := b.pv
  rcases b.returnJump (by omega) (x.changed b.toBoard) with y|⟨y,_⟩
  · exact ⟨u,by unfold Order at r;unfold Dir;omega,y,_,.stop (by omega)⟩
  exact ⟨v,by unfold Order at r;unfold Dir;omega,y,_,.stop (by omega)⟩

theorem Leads.tail (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (no : ¬Live p.O u v w k) (y : Leads p u q n i z)
    (x : X p.O u v w i n) (l : q<n) : z<k ↔ i<k := by
  induction y with
  | stop => exact Iff.rfl
  | @step n d i t a h _ ih =>
    have s := a.step r x h
    have := a.pos
    have lx : i≠k := fun eq => no (eq ▸ x.live b l)
    have ly : i+wt u d≠k := fun eq => no (eq ▸ s.live b (by omega))
    rw [ih s (by omega)]
    have := wt_unit u d
    omega

theorem extendToRoot (r : Order p.a p.b p.c u v w) (x : X p.O u v w i n)
    (h : Leads p u q n i z) : Leads p u q 0 0 z := by
  induction x with
  | root => exact h
  | @step m d j l _ a e ih =>
    obtain ⟨h1,rfl⟩ := fromEdge r a
    exact ih (.step h1 e h)

theorem fromLive (r : Order p.a p.b p.c u v w) (y : Live p.O u v w i) (q : Nat) :
    Leads p u q 0 0 i := by
  obtain ⟨_,l,x⟩ := y (q+1)
  exact extendToRoot r x (.stop l)

/-- The path follows f up to a first different move and can still reach the tail. -/
inductive Until (p : Play) (u q f : Nat) : Nat → Int → Prop where
  | turn {n : Nat} {i : Int} {d : Nat} : Dir p d → d≠f → jump p.O (n+d) →
      Good p u q (n+d) (i+wt u d) → Until p u q f n i
  | more {n : Nat} {i : Int} : jump p.O (n+f) → Until p u q f (n+f) (i+wt u f) →
      Until p u q f n i

theorem lateUntil (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (x : X p.O u v w i n) (l : q<n) (f : Nat) : Until p u q f n i := by
  have := p.hb
  have := p.hc
  have x1 := b.pu
  have x2 := b.pv
  have uv : u≠v := by unfold Order at r;omega
  have du : Dir p u := by unfold Order at r;unfold Dir;omega
  have dv : Dir p v := by unfold Order at r;unfold Dir;omega
  have j := x.changed b.toBoard
  have k : jump p.O (n+(u+v)) := by rw [jumpPer b.ab _ l];exact j
  rcases b.returnJump l j with h|⟨h,_⟩
  · by_cases e : u=f
    · subst f
      exact .more h (.turn dv (Ne.symm uv) (by rwa [Nat.add_assoc]) ⟨_,.stop (by omega)⟩)
    exact .turn du e h ⟨_,.stop (by omega)⟩
  by_cases e : v=f
  · subst f
    exact .more h (.turn du uv (by rwa [show n+v+u=n+(u+v) by omega]) ⟨_,.stop (by omega)⟩)
  exact .turn dv e h ⟨_,.stop (by omega)⟩

theorem Good.turnAlong (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (x : X p.O u v w i n) (g : Good p u q n i) (f : Nat) : Until p u q f n i := by
  obtain ⟨_,y⟩ := g
  induction y with
  | stop t => exact lateUntil r b x t f
  | @step m d j t a h z ih =>
    by_cases e : d=f
    · subst d
      exact .more h (ih (a.step r x h))
    exact .turn a e h ⟨_,z⟩

end Wedge.Lift.Merge
