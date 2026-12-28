import Passage
namespace Wedge.Lift.Merge

variable {p : Play} {u v w q n m d e f t : Nat} {i j k z : Int}

def Behind (p : Play) (u v w f n : Nat) (i : Int) :=
  ∃ m j, X p.O u v w j m ∧ n=m+f ∧ offset j=offset (i+1)

def Ahead (p : Play) (u v w q t : Nat) :=
  ∀ n, t<n → ∀ i, X p.O u v w i n → Follow p u q n i

theorem stopCase (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (h : Ahead p u v w q t) (l : t<m) (x : X p.O u v w j m)
    (y : X p.O u v w (j+wt u d+wt u e) (m+d+e))
    (a : Behind p u v w f (m+d+e) (j+wt u d+wt u e))
    (jd : jump p.O (m+d)) (g : Good p u q (m+d) (j+wt u d)) :
    Meet p u q m j (m+d+e) (j+wt u d+wt u e) := by
  obtain ⟨_,_,b,l1,k⟩ := a
  have z := s.one.step r x jd
  have := wt_unit u e
  have r1 := twoParents r s.rot y z b rfl l1 (by unfold offset;omega) k
  have r2 := y.changed (orderedBoard r)
  obtain ⟨v1,v2⟩ := h _ (by omega) _ z g e s.two r2 ⟨d,s.one,Ne.symm s.de,r1⟩
  exact ⟨v1,.step s.one jd (.step s.two r2 v2),v2⟩

theorem parallel (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (h : Ahead p u v w q t) (z : Until p u q f m j)
    (l : t<m) (x : X p.O u v w j m)
    (y : X p.O u v w (j+wt u d+wt u e) (m+d+e))
    (a : Behind p u v w f (m+d+e) (j+wt u d+wt u e)) :
    Meet p u q m j (m+d+e) (j+wt u d+wt u e) := by
  induction z with
  | @turn m j v1 e1 e2 j1 g =>
    rcases s.all e1 with rfl|rfl|rfl
    · exact stopCase r s h l x y a j1 g
    · rw [show m+d+v1=m+v1+d by omega,show j+wt u d+wt u v1=j+wt u v1+wt u d by omega] at y a ⊢
      exact stopCase r s.swap h l x y a j1 g
    contradiction
  | @more m j j1 _ ih =>
    have x1 := s.three.step r x j1
    have := wt_unit u d
    have := wt_unit u e
    have := wt_unit u f
    have j2 := crossPair r s y x1 (by omega) (by unfold offset;omega)
    have y1 := s.three.step r y j2
    have n1 : m+f+d+e=m+d+e+f := by omega
    have i1 : j+wt u f+wt u d+wt u e=j+wt u d+wt u e+wt u f := by omega
    rw [n1,i1] at ih
    obtain ⟨z1,g1,g2⟩ := ih (by omega) x1 y1 ⟨_,_,y,rfl,by unfold offset;omega⟩
    exact ⟨z1,.step s.three j1 g1,.step s.three j2 g2⟩

theorem detour (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (s : Trio p d e f) (h : Ahead p u v w q n) (x : X p.O u v w i n)
    (j1 : jump p.O (n+d)) (j2 : jump p.O (n+d+e)) (j3 : jump p.O (n+f))
    (g : Good p u q (n+f) (i+wt u f)) :
    Meet p u q (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  have x1 := s.one.step r x j1
  have x2 := s.two.step r x1 j2
  have x3 := s.three.step r x j3
  have := wt_unit u d
  have := wt_unit u e
  have := wt_unit u f
  have j4 := crossPair r s x2 x3 (by omega) (by unfold offset;omega)
  have x4 := s.three.step r x2 j4
  have := s.three.pos
  have N : n+d+e+f=n+f+d+e := by omega
  have I : i+wt u d+wt u e+wt u f=i+wt u f+wt u d+wt u e := by omega
  rw [N,I] at x4
  obtain ⟨z,v1,v2⟩ := parallel r s h (g.turnAlong r b x3 f) (by omega) x3 x4
    ⟨_,_,x2,by omega,by unfold offset;omega⟩
  rw [← N,← I] at v2
  exact ⟨z,.step s.two j2 (.step s.three j4 v2),v1⟩

theorem direct (r : Order p.a p.b p.c u v w) (s : Trio p d e f) (h : Ahead p u v w q n)
    (x : X p.O u v w i n) (j1 : jump p.O (n+d)) (j2 : jump p.O (n+d+e))
    (j3 : jump p.O (n+e)) (g : Good p u q (n+e) (i+wt u e)) :
    Meet p u q (n+d) (i+wt u d) (n+e) (i+wt u e) := by
  have y := s.one.step r x j1
  have z := s.two.step r x j3
  have v1 := s.two.step r y j2
  have := wt_unit u d
  have := wt_unit u e
  have w1 := twoParents r s v1 z y (by omega) rfl (by unfold offset;omega) (by unfold offset;omega)
  have := s.two.pos
  have n1 : n+d+e=n+e+d := by omega
  have i1 : i+wt u d+wt u e=i+wt u e+wt u d := by omega
  rw [n1] at w1 j2
  obtain ⟨k,t⟩ := h _ (by omega) _ z g _ s.one j2 ⟨f,s.three,s.df,w1⟩
  have l := Leads.step s.one j2 t
  rw [← n1,← i1] at t
  rw [← n1] at j2
  exact ⟨k,.step s.two j2 t,l⟩

theorem converge (r : Order p.a p.b p.c u v w) (b : Pair p.O q u v w)
    (h : Ahead p u v w q n) (x : X p.O u v w i n)
    (a : Dir p d) (j1 : jump p.O (n+d)) (bd : Bend p n d)
    (c : Dir p f) (j3 : jump p.O (n+f)) (g : Good p u q (n+f) (i+wt u f)) :
    Meet p u q (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  obtain ⟨e,et,ne,j2⟩ := bd
  obtain ⟨k,s⟩ := remaining a et ne
  rcases s.all c with rfl|rfl|rfl
  · obtain ⟨z,t⟩ := g
    exact ⟨z,t,t⟩
  · exact direct r s h x j1 j2 j3 g
  exact detour r b s h x j1 j2 j3 g

end Wedge.Lift.Merge
