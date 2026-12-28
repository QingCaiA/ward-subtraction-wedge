import DoubleHit
namespace Wedge.Lift.Merge

variable {p : Play} {u v w q n m d e f t : Nat} {i j k z : Int}

theorem forwardPair (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (h : Ahead p u v w q t) (g : Good p u q m j)
    (l : t<m) (x : X p.O u v w j m)
    (y : X p.O u v w (j+wt u d+wt u e) (m+d+e))
    (a : Behind p u v w f (m+d+e) (j+wt u d+wt u e)) :
    Good p u q (m+d+e) (j+wt u d+wt u e) := by
  obtain ⟨_,z⟩ := g
  induction z with
  | stop => exact ⟨_,.stop (by omega)⟩
  | @step m v1 j z1 e1 j1 g ih =>
    rcases s.all e1 with rfl|rfl|rfl
    · obtain ⟨t1,_,t2⟩ := stopCase r s h l x y a j1 ⟨_,g⟩
      exact ⟨t1,t2⟩
    · rw [show m+d+v1=m+v1+d by omega,show j+wt u d+wt u v1=j+wt u v1+wt u d by omega] at y a ⊢
      obtain ⟨t1,_,t2⟩ := stopCase r s.swap h l x y a j1 ⟨_,g⟩
      exact ⟨t1,t2⟩

    have x1 := s.three.step r x j1
    have := wt_unit u d
    have := wt_unit u e
    have := wt_unit u v1
    have j2 := crossPair r s y x1 (by omega) (by unfold offset;omega)
    have y1 := s.three.step r y j2
    have n1 : m+v1+d+e=m+d+e+v1 := by omega
    have i1 : j+wt u v1+wt u d+wt u e=j+wt u d+wt u e+wt u v1 := by omega
    rw [n1,i1] at ih
    exact Good.back s.three j2 (ih (by omega) x1 y1 ⟨_,_,y,rfl,by unfold offset;omega⟩)

theorem followStep (r : Order p.a p.b p.c u v w) 
    (h : Ahead p u v w q n) (x : X p.O u v w i n)
    (a : Dir p d) (j1 : jump p.O (n+d)) (bd : Bend p n d)
    (c : Dir p f) (j3 : jump p.O (n+f)) (g : Good p u q (n+f) (i+wt u f)) :
    Good p u q (n+d) (i+wt u d) := by
  obtain ⟨e,et,ne,j2⟩ := bd
  obtain ⟨k,s⟩ := remaining a et ne
  rcases s.all c with rfl|rfl|rfl
  · exact g
  · obtain ⟨z,w1,_⟩ := direct r s h x j1 j2 j3 g
    exact ⟨z,w1⟩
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
  have z := forwardPair r s h g (by omega) x3 x4 ⟨_,_,x2,by omega,by unfold offset;omega⟩
  rw [← N,← I] at z
  exact Good.back s.two j2 (Good.back s.three j4 z)

theorem anyCut (r : Order p.a p.b p.c u v w) 
    (x : X p.O u v w i n) (q : Nat) : Follow p u q n i := by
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
    exact followStep r ahead y a t bd c j3 go

theorem anyAhead (r : Order p.a p.b p.c u v w) (q t : Nat) : Ahead p u v w q t :=
  fun _ _ _ x => anyCut r x q

theorem earlyStraight (r : Order p.a p.b p.c u v w) (small : p.Narrow)
    (x : X p.O u v w i n) (a : Dir p d)
    (h : jump p.O (n+d)) (g : Good p u q (n+d) (i+wt u d))
    (l : n+d≤q) (no : ¬Bend p n d) : d=p.b ∧ jump p.O (n+d+d) := by
  obtain ⟨e,ae,j1,_⟩ := g.next l
  by_cases eq : d=e
  · subst e
    exact ⟨straight r small x a h j1 no,j1⟩
  exact False.elim (no ⟨e,ae,eq,j1⟩)

end Wedge.Lift.Merge
