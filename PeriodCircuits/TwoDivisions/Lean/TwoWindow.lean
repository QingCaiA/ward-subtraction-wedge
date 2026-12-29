import Corner
namespace Wedge.Lift.Merge

variable {p : Play} {u v w q n m d e f t : Nat} {i j k z : Int}

theorem finishTwo (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (wide : p.c≤L) (size : d+e≤L) (l : m≤T) (x : X p.O u v w j m)
    (y : X p.O u v w (j+wt u d+wt u e) (m+d+e))
    (a : Behind p u v w f (m+d+e) (j+wt u d+wt u e))
    (jd : jump p.O (m+d)) (g : Good p u T (m+d) (j+wt u d)) :
    Near p u T L 2 m j (m+d+e) (j+wt u d+wt u e) := by
  obtain ⟨_,_,b,l1,k⟩ := a
  have z := s.one.step r x jd
  have := wt_unit u e
  have r1 := twoParents r s.rot y z b rfl l1 (by unfold offset;omega) k
  have r2 := y.changed (orderedBoard r)
  have h := anyCut r z T g e s.two r2 ⟨d,s.one,Ne.symm s.de,r1⟩
  obtain ⟨k1,h1⟩ := h.bounded (by omega) wide
  exact ⟨_,_,.step s.one jd (.step s.two r2 h1),h1,by omega,by omega⟩

theorem parallelTwo (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (zone : p.Zone) (wide : p.b+p.c≤L) (t : Exit p T) (nice : f≠u ∨ f=p.b)
    (before : ∃ n, m=n+f ∧ jump p.O n)
    (g : Good p u T m j) (l : m≤T) (x : X p.O u v w j m)
    (y : X p.O u v w (j+wt u d+wt u e) (m+d+e))
    (a : Behind p u v w f (m+d+e) (j+wt u d+wt u e)) :
    Near p u T L 2 m j (m+d+e) (j+wt u d+wt u e) := by
  have size := allPairSizes s.one s.two s.de wide
  obtain ⟨_,z⟩ := g
  induction z with
  | stop => omega
  | @step m v1 j z1 e1 j1 g ih =>
    rcases s.all e1 with rfl|rfl|rfl
    · exact finishTwo r s (by omega) size l x y a j1 ⟨_,g⟩
    · rw [show m+d+v1=m+v1+d by omega,show j+wt u d+wt u v1=j+wt u v1+wt u d by omega] at y a ⊢
      exact finishTwo r s.swap (by omega) (by omega) l x y a j1 ⟨_,g⟩
    by_cases h : T<m+v1
    · exact parallelLast r s zone wide t nice l x y before j1 h
    have x1 := s.three.step r x j1
    have := wt_unit u d
    have := wt_unit u e
    have := wt_unit u v1
    have j2 := crossPair r s y x1 (by omega) (by unfold offset;omega)
    have y1 := s.three.step r y j2
    have n1 : m+v1+d+e=m+d+e+v1 := by omega
    have i1 : j+wt u v1+wt u d+wt u e=j+wt u d+wt u e+wt u v1 := by omega
    rw [n1,i1] at ih
    obtain ⟨_,_,v2,v3,a1,a2⟩ := ih ⟨_,rfl,x.changed (orderedBoard r)⟩ (by omega) x1 y1 ⟨_,_,y,rfl,by unfold offset;omega⟩
    exact ⟨_,_,.step e1 j1 v2,.step e1 j2 v3,a1,a2⟩

theorem earlyTwo (r : Order p.a p.b p.c u v w) (zone : p.Zone) (wide : p.b+p.c≤L)
    (x : X p.O u v w i n) (a : Dir p d) (j1 : jump p.O (n+d)) (bd : Bend p n d)
    (c : Dir p f) (j3 : jump p.O (n+f)) (g : Good p u T (n+f) (i+wt u f))
    (l : n+d≤T) (k : n+f≤T) (t1 : Exit p T) (nice : f≠u ∨ f=p.b) (ne : d≠f) :
    Near p u T L 2 (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  obtain ⟨e,et,neq,j2⟩ := bd
  obtain ⟨t,s⟩ := remaining a et neq
  have := radMin p u
  rcases s.all c with rfl|rfl|rfl
  · contradiction
  · exact directWindow r x a c ne l j1 j2 j3 g (by omega) (by omega)
  have x1 := s.one.step r x j1
  have x2 := s.two.step r x1 j2
  have x3 := s.three.step r x j3
  have := wt_unit u d
  have := wt_unit u e
  have := wt_unit u f
  have j4 := crossPair r s x2 x3 (by omega) (by unfold offset;omega)
  have x4 := s.three.step r x2 j4
  have N : n+d+e+f=n+f+d+e := by omega
  have I : i+wt u d+wt u e+wt u f=i+wt u f+wt u d+wt u e := by omega
  rw [N,I] at x4
  obtain ⟨_,_,v1,v2,a1,a2⟩ := parallelTwo r s zone wide t1 nice ⟨_,rfl,x.changed (orderedBoard r)⟩ g k x3 x4
    ⟨_,_,x2,by omega,by unfold offset;omega⟩
  rw [← N,← I] at v2
  exact ⟨_,_,.step s.two j2 (.step s.three j4 v2),v1,a2,a1⟩

theorem closeTwo (r : Order p.a p.b p.c u v w) (zone : p.Zone)
    (wide : p.b+p.c≤L) (t : Exit p T) (x : X p.O u v w i n)
    (a : Dir p d) (j1 : jump p.O (n+d)) (y : Good p u T (n+d) (i+wt u d))
    (c : Dir p f) (j3 : jump p.O (n+f)) (g : Good p u T (n+f) (i+wt u f))
    (l : n≤T) :
    Near p u T L 2 (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  have := a.le
  have := c.le
  by_cases ne : d=f
  · subst f
    obtain ⟨z,h⟩ := y.bounded (L:=L) (by omega) (by omega)
    exact ⟨z,z,h,h,by omega,by omega⟩
  by_cases x1 : T<n+d
  · by_cases x2 : T<n+f
    · have := wt_unit u d
      have := wt_unit u f
      exact ⟨_,_,.stop x1 (by omega),.stop x2 (by omega),by omega,by omega⟩
    exact (crossedTurn r zone wide t x c j3 g a j1 (by omega) x1).flip.1
  by_cases x2 : T<n+f
  · exact crossedTurn r zone wide t x a j1 y c j3 (by omega) x2
  by_cases h : d≠p.b ∧ (f≠u ∨ f=p.b)
  · exact earlyTwo r zone wide x a j1 (prefer r zone x a j1 y (by omega) h.1)
      c j3 g (by omega) (by omega) t h.2 ne
  exact (earlyTwo r zone wide x c j3 (prefer r zone x c j3 g (by omega) (by omega))
    a j1 y (by omega) (by omega) t (by omega) (Ne.symm ne)).flip.1

end Wedge.Lift.Merge
