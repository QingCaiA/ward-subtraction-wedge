import Slab
namespace Wedge.Lift.Merge
variable {p : Play} {u v w n m d e f T L : Nat} {i j k z R : Int}

theorem finishWindow (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (wide : p.c≤L) (size : d+e≤L) (l : m≤T) (x : X p.O u v w j m)
    (y : X p.O u v w (j+wt u d+wt u e) (m+d+e))
    (a : Behind p u v w f (m+d+e) (j+wt u d+wt u e))
    (jd : jump p.O (m+d)) (g : Good p u T (m+d) (j+wt u d)) :
    Near p u T L (radius p u) m j (m+d+e) (j+wt u d+wt u e) := by
  obtain ⟨_,_,b,l1,k⟩ := a
  have z := s.one.step r x jd
  have := wt_unit u e
  have r1 := twoParents r s.rot y z b rfl l1 (by unfold offset;omega) k
  have r2 := y.changed (orderedBoard r)
  have h := anyCut r z T g e s.two r2 ⟨d,s.one,Ne.symm s.de,r1⟩
  obtain ⟨k1,h1⟩ := h.bounded (by omega) wide
  have := radMin p u
  exact ⟨_,_,.step s.one jd (.step s.two r2 h1),h1,by omega,by omega⟩

theorem parallelWindow (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (zone : p.Zone) (wide : p.c≤L) (size : d+e≤L) (last : f≠p.a)
    (g : Good p u T m j) (l : m≤T) (x : X p.O u v w j m)
    (y : X p.O u v w (j+wt u d+wt u e) (m+d+e))
    (a : Behind p u v w f (m+d+e) (j+wt u d+wt u e)) :
    Near p u T L (radius p u) m j (m+d+e) (j+wt u d+wt u e) := by
  obtain ⟨_,z⟩ := g
  induction z with
  | stop => omega
  | @step m v1 j z1 e1 j1 g ih =>
    rcases s.all e1 with rfl|rfl|rfl
    · exact finishWindow r s wide size l x y a j1 ⟨_,g⟩
    · rw [show m+d+v1=m+v1+d by omega,show j+wt u d+wt u v1=j+wt u v1+wt u d by omega] at y a ⊢
      exact finishWindow r s.swap wide (by omega) l x y a j1 ⟨_,g⟩
    by_cases h : T<m+v1
    · have := e1.le
      have := twoWide zone s.one s.two s.de
      have ⟨b,c⟩ := bendDist (.inl s.de) last u j
      exact ⟨_,_,.step e1 j1 (.stop h (by omega)),.stop (by omega) (by omega),c,b⟩
    have x1 := s.three.step r x j1
    have := wt_unit u d
    have := wt_unit u e
    have := wt_unit u v1
    have j2 := crossPair r s y x1 (by omega) (by unfold offset;omega)
    have y1 := s.three.step r y j2
    have n1 : m+v1+d+e=m+d+e+v1 := by omega
    have i1 : j+wt u v1+wt u d+wt u e=j+wt u d+wt u e+wt u v1 := by omega
    rw [n1,i1] at ih
    obtain ⟨_,_,v2,v3,a1,a2⟩ := ih (by omega) x1 y1 ⟨_,_,y,rfl,by unfold offset;omega⟩
    exact ⟨_,_,.step e1 j1 v2,.step e1 j2 v3,a1,a2⟩

theorem earlyWindow (r : Order p.a p.b p.c u v w) (zone : p.Zone) (wide : p.a+p.c≤L)
    (x : X p.O u v w i n) (a : Dir p d) (j1 : jump p.O (n+d)) (bd : Bend p n d)
    (c : Dir p f) (j3 : jump p.O (n+f)) (g : Good p u T (n+f) (i+wt u f))
    (l : n+d≤T) (k : n+f≤T) (last : f≠p.a) (ne : d≠f) :
    Near p u T L (radius p u) (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  obtain ⟨e,et,neq,j2⟩ := bd
  obtain ⟨t,s⟩ := remaining a et neq
  have := radMin p u
  rcases s.all c with rfl|rfl|rfl
  · contradiction
  · exact directWindow r x a c ne l j1 j2 j3 g (by omega) (by omega)
  have size : d+e≤L := by
    have := p.hb
    have := p.hc
    obtain ⟨a1,b1,c1,_,_,_⟩ := s
    unfold Dir at a1 b1 c1
    omega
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
  obtain ⟨_,_,v1,v2,a1,a2⟩ := parallelWindow r s zone (by omega) size last g k x3 x4
    ⟨_,_,x2,by omega,by unfold offset;omega⟩
  rw [← N,← I] at v2
  exact ⟨_,_,.step s.two j2 (.step s.three j4 v2),v1,a2,a1⟩

theorem oneLate (r : Order p.a p.b p.c u v w) (zone : p.Zone) (wide : p.c≤L)
    (x : X p.O u v w i n)
    (a : Dir p d) (j1 : jump p.O (n+d)) (g : Good p u T (n+d) (i+wt u d))
    (c : Dir p f) (l : n+d≤T) (k : T<n+f) :
    Near p u T L (radius p u) (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  have := c.le
  have := p.hb
  have := p.hc
  have last : f≠p.a := by unfold Dir at a;omega
  obtain ⟨e,ed,j2,big,kind⟩ : ∃ e, Dir p e ∧ jump p.O (n+d+e) ∧ p.c<d+e ∧
      (d≠e ∨ d=p.b ∧ e=p.b) := by
    by_cases bd : Bend p n d
    · obtain ⟨e,ed,ne,h⟩ := bd
      exact ⟨e,ed,h,twoWide zone a ed ne,.inl ne⟩
    have ⟨eq,h⟩ := earlyStraight r zone.1 x a j1 g l bd
    have := narrowGeom p zone
    exact ⟨d,a,h,by omega,.inr ⟨eq,eq⟩⟩
  have := ed.le
  have ⟨b1,b2⟩ := bendDist kind last u i
  exact ⟨_,_,.step ed j2 (.stop (by omega) (by omega)),.stop k (by omega),b1,b2⟩

end Wedge.Lift.Merge
