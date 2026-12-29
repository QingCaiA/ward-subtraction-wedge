import MiddlePhase
namespace Wedge.Lift.Merge.Refine

variable {p : Play} {u v w n m d e f T L : Nat} {i j k z : Int}

def Exit2 (p : Play) (u T : Nat) :=
  ∀ n, n+p.b≤T → T<n+p.b+p.a → jump p.O n → jump p.O (n+p.b) → jump p.O (n+p.b+p.b) →
    ¬Bend p n p.b → jump p.O (n+p.b+p.b+p.c) ∨
      (u=p.b ∧ jump p.O (n+p.b+p.b+p.a)) ∨ (u≠p.b ∧ (T<n+p.c → jump p.O (n+p.c) → jump p.O (n+p.c+p.a)))

theorem crossedTurn (r : Order p.a p.b p.c u v w) (zone : p.Zone)
    (wide : p.b+p.c≤L) (t : Exit2 p u T)
    (x : X p.O u v w i n)
    (a : Dir p d) (j1 : jump p.O (n+d)) (g : Good p u T (n+d) (i+wt u d))
    (c : Dir p f) (j3 : jump p.O (n+f)) (l : n+d≤T) (k : T<n+f) :
    Near p u T L 2 (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  have := c.le
  have := p.hb
  have := p.hc
  have := wt_unit u d
  have := wt_unit u f
  by_cases bd : Bend p n d
  · obtain ⟨e,b,ne,j2⟩ := bd
    by_cases eq : f=e
    · subst e
      exact ⟨_,_,.step c j2 (.stop (by omega) (by omega)),.stop k (by omega),by omega,by omega⟩
    have s : Trio p d e f := ⟨a,b,c,ne,by omega,Ne.symm eq⟩
    have := wt_unit u e
    have := allPairSizes b c s.ef wide
    have j4 := crossPair r s (b.step r (a.step r x j1) j2) (c.step r x j3)
      (by omega) (by unfold offset;omega)
    exact ⟨_,_,.step b j2 (.step c j4 (.stop (by omega) (by omega))),
      .stop k (by omega),by omega,by omega⟩
  obtain ⟨eq,j2⟩ := earlyStraight r zone.1 x a j1 g l bd
  have h : f=p.c := by unfold Dir at c;omega
  subst d
  subst f
  have := narrowGeom p zone
  have ha : Dir p p.a := .inl rfl
  have := p.ha
  rcases t _ l (by omega) (x.changed (orderedBoard r)) j1 j2 bd with j4|⟨eq,j4⟩|⟨ne,j4⟩
  · exact ⟨_,_,.step a j2 (.step c j4 (.stop (by omega) (by omega))),
      .stop k (by omega),by omega,by omega⟩
  · have va : wt u p.a= -1 := by unfold wt;split <;> omega
    have vc : wt u p.c= -1 := by unfold wt;split <;> omega
    exact ⟨_,_,.step a j2 (.step ha j4 (.stop (by omega) (by omega))),
      .stop k (by omega),by omega,by omega⟩
  have vb : wt u p.b= -1 := by unfold wt;split <;> omega
  have vac : wt u p.c+wt u p.a=0 := by unfold Order at r;unfold wt;split <;> split <;> omega
  exact ⟨_,_,.step a j2 (.stop (by omega) (by omega)),
     .step ha (j4 k j3) (.stop (by omega) (by omega)),by omega,by omega⟩

theorem parallelLast (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (zone : p.Zone) (wide : p.b+p.c≤L) (t : Exit2 p u T) (nice : f≠u ∨ f=p.b)
    (l : m≤T) (x : X p.O u v w j m)
    (y : X p.O u v w (j+wt u d+wt u e) (m+d+e))
    (before : ∃ n, m=n+f ∧ jump p.O n) (jt : jump p.O (m+f)) (k : T<m+f) :
    Near p u T L 2 m j (m+d+e) (j+wt u d+wt u e) := by
  have := p.hb
  have := p.hc
  have := s.three.le
  have := twoWide zone s.one s.two s.de
  have := allPairSizes s.one s.two s.de wide
  have := wt_unit u d
  have := wt_unit u e
  have := wt_unit u f
  have h : Hit p u T L (m+d+e) (j+wt u d+wt u e) (j+wt u d+wt u e) :=
    .stop (by omega) (by omega)
  by_cases eq : f=u
  · have ub := nice.resolve_left (fun g => g eq)
    have w1 : wt u f=1 := by simp [wt,eq]
    have w2 : wt u d= -1 := by simp [wt,show d≠u from eq ▸ s.df]
    have w3 : wt u e= -1 := by simp [wt,show e≠u from eq ▸ s.ef]
    by_cases g : m+p.a≤T
    · have j2 := crossPair r s y (s.three.step r x jt) (by omega) (by unfold offset;omega)
      have size : d+e≤p.a+p.c := by
        obtain ⟨a,b,c,_,_,_⟩ := s
        unfold Dir at a b c
        omega
      exact ⟨_,_,.step s.three jt (.stop k (by omega)),
        .step s.three j2 (.stop (by omega) (by omega)),by omega,by omega⟩
    obtain ⟨n,hn,jn⟩ := before
    subst m
    by_cases bd : Bend p n f
    · obtain ⟨a,ha,ne,ja⟩ := bd
      have wa : wt u a= -1 := by unfold wt;split <;> omega
      have := ha.le
      have z : p.a≤a := by unfold Dir at ha;omega
      exact ⟨_,_,.step ha ja (.stop (by omega) (by omega)),h,by omega,by omega⟩
    have jc := t n (by omega) (by omega) jn (by rw [← ub];exact x.changed (orderedBoard r))
      (by rw [← ub];exact jt) (by rwa [← ub])
    rcases jc with jc|⟨_,ja⟩|⟨no,_⟩
    · rw [← ub] at jc
      have wc : wt u p.c= -1 := by unfold wt;split <;> omega
      exact ⟨_,_,.step s.three jt (.step (.inr (.inr rfl)) jc (.stop (by omega) (by omega))),
        h,by omega,by omega⟩
    · rw [← ub] at ja
      have wa : wt u p.a= -1 := by unfold wt;split <;> omega
      exact ⟨_,_,.step s.three jt (.step (.inl rfl) ja (.stop (by omega) (by omega))),
        h,by omega,by omega⟩
    exact False.elim (no (eq.symm.trans ub))
  have le : wt u d+wt u e≤0 := by
    have := s.de
    unfold wt
    split <;> split <;> omega
  have wf : wt u f= -1 := by simp [wt,eq]
  exact ⟨_,_,.step s.three jt (.stop k (by omega)),h,by omega,by omega⟩

end Wedge.Lift.Merge.Refine
