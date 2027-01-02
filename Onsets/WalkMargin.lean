import WalkSpan
namespace Wedge.Walk
open Single Lift.Merge
variable {b : Play} {p q u v w k d i n t r N : Nat}
    {f z : Nat → Nat}

/-- Both orientations of an actual color change yield a two-sided residue bound. -/
theorem meet (s : SoloCase b p q u v w k) (l : q≤n)
    (g : scale b.a b.b b.c ∣ d)
    (h : (Red b.O u w n ∧ Blue b.O u w (n+d)) ∨
         (Blue b.O u w n ∧ Red b.O u w (n+d))) :
    Margin p (k*scale b.a b.b b.c) d := by
  let L := d%p
  have p0 := s.only.stage.1
  have le : L≤d := Nat.mod_le _ _
  have u1 : L<p := Nat.mod_lt _ p0
  have e : n+d-L=n+d/p*p := by have := Nat.div_add_mod' d p;unfold L;omega
  have e1 : (n+d-L)%p=n%p := by rw [e,Nat.add_mul_mod_self_right]
  have e2 : (n+d+(p-L))%p=n%p := by
    rw [show n+d+(p-L)=n+d/p*p+p by omega,Nat.add_mod_right,Nat.add_mul_mod_self_right]
  have x := same s.only (by omega : q≤n+d-L) l e1
  have y := same s.only (by omega : q≤n+d+(p-L)) l e2
  have L0 : 0<L := by
    by_cases a : L=0
    · rw [a,Nat.sub_zero] at x
      rcases h with h|h
      · exact False.elim (unique s.only h.1 (x.2.mp h.2))
      exact False.elim (unique s.only (x.1.mp h.2) h.1)
    omega
  have d1 : scale b.a b.b b.c ∣ L := by
    have z := Nat.dvd_sub g (Nat.dvd_mul_left_of_dvd s.gp (d/p))
    rwa [show d-d/p*p=L by unfold L;have := Nat.div_add_mod' d p;omega] at z
  refine ⟨s.contactSize L0 d1 ?_,?_⟩
  · rcases h with h|h
    · exact ⟨false,n+d,by omega,h.2,x.1.mpr h.1⟩
    exact ⟨true,n+d,by omega,h.2,x.2.mpr h.1⟩
  have h1 : NearMark b.O q u w (p-L) := by
    rw [NearMark]
    rcases h with h|h
    · exact ⟨true,n+d+(p-L),by omega,y.1.mpr h.1,by rw [Nat.add_sub_cancel];exact h.2⟩
    exact ⟨false,n+d+(p-L),by omega,y.2.mpr h.1,by rw [Nat.add_sub_cancel];exact h.2⟩
  have := s.contactSize (by omega) (Nat.dvd_sub s.gp d1) h1
  unfold L at *
  omega

theorem window (s : SoloCase b p q u v w k) (h : Loop b.O p q u v w N f z)
    (t1 : N*t<n*total z 0 N) (t2 : n*total z 0 N<N*(t+1)) :
    Margin p (k*scale b.a b.b b.c) (span (u+w) (v+w) n t) ∧
    Margin p (k*scale b.a b.b b.c) (span (u+w) (v+w) n (t+1)) := by
  have gd (m : Nat) : scale b.a b.b b.c ∣ span (u+w) (v+w) n m :=
    Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_add (dirDiv s.trio.two) (dirDiv s.trio.three)) _)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_add (dirDiv s.trio.one) (dirDiv s.trio.three)) _)
  obtain ⟨⟨i,a,x,y⟩,⟨j,c,m,r⟩⟩ := crosses h.per h.pos h.bit t1 t2
  constructor
  · apply meet s (h.late j) (gd t)
    rw [← c,← h.distance]
    exact .inl ⟨((h.color j).resolve_left (by omega)).2,((h.color (j+n)).resolve_right (by omega)).2⟩
  apply meet s (h.late i) (gd (t+1))
  rw [← a,← h.distance]
  exact .inr ⟨((h.color i).resolve_right (by omega)).2,((h.color (i+n)).resolve_left (by omega)).2⟩

def Frequency (p L E F : Nat) := ∃ N R, N≤p ∧ 0<R ∧ R<N ∧ p ∣ span E F N R ∧
  ∀ n t, N*t<n*R → n*R<N*(t+1) →
    Margin p L (span E F n t) ∧ Margin p L (span E F n (t+1))

theorem density (s : SoloCase b p q u v w k) :
    Frequency p (k*scale b.a b.b b.c) (u+w) (v+w) := by
  obtain ⟨N,f,z,h⟩ := loopExists s.only
  have c := h.nonconstant s.only
  exact ⟨N,_,h.size,c.1,c.2,h.sum,fun _ _ => window s h⟩

end Wedge.Walk
