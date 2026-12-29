import CommonFuture
namespace Wedge.Lift.Merge

variable {g : View} {P : Nat → Prop} {n m u v w q S : Nat}

theorem pullGoal (r : Period (g.diff) (q+1) S) (t : Period P (q+1) S)
    (h : ToGoal g P n) (l : q<m) (eq : n=m+S) : ToGoal g P m := by
  induction h generalizing m with
  | here k =>
    rw [eq,t _ l] at k
    exact .here k
  | @back n d f j _ ih =>
    have := f.pos
    rw [eq,show m+S+d=m+d+S by omega,r _ (by omega)] at j
    exact .back f j (ih (by omega) (by omega))

theorem forwardLock (s : Trio g.game u v w) (r : Period (g.diff) (q+1) (u+v))
    (b : Goal g P) (h : P n)
    (eq : n=m+u) (j : g.diff (m+w)) (a : g.diff m) (lo : q<m)
    (t : Period P (q+1) (u+v)) : ToGoal g P (m+w) := by
  have k := b.closed h s.two (by rwa [eq,Nat.add_assoc,r _ lo])
  rw [eq,Nat.add_assoc,t _ lo] at k
  exact .here (b.closed k s.three j)

theorem forwardFork (s : Trio g.game u v w) (r : Period (g.diff) (q+1) (u+v))
    (lo : q<m) (a : g.diff m) (x : g.diff (m+u))
    (y : g.diff (m+u+u)) : g.diff (m+u+w) := by
  have z : g.diff (m+(u+v)) := by rwa [r _ lo]
  have j : g.diff (m+(u+v)+u) := by
    rwa [show m+(u+v)+u=m+u+(u+v) by omega,r _ (by have := s.one.pos;omega)]
  have f := fillFork s z y (by omega) j
  rwa [show m+(u+v)+u+w=m+u+w+(u+v) by omega,r _ (by omega)] at f

def Previous (g : View) (P : Nat → Prop) (q n u w : Nat) :=
  ∀ m, q<m → g.diff m → n=m+u → g.diff (m+w) → ToGoal g P (m+w)

theorem previousStep {d : Nat} (s : Trio g.game u v w)
    (r : Period (g.diff) (q+1) (u+v)) (t : Period P (q+1) (u+v))
    (a : Dir g.game d) (x : g.diff n) (j : g.diff (n+d)) (z : ToGoal g P (n+d))
    (h : g.diff (n+w) → ToGoal g P (n+w))
    (k : g.diff (n+d+w) → ToGoal g P (n+d+w)) :
    Previous g P q n u w := by
  rintro m l y rfl f
  have := s.three.pos
  rcases s.all a with rfl|rfl|rfl
  · have g1 := forwardFork s r l y x j
    rw [show m+d+w=m+w+d by omega] at g1 h
    exact .back a g1 (h g1)
  · have eq : m+u+d+w=m+w+(u+d) := by omega
    have e : g.diff (m+u+d+w) := by rwa [eq,r _ (by omega)]
    exact pullGoal r t (k e) (by omega) eq
  rw [show m+u+d=m+d+u by omega] at j z
  exact .back s.one j z

theorem spreadThird (s : Trio g.game u v w) (b : Goal g P)
    (r : Period (g.diff) (q+1) (u+v)) (t : Period P (q+1) (u+v))
    (h : ToGoal g P n) (l : q<n) (x : g.diff n) :
    (g.diff (n+w) → ToGoal g P (n+w)) ∧ Previous g P q n u w ∧ Previous g P q n v w := by
  have r' := r
  have t' := t
  rw [Nat.add_comm u v] at r' t'
  induction h with
  | here z =>
    refine ⟨fun j => .here (b.closed z s.three j),?_,?_⟩
    · exact fun _ lo a eq j => forwardLock s r b z eq j a lo t
    exact fun _ lo a eq j => forwardLock s.swap r' b z eq j a lo t'
  | @back n d a j z ih =>
    have := a.pos
    obtain ⟨k,y,f⟩ := ih (by omega) j
    have h1 : g.diff (n+w) → ToGoal g P (n+w) := by
      intro p
      rcases s.all a with rfl|rfl|rfl
      · exact y _ l x rfl p
      · exact f _ l x rfl p
      exact z
    exact ⟨h1,previousStep s r t a x j z h1 k,previousStep s.swap r' t' a x j z h1 k⟩

theorem spreadAll (s : Trio g.game u v w) (b : Goal g P)
    (r : Period (g.diff) (q+1) (u+v)) (t : Period P (q+1) (u+v)) :
    Spreads g P q := by
  intro n l x h d a j
  obtain ⟨k,y,f⟩ := spreadThird s b r t h l x
  have via (e : Nat) (z : Dir g.game e) (eq : d+e=u+v) : ToGoal g P (n+d) := by
    have up : ToGoal g P (n+(u+v)) := by
      clear j k y f
      induction h with
      | here h => exact .here (by rwa [t _ l])
      | @back n i v1 s1 _ ih =>
        have := v1.pos
        have hh := ih (by omega) s1
        rw [show n+i+(u+v)=n+(u+v)+i by omega] at hh
        exact .back v1 (by rwa [show n+(u+v)+i=n+i+(u+v) by omega,r _ (by omega)]) hh
    exact .back z (by rwa [Nat.add_assoc,eq,r _ l]) (by rwa [Nat.add_assoc,eq])
  rcases s.all a with rfl|rfl|rfl
  · exact via _ s.two rfl
  · exact via _ s.one (Nat.add_comm _ _)
  exact k j

end Wedge.Lift.Merge
