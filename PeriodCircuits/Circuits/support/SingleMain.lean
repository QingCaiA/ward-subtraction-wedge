import ContactBound
namespace Wedge.Single
open Lift Lift.Merge Stretch

def Certified (a b c q u v w : Nat) :=
  let o := loss a b c
  Witness o q u v w ∨ Isolated o q u v w ∨
  ∃ L m, 0<L ∧ L≤a ∧ NearMark o q u w L ∧ L≤m*scale a b c ∧
    ∀ j, 1<j → j≤m → ¬j ∣ (u+v)/scale a b c

def Covered (a b c p q : Nat) :=
  Multiple a b c p ∨ (p ∣ a+b ∧ Certified a b c q a b c) ∨
    (p ∣ a+c ∧ Certified a b c q a c b) ∨ (p ∣ b+c ∧ Certified a b c q b c a)

variable {a b c p q Q u v w : Nat}

theorem ratio {g S m : Nat} (gp : g ∣ p) (p0 : 0<p) (S0 : 0<S)
    (div : p ∣ S) (cap : S≤m*p) (test : ∀ j, 1<j → j≤m → ¬j ∣ S/g) : p=S := by
  obtain ⟨j,e⟩ := div
  rw [Nat.mul_comm] at e
  have hi := Nat.le_of_mul_le_mul_right (show j*p≤m*p by omega) p0
  have y : j ∣ S/g := by
    have g0 := Nat.pos_of_dvd_of_pos gp p0
    refine ⟨p/g,?_⟩
    apply Nat.eq_of_mul_eq_mul_right g0
    rw [Nat.div_mul_cancel (Nat.dvd_trans gp (by rw [e];exact Nat.dvd_mul_left _ _)),
      Nat.mul_assoc,Nat.div_mul_cancel gp,e]
  have : j≤1 := Nat.le_of_not_gt (fun l => test j l hi y)
  have z : j≠0 := by intro t;rw [t,Nat.zero_mul] at e;omega
  rw [show j=1 by omega,Nat.one_mul] at e
  exact e.symm

theorem singleHit (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v) (d : ¬p ∣ u+w) (f : ¬p ∣ v+w)
    (cert : Certified a b c q u v w) : p=u+v ∧ Exact a b c (u+v) q Q := by
  have y := getOnly h e arr hit d f
  have eq : p=u+v := by
    rcases cert with ⟨n,k,x⟩|i|⟨L,m,lo,hi,t,b,r⟩
    · have z := lockMinimum h arr y.per k x p y.stage.per
      exact Nat.le_antisymm (Nat.le_of_dvd (by have := y.pu;omega) hit)
        (z.resolve_right (Nat.ne_of_gt y.stage.1))
    · exact isolate y.stage y.pu hit i
    exact ratio (gcdSieve h e).1.1 e.1 (by have := y.pu;omega) hit
      (quantitative h e arr hit d f lo hi t b) r
  exact ⟨eq,by rwa [← eq]⟩

theorem gcdOnDomain (h : region a b c) (e : Exact a b c p q Q)
    (c1 : Covered a b c p q) : p=hitGcd a b c p := by
  by_cases z : Multiple a b c p
  · exact multipleGcd h e z
  unfold Multiple at z
  rcases c1 with r|⟨x,t⟩|⟨x,t⟩|⟨x,t⟩
  · exact False.elim (z r)
  · have d : ¬p ∣ a+c := fun y => z (.inl ⟨x,y⟩)
    have f : ¬p ∣ b+c := fun y => z (.inr (.inl ⟨x,y⟩))
    have g := (singleHit h e (.inl ⟨rfl,rfl,rfl⟩) x d f t).1
    simpa [hitGcd,selected,x,d,f] using g
  · have d : ¬p ∣ a+b := fun y => z (.inl ⟨y,x⟩)
    have f : ¬p ∣ b+c := fun y => z (.inr (.inr ⟨x,y⟩))
    have g := (singleHit h e (.inr (.inl ⟨rfl,rfl,rfl⟩)) x d (by rwa [Nat.add_comm]) t).1
    simpa [hitGcd,selected,x,d,f] using g
  have d : ¬p ∣ a+b := fun y => z (.inr (.inl ⟨y,x⟩))
  have f : ¬p ∣ a+c := fun y => z (.inr (.inr ⟨y,x⟩))
  have g := (singleHit h e (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))) x
    (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) t).1
  simpa [hitGcd,selected,x,d,f] using g

def Facts (a b c p q Q : Nat) :=
  let o := loss a b c
  Exact a b c p q Q ∧ (p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c) ∧
  (Covered a b c p q → p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) ∧
  (p ∣ a+b → Q=q+a ∧ ∀ n, q+a≤n → nim a b c n≤2) ∧
  (∀ u v w, Arrangement a b c u v w → p ∣ u+v → ¬p ∣ u+w → ¬p ∣ v+w →
    (∃ L, 0<L ∧ L≤p ∧ NearMark o q u w L) ∧
    (∀ L m, 0<L → L≤a → NearMark o q u w L → L≤m*scale a b c → u+v≤m*p) ∧
    (Certified a b c q u v w → p=u+v ∧ Exact a b c (u+v) q Q))

theorem main (h : region a b c) (e : Exact a b c p q Q) : Facts a b c p q Q := by
  refine ⟨e,branchCoverage _ _ _ _ _ _ h e,?_,?_,?_⟩
  · intro z
    have x := gcdOnDomain h e z
    exact ⟨x,by rwa [← x]⟩
  · intro z
    have k := dividesAB _ _ _ _ _ _ h e z
    exact ⟨k.1,k.2.1⟩
  intro u v w arr hit d f
  exact ⟨(getOnly h e arr hit d f).existsContact,fun _ _ => quantitative h e arr hit d f,
    singleHit h e arr hit d f⟩

theorem ordinary (a b c : Nat) (h : region a b c) :
    let g := (encode a b c h).play
    Facts a b c g.scanP g.scanO g.scanG :=
  main h (finiteClassification a b c h).1

end Wedge.Single
