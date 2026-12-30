import CollisionFamily

namespace Wedge.Residue
open Circuit Road Single
variable {a b c p q Q S j d : Nat}

def Viable (a b c S m d : Nat) :=
  PhaseOption a b c S m d ∧ ¬d ∣ 2*(a+b+c-S) ∧ ¬d ∣ 3*(a+b+c-S)

theorem exclusion (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) : ¬p ∣ 2*(a+b+c-S) ∧ ¬p ∣ 3*(a+b+c-S) := by
  rcases z with ⟨rfl,t,x,y⟩|⟨rfl,t,x,y⟩|⟨rfl,t,x,y⟩
  · rw [show a+b+c-(a+b)=c by omega]
    exact order h e (.inl ⟨rfl,rfl,rfl⟩) t x y
  · rw [show a+b+c-(a+c)=b by omega]
    exact order h e (.inr (.inl ⟨rfl,rfl,rfl⟩)) t x (by rwa [Nat.add_comm])
  rw [show a+b+c-(b+c)=a by omega]
  exact order h e (.inr (.inr ⟨rfl,rfl,rfl⟩)) t (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm])

theorem reduction (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) : p=S ∨ Viable a b c S (S/p) p := by
  rcases phaseCut h e z with y|y
  · exact .inl y
  exact .inr ⟨y,exclusion h e z⟩

theorem half (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) (eq : S=2*d)
    (cut : ∀ m t, 2 ∣ m → ¬Viable a b c S m t) :
    ∀ i, ¬Period (loss a b c) i d ∧ ¬Period (nim a b c) i d := by
  have dp : 0<d := by have := h.1;have := h.2.1;unfold Once at z;omega
  have no : ¬p ∣ d := by
    rintro ⟨k,rfl⟩
    have e1 : S=2*k*p := by rw [eq,Nat.mul_comm p,Nat.mul_assoc]
    have kp : 0<k := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left _ _) dp
    exact cut _ _ (Nat.dvd_mul_right 2 k) ⟨phaseLeast h e z e1 (by omega),exclusion h e z⟩
  exact fun i => ⟨fun g => no (((e.2 _ _ dp).1.mp g).1),fun g => no (((e.2 _ _ dp).2.mp g).1)⟩

theorem allInputs (h : region a b c) :
    ∃ p q Q, Exact a b c p q Q ∧ (p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c) ∧
    (∀ S, Once a b c p S → p=S ∨ Viable a b c S (S/p) p) ∧
    ((∀ S, S=a+b ∨ S=a+c ∨ S=b+c → ∀ m d, ¬Viable a b c S m d) →
       p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) := by
  have e := (finiteClassification _ _ _ h).1
  refine ⟨_,_,_,e,branchCoverage _ _ _ _ _ _ h e,fun _ => reduction h e,?_⟩
  intro y
  apply formulaOf h e
  intro w z
  exact (reduction h e z).resolve_right (y w (by unfold Once at z;omega) _ _)

/-- This whole A branch has no even shortening factor. -/
theorem outerEven {x W : Nat} (a1 : a=4*W+x) (a2 : b=2*a+x) (a3 : c=b+W)
    (h : region a b c) (e : Exact a b c p q Q) (z : Once a b c p (a+b)) :
    ∀ i, ¬Period (loss a b c) i (2*(3*W+x)) ∧ ¬Period (nim a b c) i (2*(3*W+x)) := by
  have v := h.1; have u := h.2.1
  have g := (exclusion h e z).1
  rw [show a+b+c-(a+b)=c by omega] at g
  have d : 0<2*(3*W+x) := by omega
  have k : 2*(3*W+x) ∣ 2*c := ⟨3,by omega⟩
  have no := fun y => g (Nat.dvd_trans y k)
  exact fun i => ⟨fun f => no (((e.2 _ _ d).1.mp f).1),fun f => no (((e.2 _ _ d).2.mp f).1)⟩

end Wedge.Residue

#print axioms Wedge.Ripple.rows
#print axioms Wedge.Ripple.primitive
#print axioms Wedge.Ripple.conflict
#print axioms Wedge.Ripple.exactH
#print axioms Wedge.Ripple.scaled
#print axioms Wedge.Ripple.givenFamily
#print axioms Wedge.Residue.allocate
#print axioms Wedge.Circuit.withPhases
#print axioms Wedge.Residue.filled
#print axioms Wedge.Residue.order
#print axioms Wedge.Residue.reduction
#print axioms Wedge.Residue.half
#print axioms Wedge.Residue.allInputs
#print axioms Wedge.Residue.outerEven

