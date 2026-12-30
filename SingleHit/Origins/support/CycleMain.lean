import SampleEvidence
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

open Lift Stretch
variable {S : Nat}

/-- Unlike Retain, the ambient d here is the proposed *least* period. -/
def LeastOption (a b c S m d : Nat) :=
  1<m ∧ 0<d ∧ S=m*d ∧ Once a b c d S ∧
    (∀ j, j ∣ m → PrimeIndex j → Retain a b c S j (S/j)) ∧
    (S=a+b → Consistent a b c a b c d m True) ∧
    (S=a+c → Consistent a b c a c b d m True) ∧
    (S=b+c → Consistent a b c b c a d m True)

theorem least (h : region a b c) (ex : Exact a b c p q Q)
    (v : Once a b c p S) (eq : S=m*p) (l : 1<m) : LeastOption a b c S m p := by
  refine ⟨l,ex.1,eq,v,fun _ => restrict h ex v eq,?_⟩
  have := h.1
  have := h.2.1
  rcases v with ⟨rfl,x,y,z⟩|⟨rfl,x,y,z⟩|⟨rfl,x,y,z⟩
  · exact ⟨fun _ => together h ex (.inl ⟨rfl,rfl,rfl⟩) x y z eq (Nat.dvd_refl _) l (fun _ => rfl),
      by intro;omega,by intro;omega⟩
  · exact ⟨by intro;omega,fun _ => together h ex (.inr (.inl ⟨rfl,rfl,rfl⟩)) x y
      (by rwa [Nat.add_comm]) eq (Nat.dvd_refl _) l (fun _ => rfl),by intro;omega⟩
  exact ⟨by intro;omega,by intro;omega,fun _ => together h ex (.inr (.inr ⟨rfl,rfl,rfl⟩)) x
    (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) eq (Nat.dvd_refl _) l (fun _ => rfl)⟩

theorem cut (h : region a b c) (ex : Exact a b c p q Q)
    (v : Once a b c p S) : p=S ∨ LeastOption a b c S (S/p) p := by
  have e := Nat.div_mul_cancel v.div
  by_cases z : 1<S/p
  · exact .inr (least h ex v e.symm z)
  have y : 0<S/p := by
    apply Nat.div_pos _ ex.1
    apply Nat.le_of_dvd _ v.div
    have := h.1;have := h.2.1;unfold Once at v;omega
  rw [show S/p=1 by omega,Nat.one_mul] at e
  exact .inl e

theorem half (h : region a b c) (ex : Exact a b c p q Q)
    (v : Once a b c p S) (eq : S=2*d)
    (t : ∀ k r, 2 ∣ k → ¬LeastOption a b c S k r) :
    ∀ i, ¬Period (loss a b c) i d ∧ ¬Period (nim a b c) i d := by
  have dp : 0<d := by have := h.1;have := h.2.1;unfold Once at v;omega
  have no : ¬p ∣ d := by
    rintro ⟨k,b⟩
    have e1 : S=2*k*p := by rw [eq,b,Nat.mul_comm p,Nat.mul_assoc]
    have kp : 0<k := by
      by_cases z : k=0
      · rw [z,Nat.mul_zero] at b;omega
      omega
    exact t _ _ (Nat.dvd_mul_right 2 k) (least h ex v e1 (by omega))
  exact fun i => ⟨fun y => no (((ex.2 _ _ dp).1.mp y).1),fun y => no (((ex.2 _ _ dp).2.mp y).1)⟩

def Clear (a b c S : Nat) := ∀ m d, ¬LeastOption a b c S m d

theorem game (a b c : Nat) (h : region a b c) :
    ∃ p q Q, Exact a b c p q Q ∧ (p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c) ∧
      (∀ S, Once a b c p S → (Done a b c S ∨ Clear a b c S) → p=S) ∧
      (Clear a b c (a+b) ∧ Clear a b c (a+c) ∧ Clear a b c (b+c) →
        p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) := by
  have e := (finiteClassification a b c h).1
  refine ⟨_,_,_,e,branchCoverage _ _ _ _ _ _ h e,?_,?_⟩
  · intro S v z
    rcases z with y|y
    · exact single h e v y
    exact (cut h e v).resolve_right (y _ _)
  rintro ⟨x,y,z⟩
  apply formulaOf h e
  intro S v
  have a1 : Clear a b c S := by
    rcases v with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  exact (cut h e v).resolve_right (a1 _ _)

#print axioms Wedge.Circuit.decomposition
#print axioms Wedge.Circuit.fourTurns
#print axioms Wedge.Circuit.color_iff
#print axioms Wedge.Circuit.margins
#print axioms Wedge.Circuit.uniform
#print axioms Wedge.Circuit.least
#print axioms Wedge.Circuit.oddLower
#print axioms Wedge.Circuit.oddOuter
#print axioms Wedge.Circuit.excludeB
#print axioms Wedge.Circuit.evenWidth
#print axioms Wedge.Circuit.wholeZone
#print axioms Wedge.Circuit.scaledZone
#print axioms Wedge.Circuit.noHalf
#print axioms Wedge.Circuit.half
#print axioms Wedge.Circuit.game
#print axioms Wedge.Circuit.checked53
#print axioms Wedge.Circuit.checked65
#print axioms Wedge.Circuit.checked75
#print axioms Wedge.Circuit.noAnchor
end Wedge.Circuit
