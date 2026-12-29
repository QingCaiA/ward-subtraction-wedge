import PrimeStrip

namespace Wedge.Road
open Single Lift Stretch

def Criterion (a b c : Nat) :=
  room a b c<2*scale a b c ∨
  (2*room a b c≤Nat.gcd (a+b) (c-b) ∧ narrowRoom a b c<2*scale a b c) ∨
  (SafeSum a b c (a+b) ∧ SafeSum a b c (a+c) ∧ SafeSum a b c (b+c))

variable {a b c p q Q S m : Nat}

theorem onLargeGcd (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) (l : S=a+b ∨ S=a+c)
    (d : 2*room a b c≤Nat.gcd (a+b) (c-b)) : p=S := by
  obtain ⟨m,eq⟩ := z.div
  rw [Nat.mul_comm] at eq
  obtain ⟨_,_,ha,hb,hc,_⟩ := Ledger.setup h e
  have short := (branchBounds h e z eq).2.2.1 l
  have d1 : 2*room a b c≤Nat.gcd (m*p) (c-b) := by
    rw [← eq]
    rcases l with rfl|rfl
    · exact d
    rwa [show a+c=a+b+(c-b) by omega,Nat.gcd_add_self_left]
  have m0 : 0<m := by
    by_cases f : m=0
    · rw [f,Nat.zero_mul] at eq;omega
    omega
  have t := Nat.le_of_dvd (Nat.mul_pos m0 (Nat.gcd_pos_of_pos_left (c-b) e.1))
    (gcdBlow p (c-b) m)
  by_cases u : 1<m
  · have y := Nat.mul_le_mul_right (Nat.gcd p (c-b)) (show m≤2*(m-1) by omega)
    rw [Nat.mul_assoc] at y
    omega
  rw [show m=1 by omega,Nat.one_mul] at eq
  exact eq.symm

theorem unitRatio (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) (l : m*scale a b c<2*scale a b c) (eq : S=m*p) : p=S := by
  have f : m<2 := Nat.lt_of_mul_lt_mul_right l
  have : m≠0 := by
    intro v
    obtain ⟨_,_,ha,hb,hc,_⟩ := Ledger.setup h e
    rw [v,Nat.zero_mul] at eq
    unfold Once at z
    omega
  rw [show m=1 by omega,Nat.one_mul] at eq
  exact eq.symm

theorem onCriterion (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) (c1 : Criterion a b c) : p=S := by
  have eq := (Nat.div_mul_cancel z.div).symm
  have b1 := branchBounds h e z eq
  rcases c1 with k|⟨k,d⟩|⟨A,H,B⟩
  · exact unitRatio h e z (Nat.lt_of_le_of_lt b1.1 k) eq
  · by_cases f : S=a+b ∨ S=a+c
    · exact onLargeGcd h e z f k
    have s : S=b+c := by unfold Once at z;omega
    exact unitRatio h e z (Nat.lt_of_le_of_lt (b1.2.1 (.inr s)) d) eq
  apply byPrime h e z
  rcases z with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact A
  · exact H
  exact B

def Verified (a b c p q : Nat) :=
  Criterion a b c ∨ Multiple a b c p ∨
    (∀ S, Once a b c p S → SafeSum a b c S) ∨
    Five.ShortTriple a b c q ∨ Covered a b c p q

theorem wardOn (h : region a b c) (e : Exact a b c p q Q)
    (k : Verified a b c p q) : p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q := by
  suffices p=hitGcd a b c p from ⟨this,by rwa [← this]⟩
  by_cases m : Multiple a b c p
  · exact multipleGcd h e m
  obtain ⟨S,z⟩ := onceOf h e m
  have use (eq : p=S) : p=hitGcd a b c p := by
    have u : p=a+b ∨ p=a+c ∨ p=b+c := by unfold Once at z;omega
    exact (named h e u).2.2.2.1
  rcases k with k|k|k|k|k
  · exact use (onCriterion h e z k)
  · contradiction
  · exact use (byPrime h e z (k S z))
  · exact (Five.byTriple h e k).2.2.1
  exact gcdOnDomain h e k

theorem ordinary (a b c : Nat) (h : region a b c) :
    let w := (encode a b c h).play
    let p := w.scanP
    let q := w.scanO
    let Q := w.scanG
    Exact a b c p q Q ∧ (p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c) ∧
    (∀ S, Once a b c p S →
      Bounds a b c p S (S/p) ∧
      (∀ j k, S/p=j*k → PrimeIndex j → 0<k → Passes a b c (k*p) S j) ∧
      (SafeSum a b c S → p=S)) ∧
    (Verified a b c p q →
      p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) := by
  intro w p q Q
  have e : Exact a b c p q Q := (finiteClassification a b c h).1
  refine ⟨e,branchCoverage _ _ _ _ _ _ h e,?_,wardOn h e⟩
  intro S z
  have eq := (Nat.div_mul_cancel z.div).symm
  exact ⟨branchBounds h e z eq,fun _ _ => primeObstruction h e z eq,byPrime h e z⟩

theorem thin (a b c : Nat) (h : region a b c)
    (small : c-b-2*(b-2*a)=scale a b c) :
    ∃ p q Q, Exact a b c p q Q ∧ p=hitGcd a b c p ∧
      (∀ S, Once a b c p S → p=S) ∧
      (∀ s d, 0<d →
        (Period (loss a b c) s d ↔ hitGcd a b c p ∣ d ∧ q≤s) ∧
        (Period (nim a b c) s d ↔ hitGcd a b c p ∣ d ∧ Q≤s)) := by
  have e := (finiteClassification a b c h).1
  have f : Criterion a b c := .inl (by unfold room;have := h.2.2.1;omega)
  have v := wardOn h e (.inl f)
  exact ⟨_,_,_,e,v.1,fun _ z => onCriterion h e z f,v.2.2⟩

end Wedge.Road
