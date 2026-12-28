import ExpansionResult
namespace Wedge.Stretch
open Lift

def Classified (a b c p q Q : Nat) :=
  region a b c ∧ Exact a b c p q Q ∧ ¬Multiple a b c p ∧ p=hitGcd a b c p ∧
    (p ∣ a+b ↔ p=a+b) ∧ (p ∣ a+c ↔ p=a+c) ∧ (p ∣ b+c ↔ p=b+c)

theorem underTwo {p d : Nat} (x : 0<d) (y : d<2*p) : p ∣ d ↔ p=d := by
  constructor
  · rintro ⟨k,t⟩
    by_cases z : k=0
    · rw [z,Nat.mul_zero] at t;omega
    by_cases g : k=1
    · rw [g,Nat.mul_one] at t;omega
    have := Nat.mul_le_mul_left p (show 2≤k by omega)
    rw [Nat.mul_comm p 2] at this
    omega
  rintro rfl
  exact Nat.dvd_refl _

theorem named {a b c p q Q : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (eq : p=a+b ∨ p=a+c ∨ p=b+c) : Classified a b c p q Q := by
  obtain ⟨_,_,x,y,z,w⟩ := Ledger.setup h e
  have A : p ∣ a+b ↔ p=a+b := underTwo (by omega) (by omega)
  have H : p ∣ a+c ↔ p=a+c := underTwo (by omega) (by omega)
  have B : p ∣ b+c ↔ p=b+c := underTwo (by omega) (by omega)
  refine ⟨h,e,?_,?_,A,H,B⟩
  · unfold Multiple
    rw [A,H,B];omega
  unfold hitGcd selected
  rcases eq with rfl|rfl|rfl
  · rw [ite_eq_left (A.mpr rfl),ite_eq_right (mt H.mp (by omega)),ite_eq_right (mt B.mp (by omega))]
    simp
  · rw [ite_eq_right (mt A.mp (by omega)),ite_eq_left (H.mpr rfl),ite_eq_right (mt B.mp (by omega))]
    simp
  rw [ite_eq_right (mt A.mp (by omega)),ite_eq_right (mt H.mp (by omega)),ite_eq_left (B.mpr rfl)]
  simp

end Wedge.Stretch
