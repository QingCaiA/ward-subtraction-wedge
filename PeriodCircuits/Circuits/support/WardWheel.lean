import WheelShort
import WheelConverse
import WalkTest

namespace Wedge.Roll
open Road Single Lift Stretch
variable {a b c p q Q S j d m : Nat}

def InRing (a b c : Nat) := ∃ h : region a b c, (Wheel.mk a b c h).Clear

theorem ring (h : region a b c) (g : InRing a b c) (e : Exact a b c p q Q) :
    let f := Wheel.mk a b c h
    (∀ j, f.Correct j) ∧ p=hitGcd a b c p ∧
    (f.OpenPair → p=a+c ∧ Once a b c p (a+c)) ∧
    (¬f.OpenPair → p ∣ a+b ∧ p ∣ a+c ∧ p ∣ b+c ∧ p=2*scale a b c) ∧
    (∃ j t, j<a ∧ t<c-b ∧ f.Finish j t ∧ q=j*(a+c)+c+t+1 ∧
      ∀ s, Q≤s ↔ q+a≤s ∧ ∀ i, f.Pulse j ((j+1)*(a+c)) i → (j+1)*(a+c)+b+i<s) := by
  intro f
  have v : f.Clear := g.choose_spec
  obtain ⟨j,t,k,y⟩ := f.finish
  have u := (Wheel.chosen v y e).2
  have z : f.FinalRow j t ((j+1)*f.H) q := ⟨v,y,rfl,u⟩
  have a1 := Wheel.classify v e
  exact ⟨Wheel.rowLaw v,a1.1,a1.2.1,a1.2.2,_,_,k,y.edge,y,u,z.nim e⟩

def Candidate (a b c S d j : Nat) :=
  Half.Candidate a b c S d j ∧ ¬InRing a b c ∧
  ∀ E F, Walk.OrderSum a b c S E F → Walk.Check d (j*scale a b c) E F

theorem obstruction (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p S) (eq : S=m*p) (part : j ∣ m) (atom : PrimeIndex j) :
    Candidate a b c S (S/j) j := by
  have t : S/p=m := by rw [eq,Nat.mul_div_cancel _ e.1]
  refine ⟨Half.obstruction h e v eq part atom,?_,fun _ _ r =>
    Walk.divisorTest h e v r (by rwa [t]) (by have := atom.1;omega)⟩
  rintro ⟨k,g⟩
  have y := (Wheel.single g e v).2
  rw [← y,Nat.div_self e.1] at t
  have := atom.1
  rw [← t] at part
  have := Nat.le_of_dvd (by decide : 0<1) part
  omega

def Resolved (a b c S : Nat) := ∀ j, ¬Candidate a b c S (S/j) j

theorem single (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p S) (z : Resolved a b c S) : p=S := by
  obtain ⟨k,l⟩ := v.div
  rw [Nat.mul_comm] at l
  by_cases x : 1<k
  · obtain ⟨j,t,s⟩ := primePart x
    exact False.elim (z _ (obstruction h e v l s t))
  have g : 0<k := by
    by_cases y : k=0
    · rw [y,Nat.zero_mul] at l
      have := h.1;have := h.2.1;unfold Once at v;omega
    omega
  rw [show k=1 by omega,Nat.one_mul] at l
  exact l.symm

theorem noEven (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p S) (z : ¬Candidate a b c S (S/2) 2) :
    ¬2 ∣ S/p ∧ (∀ d, S=2*d → ∀ t,
      ¬Period (loss a b c) t d ∧ ¬Period (nim a b c) t d) := by
  have eq := (Nat.div_mul_cancel v.div).symm
  have odd : ¬2 ∣ S/p := by
    intro f
    apply z
    apply obstruction h e v eq f
    exact ⟨by decide,fun i g s => by have := Nat.le_of_dvd (by decide : 0<2) s;omega⟩
  refine ⟨odd,?_⟩
  intro d x t
  have pos : 0<d := by have := h.1;have := h.2.1;unfold Once at v;omega
  have n : ¬p ∣ d := by
    rintro ⟨k,rfl⟩
    apply odd
    rw [x,Nat.mul_comm p,← Nat.mul_assoc,Nat.mul_div_cancel _ e.1]
    exact Nat.dvd_mul_right _ _
  exact ⟨fun a => n (((e.2 _ _ pos).1).mp a).1,fun a => n (((e.2 _ _ pos).2).mp a).1⟩

def Complete (a b c : Nat) :=
  Half.Full a b c ∨ InRing a b c ∨
  (Resolved a b c (a+b) ∧ Resolved a b c (a+c) ∧ Resolved a b c (b+c))

theorem formula (h : region a b c) (e : Exact a b c p q Q) (v : Complete a b c) :
    p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q := by
  suffices p=hitGcd a b c p from ⟨this,by rwa [← this]⟩
  rcases v with u|u|z
  · exact (Half.formula h e u).1
  · exact (ring h u e).2.1
  by_cases w : Multiple a b c p
  · exact multipleGcd h e w
  obtain ⟨t,a1⟩ := onceOf h e w
  have k : Resolved a b c t := by
    rcases z with ⟨u,v,b⟩
    rcases a1 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have y := single h e a1 k
  exact (named h e (by unfold Once at a1;omega)).2.2.2.1

theorem ordinary (a b c : Nat) (h : region a b c) :
    ∃ p q Q, Exact a b c p q Q ∧ (p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c) ∧
      (∀ S, Once a b c p S →
        (∀ E F, Walk.OrderSum a b c S E F → Walk.Frequency p (S/p*scale a b c) E F) ∧
        (Resolved a b c S → p=S) ∧
        (¬Candidate a b c S (S/2) 2 → ¬2 ∣ S/p ∧
          (∀ d, S=2*d → ∀ t, ¬Period (loss a b c) t d ∧ ¬Period (nim a b c) t d))) ∧
      (Complete a b c → p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) := by
  have e := (finiteClassification a b c h).1
  exact ⟨_,_,_,e,branchCoverage _ _ _ _ _ _ h e,fun _ v =>
    ⟨fun _ _ r => Walk.exactSlope h e v r (Nat.div_mul_cancel v.div).symm,
    single h e v,noEven h e v⟩,formula h e⟩

end Wedge.Roll
