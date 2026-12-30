import Linked
import WardWheel
namespace Wedge.Strands
open Single Road Lift Stretch
variable {a b c p q Q S j d m : Nat}

def Keep (a b c S j d : Nat) :=
  Roll.Candidate a b c S d j ∧
  ∀ n, let l := j*scale a b c
       let o := loss a b c
       (S=a+b → Joint o a b c d l n) ∧
       (S=a+c → Joint o a c b d l n) ∧
       (S=b+c → Joint o b c a d l n)

theorem restrict (h : region a b c) (e : Exact a b c p q Q) (v : Once a b c p S)
    (eq : S=m*p) (part : j ∣ m) (atom : PrimeIndex j) : Keep a b c S j (S/j) := by
  refine ⟨Roll.obstruction h e v eq part atom,?_⟩
  obtain ⟨t,r⟩ := part
  have a1 : S/j=t*p := by rw [eq,r,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by have := atom.1;omega)]
  have dl : p ∣ S/j := by rw [a1]; exact Nat.dvd_mul_left p t
  have eq2 : S=j*(S/j) := by rw [a1,eq,r,Nat.mul_assoc]
  intro n
  have := h.1
  have := h.2.1
  have z := ordinary (j:=j) h e dl n
  rcases v with ⟨rfl,x,y,w⟩|⟨rfl,x,y,w⟩|⟨rfl,x,y,w⟩
  · exact ⟨fun _ => z.1 eq2 x y w,fun l => False.elim (by omega),fun l => False.elim (by omega)⟩
  · exact ⟨fun l => False.elim (by omega),fun _ => z.2.1 eq2 x y w,fun l => False.elim (by omega)⟩
  exact ⟨fun l => False.elim (by omega),fun l => False.elim (by omega),fun _ => z.2.2 eq2 x y w⟩

def Done (a b c S : Nat) := ∀ j, ¬Keep a b c S j (S/j)

theorem single (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p S) (z : Done a b c S) : p=S := by
  obtain ⟨k,l⟩ := v.div
  rw [Nat.mul_comm] at l
  by_cases x : 1<k
  · obtain ⟨j,t,s⟩ := primePart x
    exact False.elim (z _ (restrict h e v l s t))
  have g : 0<k := by
    by_cases y : k=0
    · rw [y,Nat.zero_mul] at l
      have := h.1;have := h.2.1;unfold Once at v;omega
    omega
  rw [show k=1 by omega,Nat.one_mul] at l
  exact l.symm

theorem formula (h : region a b c) (e : Exact a b c p q Q)
    (z : Done a b c (a+b) ∧ Done a b c (a+c) ∧ Done a b c (b+c)) :
    p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q := by
  suffices p=hitGcd a b c p from ⟨this,by rwa [← this]⟩
  by_cases w : Multiple a b c p
  · exact multipleGcd h e w
  obtain ⟨t,a1⟩ := onceOf h e w
  have k : Done a b c t := by
    rcases z with ⟨u,v,b⟩
    rcases a1 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have y := single h e a1 k
  exact (named h e (by unfold Once at a1;omega)).2.2.2.1

theorem game (a b c : Nat) (h : region a b c) :
    ∃ p q Q, Exact a b c p q Q ∧ (p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c) ∧
      (∀ S, Once a b c p S → Done a b c S → p=S) ∧
      (Done a b c (a+b) ∧ Done a b c (a+c) ∧ Done a b c (b+c) →
        p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) := by
  have e := (finiteClassification a b c h).1
  exact ⟨_,_,_,e,branchCoverage _ _ _ _ _ _ h e,fun _ v => single h e v,formula h e⟩
#print axioms Wedge.Tiling.mass
#print axioms Wedge.Strands.commonSlope
#print axioms Wedge.Strands.excludeHalf
#print axioms Wedge.Strands.ordinary
#print axioms Wedge.Strands.game
end Wedge.Strands
