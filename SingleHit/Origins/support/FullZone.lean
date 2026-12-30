import NarrowOdd
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

open Stretch Lift
set_option maxHeartbeats 1500000
variable {W S : Nat}

theorem zoneInput (lw : 8≤W) (ln : 2≤n)
    (a1 : a=(n+1)*W-5) (b1 : b=2*a+3) (c1 : c=b+W) :
    region a b c ∧ (b-a)/(c-b)=n ∧ (b-a)%(c-b)=W-2 ∧ narrowRoom a b c≤2 := by
  have t := Nat.le_mul_of_pos_left W (by omega : 0<n+1)
  rw [Nat.succ_mul] at a1 t
  have e : b-a=(W-2)+n*W := by omega
  have m : c-b=W := by omega
  have d : (b-a)/(c-b)=n := by
    rw [e,m,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega : W-2<W),Nat.zero_add]
  have f : (b-a)%(c-b)=W-2 := by
    rw [e,m,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  unfold region narrowRoom
  dsimp only
  omega

theorem formulaOf (h : region a b c) (e : Exact a b c p q Q)
    (f : ∀ S, Once a b c p S → p=S) :
    p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q := by
  suffices p=hitGcd a b c p from ⟨this,by rwa [← this]⟩
  by_cases m : Multiple a b c p
  · exact multipleGcd h e m
  obtain ⟨t,z⟩ := onceOf h e m
  have := f t z
  exact (named h e (by unfold Once at z;omega)).2.2.2.1

theorem zoneOnce (lw : 8≤W) (fw : W%2=0) (ln : 2≤n)
    (a1 : a=(n+1)*W-5) (b1 : b=2*a+3) (c1 : c=b+W)
    (ex : Exact a b c p q Q) : ∀ S, Once a b c p S → p=S := by
  obtain ⟨h,_,_,w⟩ := zoneInput lw ln a1 b1 c1
  have f : ((n+1)*W)%2=0 := by rw [Nat.mul_mod,fw];simp
  have := Nat.le_mul_of_pos_left W (by omega : 0<n+1)
  have odd : AllOdd a b c := by unfold AllOdd;omega
  intro S z
  by_cases y : S=a+b ∨ S=b+c
  · exact oddOuter h ex odd z y (by omega)
  rcases z with ⟨rfl,_⟩|⟨rfl,t,x,z⟩|⟨rfl,_⟩
  · omega
  · exact (evenWidth h ex lw fw ln a1 b1 c1 t x z).1
  omega

/-- No prior information on the hit branch is needed. -/
theorem wholeZone (lw : 8≤W) (fw : W%2=0) (ln : 2≤n)
    (a1 : a=(n+1)*W-5) (b1 : b=2*a+3) (c1 : c=b+W) :
    region a b c ∧ ∃ p q Q, Exact a b c p q Q ∧ (∀ S, Once a b c p S → p=S) ∧
      p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q := by
  have h := (zoneInput lw ln a1 b1 c1).1
  have e := (finiteClassification a b c h).1
  have u := zoneOnce lw fw ln a1 b1 c1 e
  exact ⟨h,_,_,_,e,u,formulaOf h e u⟩
end Wedge.Circuit
