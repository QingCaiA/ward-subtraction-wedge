import Sharp
namespace Wedge.Lift
open Necklace

variable {a b c u v w p q Q n : Nat} {i j : Int}

/-- An event is retained if some actual continuation reaches strictly beyond q. -/
inductive Retained (o : Nat → Prop) (u v w q : Nat) : Nat → Prop where
  | late {m : Nat} : q<m → Retained o u v w q m
  | back {m d : Nat} {e : Int} : Edge u v w d e → jump o (m+d) →
      Retained o u v w q (m+d) → Retained o u v w q m

theorem retainedUnique (h : region a b c) (ex : Exact a b c p q Q)
    (r : Order a b c u v w) (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w)
    (t : Retained (loss a b c) u v w q n)
    (x : X (loss a b c) u v w i n) (y : X (loss a b c) u v w j n) : i=j := by
  have b1 := makePair r h ex A B
  have z := twoSolid h ex r A B
  obtain ⟨l,_,k,_,g⟩ := b1.extremes (Ledger.setup h ex).1 A B C
  induction t generalizing i j with
  | @late n u1 =>
    have d := Int.dvd_sub y.phase x.phase
    rw [show (n:Int)-j*u-(n-i*u)=i*(u:Int)-j*u by omega] at d
    exact z.inject b1 k (fun a m => (g a m).1) (x.live b1 u1) (y.live b1 u1) d
  | back d e _ ih =>
    have := ih (x.step d e) (y.step d e)
    omega

theorem mainResult (h : region a b c) (ex : Exact a b c p q Q)
    (r : Order a b c u v w) (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) :
    let o := loss a b c
    let P := Live o u v w
    p=Nat.gcd (u+v) (u+w) ∧ Exact a b c (Nat.gcd (u+v) (u+w)) q Q ∧
    Solid P ∧
    (∀ s len, q<s → D u v w≤len → Slice o u v w s len=P ∧ Mesh 1 (Slice o u v w s len)) ∧
    (∀ s, Mesh 3 (Slice o u v w s (u+w))) ∧
    (∀ s, u=a → Mesh 2 (Slice o u v w s (u+w))) ∧
    (∀ s, ¬Mesh 2 (Slice o u v w s (u+w)) →
      ∃ n, n+b<s ∧ s≤n+b+a ∧ BlockedB o a b c n) ∧
    (∀ n i j, Retained o u v w q n → X o u v w i n → X o u v w j n → i=j) := by
  intro o P
  obtain ⟨_,exactD,solid,tails,_⟩ := doubleHit h ex r A B C
  exact ⟨periodByWindow h ex r A B C,exactD,solid,tails,fun s => (windowsF h r s).1,
    fun s => (windowsF h r s).2.1,fun s => (windowsF h r s).2.2,
    fun _ _ _ => retainedUnique h ex r A B C⟩

end Wedge.Lift
