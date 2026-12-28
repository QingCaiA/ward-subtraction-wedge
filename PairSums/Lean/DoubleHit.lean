import NoGap
namespace Wedge.Lift
open Necklace

variable {a b c u v w p q Q : Nat}

/-- Two prescribed hits suffice for connectivity. The unused third sum can also be hit. -/
theorem twoSolid (h : region a b c) (e : Exact a b c p q Q) (r : Order a b c u v w)
    (A : p ∣ u+v) (B : p ∣ u+w) : Solid (Live (loss a b c) u v w) := by
  obtain ⟨_,_,ha,hb,hc,_⟩ := Ledger.setup h e
  let g : Play := ⟨a,b,c,ha,hb,hc⟩
  have y : g.Narrow := by
    have x := (encode a b c h).zone.1.1
    obtain ⟨h1,h2,h3⟩ := recovered a b c h
    change (encode a b c h).c < 3*(encode a b c h).a ∧
      2*((encode a b c h).c-(encode a b c h).b)<(encode a b c h).a at x
    rwa [h1,h2,h3] at x
  exact Merge.connected (p:=g) r (makePair r h e A B) y

theorem doubleHit (h : region a b c) (e : Exact a b c p q Q) (r : Order a b c u v w)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) :
    let o := loss a b c
    let P := Live o u v w
    p=D u v w ∧ Exact a b c (D u v w) q Q ∧ Solid P ∧
    (∀ s len, q<s → D u v w≤len →
      Slice o u v w s len=P ∧ Mesh 1 (Slice o u v w s len)) ∧
    (Front o q u v w ↔ Keeps o u v w) ∧ (Weak o u v w ↔ Keeps o u v w) := by
  intro o P
  obtain ⟨st,_,ha,hb,hc,_⟩ := Ledger.setup h e
  have b1 := makePair r h e A B
  have x := twoSolid h e r A B
  have y := x.period b1 st A B C
  have z := b1.onset st A B C (by unfold Order at r;omega)
  have f := (b1.factor st A B C).trans (and_iff_left x)
  exact ⟨y,by rwa [← y],x,z.2.1.mp x,f,b1.equivalence.1.trans f⟩

theorem branches (h : region a b c) (e : Exact a b c p q Q) :
    (p ∣ a+b → p ∣ a+c → ¬p ∣ b+c → p=Nat.gcd (a+b) (a+c)) ∧
    (p ∣ a+b → p ∣ b+c → ¬p ∣ a+c → p=Nat.gcd (a+b) (b+c)) ∧
    (p ∣ a+c → p ∣ b+c → ¬p ∣ a+b → p=Nat.gcd (a+c) (b+c)) := by
  refine ⟨fun A B C => (doubleHit h e (u:=a) (v:=b) (w:=c)
    (.inl ⟨rfl,rfl,rfl⟩) A B C).1,?_,?_⟩
  · intro A B C
    rw [Nat.add_comm a b] at A ⊢
    exact (doubleHit h e (u:=b) (v:=a) (w:=c) (.inr (.inl ⟨rfl,rfl,rfl⟩)) A B C).1
  intro A B C
  rw [Nat.add_comm a c] at A ⊢
  rw [Nat.add_comm b c] at B ⊢
  exact (doubleHit h e (u:=c) (v:=a) (w:=b) (.inr (.inr ⟨rfl,rfl,rfl⟩)) A B C).1

def Multiple (a b c p : Nat) :=
  (p ∣ a+b ∧ p ∣ a+c) ∨ (p ∣ a+b ∧ p ∣ b+c) ∨ (p ∣ a+c ∧ p ∣ b+c)

theorem multipleGcd (h : region a b c) (e : Exact a b c p q Q) (m : Multiple a b c p) :
    p=hitGcd a b c p := by
  have z := (gcdSieve h e).2.2.2
  obtain ⟨s,t,l⟩ := branches h e
  rcases m with ⟨A,H⟩|⟨A,B⟩|⟨H,B⟩
  · by_cases g : p ∣ b+c
    · exact (z A H g).2.symm
    simpa [hitGcd,selected,A,H,g] using (show p=Nat.gcd (a+b) (a+c) from s A H g)
  · by_cases g : p ∣ a+c
    · exact (z A g B).2.symm
    simpa [hitGcd,selected,A,B,g] using (show p=Nat.gcd (a+b) (b+c) from t A B g)
  by_cases g : p ∣ a+b
  · exact (z g H B).2.symm
  simpa [hitGcd,selected,H,B,g] using (show p=Nat.gcd (a+c) (b+c) from l H B g)

theorem ordinary (a b c : Nat) (h : region a b c) :
    ∃ p q Q, Exact a b c p q Q ∧
      (Multiple a b c p → p=hitGcd a b c p) ∧
      ∀ u v w, Order a b c u v w → p ∣ u+v → p ∣ u+w → ¬p ∣ v+w →
        p=Nat.gcd (u+v) (u+w) ∧ Exact a b c (Nat.gcd (u+v) (u+w)) q Q := by
  have e := (allInputs a b c h).1
  refine ⟨_,_,_,e,multipleGcd h e,?_⟩
  intro u v w r A B C
  have z := doubleHit h e r A B C
  exact ⟨z.1,z.2.1⟩

end Wedge.Lift
