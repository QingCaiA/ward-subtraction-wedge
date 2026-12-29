import Local

namespace Wedge.Play
variable (w : Play)

def Bad (p n : Nat) := w.S (n+p) ≠ w.S n

theorem sync {q p : Nat} (per : Period w.O q p) (n : Nat) (hn : q+w.a ≤ n) :
    (w.S (n+p)=0 ↔ w.S n=0) ∧ (w.S (n+p)=1 ↔ w.S n=1) ∧
    (w.High (n+p) ↔ w.High n) := by
  have t : w.S (n+p)=0 ↔ w.S n=0 := Iff.of_eq (per n (by omega))
  have u : w.S (n+p)=1 ↔ w.S n=1 := by
    have a := w.one (n-w.a+p)
    have b := w.one (n-w.a)
    rw [show n-w.a+p+w.a=n+p by omega, per _ (by omega)] at a
    rw [Nat.sub_add_cancel (by omega)] at b
    exact a.trans b.symm
  unfold High
  omega

theorem mismatchHigh {q p n : Nat} (per : Period w.O q p) (hn : q+w.a ≤ n)
    (bad : w.Bad p n) : w.High n := by
  have := w.sync per n hn
  unfold High at *
  unfold Bad at bad
  omega

/-- Exact transmission law after the middle option has entered the paired region. -/
theorem transmit (tri : w.c ≤ w.a+w.b) {q p : Nat} (hp : 0 < p) (per : Period w.O q p)
    (n : Nat) (hn : q+w.b ≤ n) :
    w.Bad p (n+w.a) ↔ w.Bad p n ∧ ¬w.O (n+w.a) := by
  have := w.hb
  have J := w.sync per n (by omega)
  have I := w.sync per (n+w.a) (by omega)
  have K := (w.sync per (n+w.a-w.b) (by omega)).2.2
  have a := w.val n
  have b := w.val (n+p)
  have c := w.val (n+w.a)
  have d := w.val (n+w.a+p)
  by_cases h : w.High (n+w.a)
  · have e := w.localColor (n+w.a) (by omega) (by omega) h
      (w.future hp per _ (by omega))
    have g := w.localColor (n+w.a+p) (by omega) (by omega) (I.2.2.mpr h)
      (w.future hp per _ (by omega))
    rw [Nat.add_sub_cancel] at e
    rw [show n+w.a+p-w.a=n+p by omega,show n+w.a+p-w.b=n+w.a-w.b+p by omega,K] at g
    change w.S (n+w.a+p) ≠ w.S (n+w.a) ↔ w.S (n+p) ≠ w.S n ∧ w.S (n+w.a) ≠ 0
    unfold High at *
    omega
  have one := w.one n
  change w.S (n+w.a) = 1 ↔ w.S n=0 at one
  change w.S (n+w.a+p) ≠ w.S (n+w.a) ↔ w.S (n+p) ≠ w.S n ∧ w.S (n+w.a) ≠ 0
  unfold High at *
  omega

theorem chain (tri : w.c ≤ w.a+w.b) {q p : Nat} (hp : 0 < p) (per : Period w.O q p)
    (n : Nat) (hn : q+w.b ≤ n) (k : Nat) :
    w.Bad p (n+k*w.a) ↔ w.Bad p n ∧ ∀ j, 0 < j → j ≤ k → ¬w.O (n+j*w.a) := by
  induction k with
  | zero => simp; intro _ j hj he; omega
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,w.transmit tri hp per _ (by omega),ih]
    constructor
    · rintro ⟨⟨b,e⟩,last⟩
      refine ⟨b,fun j hj le => ?_⟩
      by_cases h : j ≤ k
      · exact e _ hj h
      rw [show j=k+1 by omega,Nat.succ_mul,← Nat.add_assoc]
      exact last
    · rintro ⟨b,e⟩
      refine ⟨⟨b,fun j x y => e _ x (by omega)⟩,?_⟩
      simpa only [Nat.succ_mul, Nat.add_assoc] using e (k+1) (by omega) (by omega)

end Wedge.Play
