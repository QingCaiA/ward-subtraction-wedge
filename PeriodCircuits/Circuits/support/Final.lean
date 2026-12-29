import Witness
namespace Wedge

def sieve (a b c p : Nat) : Prop :=
  ∀ d, d < hitGcd a b c p → ¬possible a b c p d

theorem gcdSieve {a b c p q Q : Nat} (h : region a b c) (ex : Exact a b c p q Q) :
    possible a b c p p ∧ 0 < hitGcd a b c p ∧
    (sieve a b c p → p=hitGcd a b c p) ∧
    (p ∣ a+b → p ∣ a+c → p ∣ b+c → p=2*scale a b c ∧ hitGcd a b c p=p) := by
  let w := (encode a b c h).play
  have r : w.a=a ∧ w.b=b ∧ w.c=c := recovered a b c h
  have v : Exact w.a w.b w.c p q Q := by rwa [r.1,r.2.1,r.2.2]
  have k := w.necessary (encode a b c h).zone.1 v
  rw [r.1,r.2.1,r.2.2] at k
  have ha : 0 < a := by rw [← r.1];exact w.ha
  have hb : a < b := by rw [← r.1,← r.2.1];exact w.hb
  have hc : b < c := by rw [← r.2.1,← r.2.2];exact w.hc
  have pos : 0 < hitGcd a b c p := by
    unfold hitGcd selected
    rcases branchCoverage a b c p q Q h ex with u|u|u
    · rw [ite_eq_left u]
      exact Nat.gcd_pos_of_pos_left _ (by omega)
    · rw [ite_eq_left u]
      exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (by omega))
    · rw [ite_eq_left u]
      exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ (by omega))
  refine ⟨k,pos,?_,tripleExact ha ex.1 k⟩
  intro s
  have l := Nat.le_of_dvd pos k.2.1
  exact Nat.le_antisymm l (Nat.le_of_not_gt (fun e => s _ e k))

theorem finiteClassification (a b c : Nat) (h : region a b c) :
    let w := (encode a b c h).play
    let C := a+b+c
    let R := 2*C*(50*(C*C))+25*(C*C)+c
    Exact a b c w.scanP w.scanO w.scanG ∧
    (w.scanP ∣ a+b ∨ w.scanP ∣ a+c ∨ w.scanP ∣ b+c) ∧
    w.scanP ≤ b+c ∧ w.scanO ≤ R ∧ w.scanG ≤ R+b+(b+c)*a ∧
    w.Criterion w.scanP w.scanO (a+b) c (b+c) ∧
    w.Criterion w.scanP w.scanO (a+c) b (b+c) ∧
    w.Criterion w.scanP w.scanO (b+c) a (a+c) ∧
    (w.clear (a+b) c R (b+c) ∨ w.clear (a+c) b R (b+c) ∨ w.clear (b+c) a R (a+c)) ∧
    (sieve a b c w.scanP → w.scanP=hitGcd a b c w.scanP) ∧
    (w.scanP ∣ a+b → w.scanG=w.scanO+a ∧ ∀ n, w.scanO+a ≤ n → nim a b c n ≤ 2) := by
  intro w C R
  have z := (encode a b c h).zone.1
  have r : w.a=a ∧ w.b=b ∧ w.c=c := recovered a b c h
  have ex : Exact w.a w.b w.c w.candidate (w.onset true) (w.onset false) := by
    rw [r.1,r.2.1,r.2.2]
    exact (allInputs _ _ _ h).1
  obtain ⟨_,_,_,j,k,m⟩ := w.boundedAnswer z ex
  rw [← j,← k,← m] at ex
  have ⟨i,u,v,_⟩ := w.boundedAnswer z ex
  have o := w.threeWindows z ex
  have x := w.oneBlank z ex
  have H : w.horizon=R := by
    unfold Play.horizon Play.corridorSize Play.span
    rw [r.1,r.2.1,r.2.2]
  unfold Play.upperG at v
  rw [H] at u v x
  rw [r.2.1,r.2.2] at i
  rw [r.1,r.2.1,r.2.2] at v ex o x
  exact ⟨ex,branchCoverage _ _ _ _ _ _ h ex,i,u,v,o.1,o.2.1,o.2.2,x,
    (gcdSieve h ex).2.2.1,fun b => ⟨(dividesAB _ _ _ _ _ _ h ex b).1,
      (dividesAB _ _ _ _ _ _ h ex b).2.1⟩⟩

end Wedge

