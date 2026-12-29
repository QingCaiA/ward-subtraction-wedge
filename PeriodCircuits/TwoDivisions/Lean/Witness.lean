import Cycles

namespace Wedge.Cycles

theorem exceptionalParent :
    region 7 15 18 ∧
    Link (loss 7 15 18) 15 7 18 56 ∧
    ¬Link (loss 7 15 18) 15 7 18 (56-22) ∧
    ¬Link (loss 7 15 18) 15 7 18 (56-33) ∧
    Link (loss 7 15 18) 18 7 15 (56-30) ∧
    Link (loss 7 15 18) 15 7 18 (56-30) ∧
    Link (loss 7 15 18) 7 15 18 (56-30) := by
  let x := 0x692525b48090de00407f
  have eq (n : Nat) (l : n < 80) : x.testBit n = true ↔ loss 7 15 18 n :=
    (Masks.certified 7 15 18 80 x 0x9292da40486f00203f80 0x4800082700201f8000
      (by decide) (by decide) (by decide) (by unfold x Masks.test; decide +kernel) n l).1
  unfold Link
  refine ⟨by unfold region; decide +kernel,⟨(eq _ (by decide)).mp ?_,(eq _ (by decide)).mp ?_⟩,
    fun r => ?_,fun r => ?_,⟨(eq _ (by decide)).mp ?_,(eq _ (by decide)).mp ?_⟩,
    ⟨(eq _ (by decide)).mp ?_,(eq _ (by decide)).mp ?_⟩,
    ⟨(eq _ (by decide)).mp ?_,(eq _ (by decide)).mp ?_⟩⟩
  all_goals try unfold x;decide +kernel
  · exact (show ¬x.testBit 34 = true by unfold x;decide +kernel) ((eq _ (by decide)).mpr r.1)
  · exact (show ¬x.testBit 23 = true by unfold x;decide +kernel) ((eq _ (by decide)).mpr r.1)

def mask0 := 0x198cc6633198cc6631198ce6633198cc623119cce26331d8c4623199c4e263b1c0c463b189c4e36381c0c7638189c7e30381c0c703818fc7e30380000703800fc7ff0000000700000fffff
def mask1 := 0x6633198cc6631198ce6633198cc623119cce26331d8c4623199c4e263b1c0c463b189c4e36381c0c7638189c7e30381c0c703818fc7e30380000703800fc7ff0000000700000fffff00000
def mask2 := 0x804020100804220100804000100844220100c00000108804220180400001900804230000400300800807200000460000800e0700000000001c800e07f80000003800000ffff80000000000

theorem ordinaryContrast : Exact 20 43 52 9 530 550 := by
  have h : region 20 43 52 := by unfold region;decide +kernel
  have eq (n : Nat) (l : n < 600) : mask0.testBit n = true ↔ loss 20 43 52 n :=
    (Masks.certified 20 43 52 600 mask0 mask1 mask2 (by decide) (by decide) (by decide)
      (by unfold Masks.test;decide +kernel) n l).1
  have per : Period (loss 20 43 52) 530 9 := by
    apply loss_extend (by decide) (by decide) (by decide)
    intro n l u
    have e := @Masks.same mask0 530 9 52 (by decide +kernel) n l u
    rw [← propext (eq _ (by omega)),← propext (eq _ (by omega)),e]
  have edge : ¬loss 20 43 52 529 ∧ loss 20 43 52 538 ∧
      loss 20 43 52 532 ∧ ¬loss 20 43 52 535 := by
    rw [← eq 529 (by decide),← eq 538 (by decide),← eq 532 (by decide),← eq 535 (by decide)]
    decide +kernel
  obtain ⟨g,_⟩ := allInputs 20 43 52 h
  suffices ∀ p q Q, Exact 20 43 52 p q Q → Exact 20 43 52 9 530 550 from this _ _ _ g
  intro p q Q v
  obtain ⟨a,b⟩ := ((v.2 530 9 (by decide)).1).mp per
  have e : q=530 := by
    by_cases t : q ≤ 529
    · have r := ((v.2 529 9 (by decide)).1).mpr ⟨a,t⟩
      exact False.elim (edge.1 ((Iff.of_eq (r _ (Nat.le_refl _))).mp edge.2.1))
    omega
  have y : ¬p ∣ 3 := by
    intro k
    have r := ((v.2 530 3 (by decide)).1).mpr ⟨k,b⟩
    exact edge.2.2.2 ((Iff.of_eq (r 532 (by decide))).mpr edge.2.2.1)
  have p9 : p=9 := by
    have z : ∀ i : Fin 10, i.val ∣ 9 → ¬i.val ∣ 3 → i.val=9 := by decide +kernel
    exact z ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) a)⟩ a y
  subst p
  subst q
  have u := (dividesAB 20 43 52 9 530 Q h v (by decide)).1
  rwa [u] at v

end Wedge.Cycles

