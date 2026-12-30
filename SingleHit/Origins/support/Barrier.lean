import Gate

namespace Wedge.Play
variable (w : Play)

theorem flips {q p n : Nat} (per : Period w.O q p) (hn : q+w.b ≤ n)
    (bad : w.Bad p n) : w.O (n+w.c) = w.O (n-w.b) := by
  have := w.hb
  have h := w.mismatchHigh per (by omega) bad
  have h' := (w.sync per n (by omega)).2.2.mpr h
  have h₁ := w.val n
  have h₂ := w.val (n+p)
  have u := w.invariant (n:Int)
  have v := w.invariant (↑(n+p):Int)
  unfold Invariant at u v
  rw [← Int.ofNat_sub (by omega : w.b ≤ n),← Int.natCast_add,w.tag,w.tag,w.tag] at u
  rw [← Int.ofNat_sub (by omega : w.b ≤ n+p),← Int.natCast_add,w.tag,w.tag,w.tag,
    show n+p-w.b=n-w.b+p by omega,show n+p+w.c=n+w.c+p by omega] at v
  have s : w.S (n-w.b+p)=0 ↔ w.S (n-w.b)=0 := Iff.of_eq (per _ (by omega))
  have t : w.S (n+w.c+p)=0 ↔ w.S (n+w.c)=0 := Iff.of_eq (per _ (by omega))
  unfold High at h h'
  unfold Bad at bad
  apply propext
  change w.S (n+w.c)=0 ↔ w.S (n-w.b)=0
  by_cases x : w.S (n-w.b)=0 <;> grind (splits := 25) -ring only

theorem noBridge {q p n : Nat} (hp : 0 < p) (per : Period w.O q p)
    (hn : q+w.b ≤ n) (bad : w.Bad p n) (h : ¬w.O (n+w.a)) :
    ¬Period w.O q (w.a+w.b) ∧ ¬Period w.O q (w.a+w.c) := by
  have := w.hb
  have := w.hc
  have H := w.mismatchHigh per (by omega) bad
  have HH := w.twoSteps (n-w.a)
  rw [Nat.sub_add_cancel (by omega)] at HH
  obtain ⟨u,v⟩ := HH.mp H
  have f := w.flips per hn bad
  constructor
  · intro ab
    have b := ab (n-w.b) (by omega)
    have a := ab (n-w.a) (by omega)
    rw [show n-w.b+(w.a+w.b)=n+w.a by omega] at b
    rw [show n-w.a+(w.a+w.b)=n+w.b by omega] at a
    have z := w.future hp per n (by omega)
    exact z ⟨u,h,by rwa [a],by rwa [f,← b]⟩
  · intro ac
    have b := ac (n-w.b) (by omega)
    have a := ac (n-w.a) (by omega)
    rw [show n-w.a+(w.a+w.c)=n+w.c by omega] at a
    rw [show n-w.b+(w.a+w.c)=n+(w.a+w.c)-w.b by omega] at b
    have e := (w.lawO _).mp (show ¬w.O (n+(w.a+w.c)) by rw [ac n (by omega)];exact u)
    rw [show n+(w.a+w.c)-w.a=n+w.c by omega,show n+(w.a+w.c)-w.c=n+w.a by omega,
      b,← f,a] at e
    grind only

theorem sumCeiling (tri : w.c ≤ w.a+w.b) {q p : Nat} (hp : 0 < p)
    (per : Period w.O q p) (sum : p ∣ w.a+w.b ∨ p ∣ w.a+w.c) :
    Period w.S (q+w.a+w.b) p := by
  intro n hn
  apply Classical.byContradiction
  intro bad
  have e := w.transmit tri hp per (n-w.a) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e
  have z := w.noBridge hp per (by omega) (e.mp bad).1 (by rw [Nat.sub_add_cancel (by omega)]; exact (e.mp bad).2)
  rcases sum with ⟨k,u⟩|⟨k,u⟩
  · exact z.1 (by rw [u,Nat.mul_comm]; exact per.mul k)
  · exact z.2 (by rw [u,Nat.mul_comm]; exact per.mul k)

end Wedge.Play
