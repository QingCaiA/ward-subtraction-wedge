import Orientation

namespace Wedge.Play
variable (w : Play)

def O := loss w.a w.b w.c
noncomputable def S := nim w.a w.b w.c
def High (n : Nat) : Prop := 2 ≤ w.S n
def J (n : Nat) := Hole w.O n w.a w.b w.c

theorem lawO : MoveLaw w.O w.a w.b w.c := law w.ha w.hb w.hc

theorem tag (n : Nat) : w.G n = w.S n := w.natG n

theorem val (n : Nat) : w.S n ≤ 3 := (normalSG _ _ _ n).1

theorem one (n : Nat) : w.S (n+w.a) = 1 ↔ w.O n := pairing w.ha w.hb w.hc n

theorem twoSteps (n : Nat) :
    w.High (n+w.a) ↔ ¬w.O (n+w.a) ∧ ¬w.O n := by
  have := w.one n
  change w.S (n+w.a) = 1 ↔ w.S n = 0 at this
  change 2 ≤ w.S (n+w.a) ↔ w.S (n+w.a) ≠ 0 ∧ w.S n ≠ 0
  omega

theorem future {q p : Nat} (hp : 0 < p) (per : Period w.O q p)
    (i : Nat) (hi : q ≤ i) : ¬w.J i :=
  w.lawO.exclude w.hb w.hc hp (per.later hi)

theorem middle {j : Int} (hj : (w.c : Int) ≤ j)
    (g : w.G j = 2) (x : w.G (j-w.a) = 1) (b : 2 ≤ w.G (j-w.b)) :
    w.G (j-w.a-w.b) ≠ 0 ∧ w.G (j-w.a-w.b+w.a) ≠ 0 ∧
    w.G (j-w.a-w.b+w.b) ≠ 0 ∧ w.G (j-w.a-w.b+w.c) ≠ 0 := by
  have := w.hb
  have := w.hc
  have N := (w.spec (show 0 ≤ j by omega)).1
  have t := w.bound (show 0 ≤ j-w.b by omega)
  have b₃ : w.G (j-w.b)=3 := by omega
  have e := (w.invariant j).1 g (by omega)
  have u := (w.lose (show 0 ≤ j-w.c by omega)).mp e.1
  rw [show j-w.c-w.b=j-w.b-w.c by omega] at u
  have m := w.lose (show 0 ≤ j-w.b by omega)
  have a := w.pair (j-w.b)
  have d := ((w.invariant (j-w.b)).2 b₃ (by omega)).2
  have f := ((w.lose (show 0 ≤ j-w.b+w.c by omega)).mp d).1
  rw [show j-w.a-w.b+w.a=j-w.b by omega,Int.sub_add_cancel,
    show j-w.a-w.b+w.c=j-w.b+w.c-w.a by omega,show j-w.a-w.b=j-w.b-w.a by omega]
  omega

theorem color {n : Nat} (hc : w.c ≤ n) (h : w.High n) :
    w.S n = 3 ↔ w.S (n-w.a) = 2 ∨ (w.S (n-w.a) = 1 ∧ w.S (n-w.b) = 2) := by
  have := w.hb
  have := w.hc
  change 2 ≤ w.S n at h
  rw [← w.tag] at h
  rw [← w.tag,← w.tag,← w.tag,Int.ofNat_sub (by omega : w.a ≤ n),
    Int.ofNat_sub (by omega : w.b ≤ n)]
  have z := w.spec (show (0:Int) ≤ n by omega)
  have K := w.pair n
  have Y := (w.invariant n).2
  have := z.1
  have := z.2 0
  have := z.2 1
  have := z.2 2
  have := w.bound (show (0:Int) ≤ n by omega)
  omega

theorem localColor (n : Nat) (hc : w.c ≤ n) (hn : w.a+w.b ≤ n)
    (h : w.High n) (clear : ¬w.J (n-w.a-w.b)) :
    w.S n=3 ↔ w.S (n-w.a)=2 ∨ (w.S (n-w.a)=1 ∧ w.High (n-w.b)) := by
  rw [w.color hc h]
  unfold High
  refine ⟨by omega,?_⟩
  rintro (e|⟨e,t⟩)
  · exact .inl e
  by_cases b : w.S (n-w.b)=2
  · exact .inr ⟨e,b⟩
  have v := w.val n
  unfold High at h
  have f := w.color hc (show w.High n from h)
  have g : w.S n=2 := by omega
  rw [← w.tag] at g
  rw [← w.tag, Int.ofNat_sub (by omega : w.a ≤ n)] at e
  rw [← w.tag, Int.ofNat_sub (by omega : w.b ≤ n)] at t
  have d := w.middle (j := n) (by omega) g e t
  exfalso
  apply clear
  unfold J Hole O loss
  rw [← w.natG,← w.natG,← w.natG,← w.natG]
  simp only [Int.natCast_add,Int.ofNat_sub (by omega : w.b ≤ n-w.a), Int.ofNat_sub (by omega : w.a ≤ n)]
  exact d

end Wedge.Play
