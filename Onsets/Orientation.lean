import Line
namespace Wedge.Play
variable (w : Play)

/-- The two non-canonical colors in Low's largest-move invariant. -/
def Invariant (n : Int) : Prop :=
  (w.G n = 2 → w.G (n-w.b) ≠ 0 → w.G (n-w.c)=0 ∧ w.G (n+w.c)=1) ∧
  (w.G n = 3 → w.G (n-w.b) = 0 → w.G (n-w.c)=1 ∧ w.G (n+w.c)=0)

theorem invariant (n : Int) : w.Invariant n := by
  suffices ∀ t : Nat, ∀ j : Int, j < t → w.Invariant j from
    this (n.toNat+1) n (by omega)
  intro t
  induction t with
  | zero =>
    intro j hj
    have h : w.G j=4 := by unfold G; rw [ite_eq_left (by omega)]
    unfold Invariant
    omega
  | succ t ih =>
    intro j hj
    by_cases neg : j < 0
    · have h : w.G j=4 := by unfold G;rw [ite_eq_left neg]
      unfold Invariant
      omega
    have := w.ha
    have := w.hb
    have := w.hc
    have H := w.spec (show 0 ≤ j by omega)
    have H₀ := H.2 0
    have H₁ := H.2 1
    have H₂ := H.2 2
    have E := H.1
    have K := w.pair j
    constructor
    · intro h z
      have c₀ : w.G (j-w.c)=0 := by omega
      refine ⟨c₀,(w.pair _).mpr ?_⟩
      have hc := w.legal (by omega : w.G (j-w.c) ≠ 4)
      by_cases g : w.G (j-w.a)=1
      · have e := (w.pair _).mp g
        have left := (w.bans _ e).2.2
        rw [show j-w.a-w.a+w.c=j+w.c-w.a-w.a by omega] at left
        have right : w.G (j+w.c-w.a-w.b) ≠ 0 := by
          have T := w.bound (show 0 ≤ j-w.b by omega)
          by_cases r : w.G (j-w.b)=1
          · have u := (w.bans _ ((w.pair _).mp r)).2.2
            rwa [show j-w.b-w.a+w.c=j+w.c-w.a-w.b by omega] at u
          have p : w.G (j-w.b)=3 := by omega
          have hb := ((w.lose (show 0 ≤ j-w.c by omega)).mp c₀).2.1
          rw [show j-w.c-w.b=j-w.b-w.c by omega] at hb
          have aa := w.pair (j-w.b)
          have l := w.lose (show 0 ≤ j-w.b by omega)
          have e₁ : w.G (j-w.b-w.b)=0 := by omega
          have e₂ := ((ih (j-w.b) (by omega)).2 p e₁).2
          have e₃ := ((w.lose (show 0 ≤ j-w.b+w.c by omega)).mp e₂).1
          rwa [show j-w.b+w.c-w.a=j+w.c-w.a-w.b by omega] at e₃
        apply (w.lose (by omega)).mpr
        rw [show j+w.c-w.a-w.c=j-w.a by omega]
        exact ⟨left,right,by omega⟩
      · have T := w.bound (show 0 ≤ j-w.a by omega)
        have p : w.G (j-w.a)=3 := by omega
        have r : w.G (j-w.b)=1 := by omega
        have e := (w.pair _).mp r
        rw [show j-w.b-w.a=j-w.a-w.b by omega] at e
        rw [show j+w.c-w.a=j-w.a+w.c by omega]
        exact ((ih (j-w.a) (by omega)).2 p e).2
    · intro h z
      have hb := w.legal (by omega : w.G (j-w.b) ≠ 4)
      have y := ((w.lose (show 0 ≤ j-w.b by omega)).mp z).2.2
      rw [show j-w.b-w.c=j-w.c-w.b by omega] at y
      have r : w.G (j-w.c) ≠ 2 := by
        intro e
        have t' := ((ih (j-w.c) (by omega)).1 e y).2
        rw [Int.sub_add_cancel] at t'
        omega
      have a₂ : w.G (j-w.a)=2 := by omega
      have q := ((w.lose (show 0 ≤ j-w.b by omega)).mp z).1
      rw [show j-w.b-w.a=j-w.a-w.b by omega] at q
      have p := ((ih (j-w.a) (by omega)).1 a₂ q).2
      have u := (w.bans _ z).2.2
      rw [show j-w.a+w.c=j+w.c-w.a by omega] at p
      rw [show j-w.b+w.c=j+w.c-w.b by omega] at u
      refine ⟨by omega,(w.lose (by omega)).mpr ?_⟩
      rw [Int.add_sub_cancel]
      exact ⟨by omega,u,by omega⟩

end Wedge.Play
