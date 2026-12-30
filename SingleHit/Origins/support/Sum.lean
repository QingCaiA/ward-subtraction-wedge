import Colors

namespace Wedge.Play
variable (w : Play)

theorem tricolor (s : w.Zone) {q : Nat} (ab : Period w.O q (w.a+w.b))
    (n : Nat) (lo : q+w.a ≤ n) (large : w.a+w.b ≤ n) :
    w.S n ≤ 2 := by
  have := w.ha
  have := w.hb
  have := w.hc
  have g := s
  unfold Zone Narrow at g
  have v := w.val n
  apply Classical.byContradiction
  intro h
  have k : w.G n = 3 := by rw [w.tag];omega
  have t := (w.twoSteps (n-w.a))
  rw [Nat.sub_add_cancel (by omega)] at t
  obtain ⟨x,y⟩ := t.mp (by unfold High;omega)
  have j := ab (n-w.a) (by omega)
  rw [show n-w.a+(w.a+w.b)=n+w.b by omega] at j
  have r := w.forwardTwo s.1 ab n (by omega)
  have l := w.forwardTwo s.1 ab (n-w.a) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at l
  have u : w.O (n+w.a) := by grind only
  have z : w.O (n-w.a+w.b) := by grind only
  have E (i : Nat) (hi : q ≤ i) (a : w.Z i) (d : Nat) (o : w.O d)
      (e : i+(w.a+w.b)=d+w.c) : False := by
    have p := ab i hi
    rw [e] at p
    unfold Z at a
    rw [w.tag] at a
    apply w.lawO.rot.rot.push _ o
    rw [p]
    exact a
  rcases w.threeMark s n (by omega) k with b|b
  · apply E (n+w.c-w.b) (by omega) _ _ u (by omega)
    rwa [show (↑(n+w.c-w.b):Int)=n+w.c-w.b by omega]
  · apply E (n+w.c-2*w.a) (by omega) _ _ z (by omega)
    rwa [show (↑(n+w.c-2*w.a):Int)=n+w.c-2*w.a by omega]

theorem sumLift (s : w.Zone) {q p : Nat} (ab : Period w.O q (w.a+w.b))
    (per : Period w.O q p) (l : w.b ≤ q) : Period w.S (q+w.a) p := by
  intro n hn
  have x := w.sync per n hn
  have y := w.tricolor s ab n hn (by omega)
  have z := w.tricolor s ab (n+p) (by omega) (by omega)
  omega

theorem exactSum (s : w.Zone) (g : w.Positive) (l : w.b ≤ w.cut)
    (d : w.cycle ∣ w.a+w.b) :
    w.start = w.cut+w.a ∧ Exact w.a w.b w.c w.cycle w.cut (w.cut+w.a) ∧
      ∀ n, w.cut+w.a ≤ n → w.S n ≤ 2 := by
  have := w.ha
  have := w.hb
  have := w.hc
  have t : w.c ≤ w.a+w.b := by have z := s; unfold Zone Narrow at z;omega
  obtain ⟨hp,_,per,test⟩ := w.returnSpec g
  have ab := (test w.cut _ (by omega : 0 < w.a+w.b)).mpr ⟨d,Nat.le_refl _⟩
  have lift := w.sumLift s ab per l
  obtain ⟨_,lo,_,_,e⟩ := w.classify g t (by omega)
  have up := ((e.2 _ _ hp).2.mp lift).2
  have eq : w.start = w.cut+w.a := by omega
  rw [eq] at e
  exact ⟨eq,e,fun n h => w.tricolor s ab _ h (by omega)⟩

end Wedge.Play

namespace Wedge.Param
variable (w : Param)

theorem zone : w.play.Zone ∧ w.play.b ≤ w.play.cut := by
  have e := w.geometry
  have := w.size
  have := w.hy
  have := w.hx
  have := w.hr
  have l := (w.lower _ _ (w.play.returnSpec w.preconditions.1).1).1
    (w.play.returnSpec w.preconditions.1).2.2.1
  unfold floorO gap at l
  have := Nat.mul_le_mul_right w.H w.hk
  change ((w.c < 3*w.a ∧ 2*(w.c-w.b) < w.a) ∧ 2*w.a < w.b) ∧ w.b ≤ w.play.cut
  omega

end Wedge.Param
