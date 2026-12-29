import FanEdge

namespace Wedge.Fan
open Lift
variable {f : Fan} {p q Q : Nat}

theorem axisExact (u : ¬f.interior) (e : Exact f.a f.b f.c p q Q) (s : f.s=0) :
    p=2*f.x ∧ p ∣ f.b+f.c := by
  have := f.geo
  have r := axisR u e s
  have w := (edgePeriod u e).2
  have t : p ∣ f.b+f.c := by
    rw [show f.b+f.c=f.H+(f.k*f.W+f.r) by omega]
    exact Nat.dvd_add (f.commonStart e).1 (Nat.dvd_add (Nat.dvd_mul_left_of_dvd w f.k) r)
  refine ⟨?_,t⟩
  have h : f.r=2*f.x := by unfold interior at u;omega
  have y := Nat.le_of_dvd (by omega : 0<f.r) r
  have lt : f.x<p := by
    apply Nat.lt_of_not_ge
    intro y1
    have a := alongRow e (f.x-1) p (Nat.dvd_refl _)
    rw [Nat.add_assoc,propext (flatWord s (Nat.le_refl _) (by omega : f.x-1+p<f.W)),
      propext (flatWord s (Nat.le_refl _) (by omega : f.x-1<f.W)),
      Nat.mod_eq_of_lt (by omega : f.x-1+p<f.r), Nat.mod_eq_of_lt (by omega : f.x-1<f.r)] at a
    have := e.1
    have v := Iff.of_eq a
    omega
  have g := (Stretch.underTwo (by omega : 0<f.r) (by omega : f.r<2*p)).mp r
  omega

theorem pairExact (u : ¬f.interior) (e : Exact f.a f.b f.c p q Q) (s : 0<f.s) :
    p=f.W ∧ ¬p ∣ f.b+f.c := by
  have g := f.geo
  have d := otherEdge u e s
  obtain ⟨a,w⟩ := edgePeriod u e
  have y := (branches f.domain.1 e).1 a (f.commonStart e).1 d
  have z : 3*f.z+f.x=f.W := by
    unfold interior at u
    rw [show f.h=2 by omega] at g
    omega
  have few : f.W ∣ f.a+f.b := by
    rw [show f.a+f.b=3*(f.k*f.W)+f.W by omega]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _) (Nat.dvd_refl _)
  have high : f.W ∣ f.a+f.c := by
    rw [show f.a+f.c=f.a+f.b+f.W by omega]
    exact Nat.dvd_add few (Nat.dvd_refl _)
  exact ⟨Nat.dvd_antisymm w (by rw [y];exact Nat.dvd_gcd few high),d⟩

def answerP (f : Fan) :=
  if f.r=2*f.x then 2*f.x else if f.h=2 ∧ f.r=2*f.x+f.s then f.W else f.H

theorem complete (f : Fan) (e : Exact f.a f.b f.c p q Q) :
    p=f.answerP ∧ q=f.start ∧ p=hitGcd f.a f.b f.c p ∧
    (f.interior → Road.Once f.a f.b f.c p f.H) ∧
    (¬f.interior → p ∣ f.a+f.b ∧ p ∣ f.a+f.c ∧ (p ∣ f.b+f.c ↔ f.s=0) ∧ Q=q+f.a) := by
  have := f.geo
  have common := f.commonStart e
  by_cases u : f.interior
  · have h := (f.identify u e).1
    have y := Stretch.named f.domain.1 e (.inr (.inl h))
    unfold answerP
    have x : f.r≠2*f.x := by unfold interior at u;omega
    have s : ¬(f.h=2 ∧ f.r=2*f.x+f.s) := by unfold interior at u;omega
    rw [ite_eq_right x,ite_eq_right s]
    refine ⟨h,common.2,y.2.2.2.1,fun _ => ?_,fun b => False.elim (b u)⟩
    obtain ⟨a,_,b⟩ := y.2.2.2.2
    exact .inr (.inl ⟨rfl,common.1,mt a.mp (by omega),mt b.mp (by omega)⟩)
  have d := (edgePeriod u e).1
  have w := multipleGcd f.domain.1 e (.inl ⟨d,common.1⟩)
  have g := (dividesAB _ _ _ _ _ _ f.domain.1 e d).1
  unfold answerP
  by_cases s : f.s=0
  · obtain ⟨a,b⟩ := axisExact u e s
    rw [ite_eq_left (show f.r=2*f.x by unfold interior at u;omega)]
    exact ⟨a,common.2,w,fun v => False.elim (u v),fun _ =>
      ⟨d,common.1,iff_of_true b s,g⟩⟩
  obtain ⟨a,b⟩ := pairExact u e (by omega)
  rw [ite_eq_right (show f.r≠2*f.x by omega),
    ite_eq_left (show f.h=2 ∧ f.r=2*f.x+f.s by unfold interior at u;omega)]
  exact ⟨a,common.2,w,fun v => False.elim (u v),fun _ =>
    ⟨d,common.1,iff_of_false b s,g⟩⟩

theorem result (f : Fan) :
    region f.a f.b f.c ∧ ∃ Q, Exact f.a f.b f.c f.answerP f.start Q ∧
    f.answerP=hitGcd f.a f.b f.c f.answerP ∧
    (f.interior → Road.Once f.a f.b f.c f.answerP f.H) ∧
    (¬f.interior → f.answerP ∣ f.a+f.b ∧ f.answerP ∣ f.a+f.c ∧
      (f.answerP ∣ f.b+f.c ↔ f.s=0) ∧ Q=f.start+f.a) := by
  have z := (finiteClassification f.a f.b f.c f.domain.1).1
  obtain ⟨a,b,d,h⟩ := f.complete z
  rw [a,b] at h z
  rw [a] at d
  exact ⟨f.domain.1,_,z,d,h⟩

end Wedge.Fan

