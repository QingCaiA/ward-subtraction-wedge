import Two

namespace Wedge.Play
variable (w : Play)

def Zone := w.Narrow ∧ 2*w.a < w.b

theorem zEx {i j : Int} (z : w.Z i)
    (eq : i-j = w.a ∨ i-j = w.b ∨ i-j = w.c ∨ j-i = w.a ∨ j-i = w.b ∨ j-i = w.c) :
    ¬w.Z j := by
  intro x
  have e := (w.zLaw (w.nonnegZ z)).mp z
  have f := (w.zLaw (w.nonnegZ x)).mp x
  grind only

theorem zBack {i : Int} (h : 0 ≤ i) (w₀ : ¬w.Z i) :
    w.Z (i-w.a) ∨ w.Z (i-w.b) ∨ w.Z (i-w.c) := by
  rw [w.zLaw h] at w₀;grind only

def Mix (d e : Int) := (d = w.b ∧ e = w.c) ∨ (d = w.c ∧ e = w.b)

theorem options {d e : Int} (o : w.Mix d e) {i : Int} (h : 0 ≤ i) (w₀ : ¬w.Z i) :
    w.Z (i-w.a) ∨ w.Z (i-d) ∨ w.Z (i-e) := by
  have g := w.zBack h w₀
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only

theorem head (s : w.Zone) {d e : Int} (o : w.Mix d e) {t : Int}
    (T : w.Z t) (U : w.Z (t+w.a+d-e)) :
    (t < w.a ∧ t < w.a+d-e) ∨ (w.a:Int)+d ≤ t := by
  have := w.hb
  have := w.hc
  have := w.ha
  have := w.nonnegZ T
  unfold Zone Narrow at s
  by_cases x : t < 2*(w.a:Int)
  · have a := w.shortZ T x
    left
    refine ⟨a,?_⟩
    unfold Mix at o
    by_cases z : t+(w.a:Int)+d-e < 2*w.a
    · have l := w.shortZ U z
      omega
    omega
  right
  by_cases h : (w.a:Int)+d ≤ t
  · exact h
  have e₁ := w.zEx T (j:=t-d) (by unfold Mix at o;omega)
  have e₂ := w.zEx U (j:=t+w.a-e) (by unfold Mix at o;omega)
  have small (i : Int) (lo : 0 ≤ i) (hi : i < w.a) : w.Z i := by
    rw [w.zLaw lo]
    exact ⟨fun z => by have := w.nonnegZ z;omega, fun z => by have := w.nonnegZ z;omega,
      fun z => by have := w.nonnegZ z;omega⟩
  unfold Mix at o
  by_cases g : d ≤ t
  · exact False.elim (e₁ (small _ (by omega) (by omega)))
  by_cases v : e ≤ t
  · exact False.elim ((w.zEx T (j:=t-e) (by omega)) (small _ (by omega) (by omega)))
  exact False.elim (e₂ (small _ (by omega) (by omega)))
theorem noThree (s : w.Zone) {d e : Int} (o : w.Mix d e) (t : Int) :
    w.Z t → w.Z (t+w.a+d-e) → ¬w.Z (t-(w.a+d-e)) := by
  have := w.ha
  have := w.hb
  have := w.hc
  have D : 0 < d ∧ 0 < e ∧ 0 < w.a+d-e := by
    unfold Zone Narrow at s; unfold Mix at o;omega
  suffices ∀ n : Nat, ∀ i : Int, i < n →
      w.Z i → w.Z (i+w.a+d-e) → ¬w.Z (i-(w.a+d-e)) from this (t.toNat+1) t (by omega)
  intro n
  induction n with
  | zero => intro i hi g;have := w.nonnegZ g;omega
  | succ n ih =>
    intro i hi T U V
    have := w.nonnegZ V
    have l := w.head s o T U
    have r := w.options o (i:=i-w.a-d) (by omega) (w.zEx V (by unfold Mix at o;omega))
    have E (x y : Int) (z : w.Z x)
        (h : x-y = w.a ∨ x-y = d ∨ x-y = e ∨ y-x = w.a ∨ y-x = d ∨ y-x = e) :
        ¬w.Z y := w.zEx z (by unfold Mix at o;omega)
    rcases r with r|r|r
    · have g := w.options o (i:=i-w.a) (by omega) (E _ _ T (by omega))
      have k := w.nonnegZ r
      have u : w.Z (i-w.a-e) :=
        g.resolve_left (E _ _ r (by omega)) |>.resolve_left (E _ _ r (by omega))
      have v := w.options o (i:=i+d-e) (by omega) (E _ _ U (by omega))
      have z := (v.resolve_left (E _ _ u (by omega))).resolve_left (E _ _ T (by omega))
      apply ih (i-w.a-e) (by omega) u
      · rwa [show i-w.a-e+w.a+d-e=i+d-e-e by omega]
      · rwa [show i-w.a-e-(w.a+d-e)=i-w.a-d-w.a by omega]
    · have g := w.options o (i:=i-d) (by omega) (E _ _ T (by omega))
      have k := w.nonnegZ r
      have u := (g.resolve_left (E _ _ r (by omega))).resolve_left (E _ _ r (by omega))
      have v := w.options o (i:=i+w.a-e) (by omega) (E _ _ U (by omega))
      have z := (v.resolve_left (E _ _ T (by omega))).resolve_left (E _ _ u (by omega))
      apply ih (i-d-e) (by omega) u
      · rwa [show i-d-e+w.a+d-e=i+w.a-e-e by omega]
      · rwa [show i-d-e-(w.a+d-e)=i-w.a-d-d by omega]
    · have k := w.nonnegZ r
      have g := w.options o (i:=i-e) (by omega) (E _ _ T (by omega))
      have u := (g.resolve_left (E _ _ r (by omega))).resolve_left (E _ _ r (by omega))
      have v := w.options o (i:=i-e-e+w.a+d) (by omega) (E _ _ U (by omega))
      have z := (v.resolve_left (E _ _ u (by omega))).resolve_left (E _ _ u (by omega))
      apply ih (i-e-e) (by omega) u z
      rwa [show i-e-e-(w.a+d-e)=i-w.a-d-e by omega]

theorem backPair (s : w.Zone) {d e : Int} (o : w.Mix d e) {i : Int}
    (l : w.a ≤ i) (T : w.Z i) (U : w.Z (i+w.a+d-e)) :
    w.Z (i-w.a-d) := by
  have := w.ha
  have := w.hb
  have := w.hc
  have D : 0 < d ∧ 0 < e ∧ 0 < w.a+d-e := by
    unfold Zone Narrow at s; unfold Mix at o;omega
  have m := w.head s o T U
  apply Classical.byContradiction
  intro h
  have r := w.options o (i:=i-w.a-d) (by omega) h
  have E (x y : Int) (z : w.Z x)
      (h : x-y = w.a ∨ x-y = d ∨ x-y = e ∨ y-x = w.a ∨ y-x = d ∨ y-x = e) :
      ¬w.Z y := w.zEx z (by unfold Mix at o;omega)
  rcases r with r|r|r
  · have g := w.options o (i:=i-w.a) (by omega) (E _ _ T (by omega))
    have k := w.nonnegZ r
    have u : w.Z (i-w.a-e) :=
      g.resolve_left (E _ _ r (by omega)) |>.resolve_left (E _ _ r (by omega))
    have v := w.options o (i:=i+d-e) (by omega) (E _ _ U (by omega))
    have z := (v.resolve_left (E _ _ u (by omega))).resolve_left (E _ _ T (by omega))
    apply w.noThree s o (i-w.a-e) u
    · rwa [show i-w.a-e+w.a+d-e=i+d-e-e by omega]
    · rwa [show i-w.a-e-(w.a+d-e)=i-w.a-d-w.a by omega]
  · have g := w.options o (i:=i-d) (by omega) (E _ _ T (by omega))
    have k := w.nonnegZ r
    have u := (g.resolve_left (E _ _ r (by omega))).resolve_left (E _ _ r (by omega))
    have v := w.options o (i:=i+w.a-e) (by omega) (E _ _ U (by omega))
    have z := (v.resolve_left (E _ _ T (by omega))).resolve_left (E _ _ u (by omega))
    apply w.noThree s o (i-d-e) u
    · rwa [show i-d-e+w.a+d-e=i+w.a-e-e by omega]
    · rwa [show i-d-e-(w.a+d-e)=i-w.a-d-d by omega]
  · have k := w.nonnegZ r
    have g := w.options o (i:=i-e) (by omega) (E _ _ T (by omega))
    have u := (g.resolve_left (E _ _ r (by omega))).resolve_left (E _ _ r (by omega))
    have v := w.options o (i:=i-e-e+w.a+d) (by omega) (E _ _ U (by omega))
    have z := (v.resolve_left (E _ _ u (by omega))).resolve_left (E _ _ u (by omega))
    apply w.noThree s o (i-e-e) u z
    rwa [show i-e-e-(w.a+d-e)=i-w.a-d-e by omega]

end Wedge.Play
