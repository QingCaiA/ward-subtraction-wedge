import Classification

namespace Wedge.Play
variable (w : Play)

def Z (n : Int) := w.G n = 0

theorem nonnegZ {n : Int} (z : w.Z n) : 0 ≤ n :=
  w.legal (by unfold Z at z; omega)

theorem zLaw {n : Int} (h : 0 ≤ n) :
    w.Z n ↔ ¬w.Z (n-w.a) ∧ ¬w.Z (n-w.b) ∧ ¬w.Z (n-w.c) := w.lose h

def Rect (t d e f : Int) : Prop :=
  w.Z t ∧ w.Z (t+d+e-f) ∧ w.Z (t+d+f-e) ∧ w.Z (t+2*d)

theorem backRect {t d e f : Int} (pos : 0 < d)
    (le : e ≤ t+d) (lf : f ≤ t+d)
    (recZ : ∀ n : Int, 0 ≤ n → (w.Z n ↔ ¬w.Z (n-d) ∧ ¬w.Z (n-e) ∧ ¬w.Z (n-f)))
    (R : w.Rect t d e f) :
    w.Rect (t-e-f) d e f ∨
    (w.Rect (t+d-e-f) e d f ∧ w.Rect (t+d-e-f) f d e) := by
  obtain ⟨T,U,V,B⟩ := R
  have nt := w.nonnegZ T
  have t₀ := (recZ t nt).mp T
  have b₀ := (recZ _ (w.nonnegZ B)).mp B
  have u₀ := (recZ _ (w.nonnegZ U)).mp U
  have v₀ := (recZ _ (w.nonnegZ V)).mp V
  rw [show t+d+e-f-e=t+d-f by omega] at u₀
  rw [show t+d+f-e-f=t+d-e by omega] at v₀
  have l := recZ (t+d-e) (by omega)
  have r := recZ (t+d-f) (by omega)
  have L := recZ (t+2*d-e) (by omega)
  have M := recZ (t+2*d-f) (by omega)
  rw [show t+d-e-d=t-e by omega] at l
  rw [show t+d-f-d=t-f by omega,show t+d-f-e=t+d-e-f by omega] at r
  rw [show t+2*d-e-d=t+d-e by omega] at L
  rw [show t+2*d-f-d=t+d-f by omega,show t+2*d-f-e=t+2*d-e-f by omega] at M
  by_cases h : w.Z (t+d-e-f)
  · right
    have i := (recZ _ (show 0 ≤ t+2*d-e-f by have := w.nonnegZ h; omega))
    rw [show t+2*d-e-f-d=t+d-e-f by omega] at i
    have E : w.Z (t+2*d-e-e) := by grind only
    have F : w.Z (t+2*d-f-f) := by grind only
    constructor
    · unfold Rect
      rw [show t+d-e-f+e+d-f=t+2*d-f-f by omega,
        show t+d-e-f+e+f-d=t by omega,show t+d-e-f+2*e=t+d+e-f by omega]
      exact ⟨h,F,T,U⟩
    · unfold Rect
      rw [show t+d-e-f+f+d-e=t+2*d-e-e by omega,
        show t+d-e-f+f+e-d=t by omega,show t+d-e-f+2*f=t+d+f-e by omega]
      exact ⟨h,E,T,V⟩
  left
  have E : w.Z (t+d-e-e) := by grind only
  have F : w.Z (t+d-f-f) := by grind only
  have en := w.nonnegZ E
  have fn := w.nonnegZ F
  have e₁ := (recZ _ en).mp E
  have f₁ := (recZ _ fn).mp F
  rw [show t+d-e-e-f=t+d-e-f-e by omega] at e₁
  rw [show t+d-f-f-e=t+d-e-f-f by omega] at f₁
  have g := recZ (t+d-e-f) (by omega)
  rw [show t+d-e-f-d=t-e-f by omega] at g
  have D : w.Z (t-e-f) := by grind only
  have k := (recZ _ (by omega : 0 ≤ t+2*d-e-e))
  have m := (recZ _ (by omega : 0 ≤ t+2*d-f-f))
  rw [show t+2*d-e-e-d=t+d-e-e by omega] at k
  rw [show t+2*d-f-f-d=t+d-f-f by omega] at m
  have I : w.Z (t+2*d-e-f) := by grind only
  unfold Rect
  rw [show t-e-f+d+e-f=t+d-f-f by omega,show t-e-f+d+f-e=t+d-e-e by omega,
    show t-e-f+2*d=t+2*d-e-f by omega]
  exact ⟨D,F,E,I⟩



theorem shortZ {t : Int} (z : w.Z t) (h : t < 2*(w.a : Int)) : t < w.a := by
  have := (w.zLaw (w.nonnegZ z)).mp z
  have := w.hb
  have := w.hc
  by_cases g : t < w.a
  · exact g
  have k := w.zLaw (by omega : 0 ≤ t-w.a)
  have u := w.nonnegZ (n := t-w.a-w.a)
  have v := w.nonnegZ (n := t-w.a-w.b)
  have y := w.nonnegZ (n := t-w.a-w.c)
  grind only

def Narrow := w.c < 3*w.a ∧ 2*(w.c-w.b) < w.a

theorem noRect (size : w.Narrow) (t : Int) :
    ¬ w.Rect t w.a w.b w.c ∧ ¬ w.Rect t w.c w.a w.b := by
  have := w.ha
  have := w.hb
  have := w.hc
  unfold Narrow at size
  suffices ∀ n : Nat, ∀ i : Int, i < n →
      ¬ w.Rect i w.a w.b w.c ∧ ¬ w.Rect i w.c w.a w.b from this (t.toNat+1) t (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    exact ⟨fun r => by have := w.nonnegZ r.1;omega,fun r => by have := w.nonnegZ r.1;omega⟩
  | succ n ih =>
    intro i hi
    constructor
    · intro r
      have h := w.nonnegZ r.1
      have e : w.c ≤ i+w.a := by
        apply Classical.byContradiction
        intro j
        have l := w.shortZ r.1 (by omega)
        have u := w.shortZ r.2.1 (by omega)
        have m := w.shortZ r.2.2.1 (by omega)
        omega
      rcases w.backRect (by omega) (by omega) e (fun _ z => w.zLaw z) r with R|⟨_,R⟩
      · exact (ih _ (by omega : i-w.b-w.c < n)).1 R
      · exact (ih _ (by omega : i+w.a-w.b-w.c < n)).2 R
    · intro r
      have h := w.nonnegZ r.1
      have recC (j : Int) (hj : 0 ≤ j) :
          w.Z j ↔ ¬w.Z (j-w.c) ∧ ¬w.Z (j-w.a) ∧ ¬w.Z (j-w.b) := by
        rw [w.zLaw hj];grind only
      rcases w.backRect (by omega) (by omega) (by omega) recC r with R|⟨R,_⟩
      · exact (ih _ (by omega : i-w.a-w.b < n)).2 R
      · have u := (ih _ (by omega : i+w.c-w.a-w.b < n)).1
        exact u ⟨R.1,R.2.2.1,R.2.1,R.2.2.2⟩

end Wedge.Play
