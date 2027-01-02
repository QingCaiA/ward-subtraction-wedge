import Corridor
namespace Wedge

theorem obstruct {o : Nat → Prop} {d e f t s L C : Nat}
    (law : MoveLaw o d e f) (tri : d ≤ e+f) (pd : 0 < d) (pe : 0 < e) (pf : 0 < f)
    (sum : C=d+e+f) (which : L=d+e ∨ L=d+f)
    (run : Run o t (e+f) (20*C+1)) (links : Run (Link o d e f) s L (2*C+1))
    (low : t+2*(C*C) ≤ s) (high : s ≤ t+5*(C*C)) : False := by
  let g := Nat.gcd d (Nat.gcd e f)
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have ge : g ∣ e := Nat.dvd_trans (Nat.gcd_dvd_right d _) (Nat.gcd_dvd_left e f)
  have gf : g ∣ f := Nat.dvd_trans (Nat.gcd_dvd_right d _) (Nat.gcd_dvd_right e f)
  have pos : 0 < g := Nat.pos_of_dvd_of_pos gd pd
  have gc := Nat.le_of_dvd pd gd
  have dz : g ∣ t/g*g := Nat.dvd_mul_left _ _
  have tz := Nat.div_add_mod' t g
  have r := Nat.mod_lt s pos
  have u := Nat.mod_lt t pos
  let y := t/g*g+s%g
  have eq : y%Nat.gcd (Nat.gcd (e+f) L) d=s%Nat.gcd (Nat.gcd (e+f) L) d := by
    rw [residueGcd which]
    change (t/g*g+s%g)%g=s%g
    rw [Nat.mul_add_mod_self_right,Nat.mod_mod]
  have base : Run o y (e+f) (20*C+1) := by
    intro i hi
    have gi : g ∣ t/g*g+i*(e+f) := Nat.dvd_add dz (Nat.dvd_mul_left_of_dvd (Nat.dvd_add ge gf) i)
    have K := blockLaw law pd pe pf gd ge gf _ gi
    rw [show y+i*(e+f)=t/g*g+i*(e+f)+s%g by unfold y;omega,K _ r,← K _ u,
      show t/g*g+i*(e+f)+t%g=t+i*(e+f) by omega]
    exact run _ hi
  have b1 := Nat.mul_le_mul (show e+f ≤ C by omega) (show d ≤ C by omega)
  have b2 := Nat.mul_le_mul (show e+f ≤ C by omega) (show L ≤ C by omega)
  have b3 := Nat.mul_le_mul_left C (show C ≤ 2*(e+f) by omega)
  rw [Nat.mul_left_comm C 2] at b3
  have b4 : C ≤ C*C := by have := Nat.mul_le_mul_left C (show 1 ≤ C by omega);omega
  apply alignFinite law.rot tri (by omega) (by omega) base (fun i l => links i (by omega)) _ _ eq
  · unfold y;omega
  · rw [Nat.mul_assoc 2,Nat.mul_assoc 20]
    unfold y;omega

def Dense (o : Nat → Prop) (d e f u V C : Nat) :=
  ∀ s, u ≤ s → s ≤ V → ∃ i, s ≤ i ∧ i < s+C ∧ Link o d e f i

namespace Corridor
variable {o : Nat → Prop} {d e f u U C : Nat} (h : Corridor o u U d e f)
include h

theorem clash {t : Nat} (pd : 0 < d) (pe : 0 < e) (pf : 0 < f)
    (sum : C=d+e+f) (cap : u+50*(C*C) ≤ U) (lo : u ≤ t) (hi : t ≤ u+21*(C*C))
    (run : Run o t (e+f) (20*C+1)) (many : Dense o d e f u (u+25*(C*C)) C) : False := by
  have cc : C ≤ C*C := by have := Nat.mul_le_mul_left C (show 1 ≤ C by omega);omega
  obtain ⟨i,l,r,x⟩ := many (t+2*(C*C)) (by omega) (by omega)
  have k : i+2*C*C+2*C*C+C < U := by rw [Nat.mul_assoc];omega
  obtain ⟨s,L,g,v,w,z⟩ := h.finiteLines (by omega) k sum x
  rw [Nat.mul_assoc] at v
  exact obstruct h.law h.td pd pe pf sum w run z (by omega) (by omega)

theorem notDense (pd : 0 < d) (pe : 0 < e) (pf : 0 < f)
    (sum : C=d+e+f) (cap : u+50*(C*C) ≤ U)
    (a : Dense o d e f u (u+25*(C*C)) C)
    (b : Dense o e d f u (u+25*(C*C)) C)
    (c : Dense o f d e u (u+25*(C*C)) C) : False := by
  have cc : C ≤ C*C := by have := Nat.mul_le_mul_left C (show 1 ≤ C by omega);omega
  obtain ⟨i,l,r,x⟩ := a _ (Nat.le_refl _) (by omega)
  have k : i+20*C*C+20*C*C+C < U := by rw [Nat.mul_assoc];omega
  obtain ⟨t,L,g,v,w,z⟩ := h.finiteLines l k sum x
  rw [Nat.mul_assoc] at v
  rcases w with rfl|rfl
  · exact h.rot.rot.clash pf pd pe (by omega) cap (t:=t) (by omega) (by omega)
      (fun i hi => (z i hi).1) c
  · exact h.swap.clash pe pd pf (by omega) cap (t:=t) (by omega) (by omega)
      (fun i hi => (z i hi).1) b

end Corridor

namespace Play
variable (w : Play)

def span := w.a+w.b+w.c
def corridorSize := 50*(w.span*w.span)

theorem noHolesBound {p q Q u : Nat} (z : w.Zone) (ex : Exact w.a w.b w.c p q Q)
    (k : ∀ t, u ≤ t → t < u+w.corridorSize → ¬w.J t) : q ≤ u+25*(w.span*w.span)+w.c := by
  have := w.ha
  have := w.hb
  have := w.hc
  have s := z
  unfold Zone Narrow at s
  let C := w.span
  have e : C=w.a+w.b+w.c := rfl
  apply Classical.byContradiction
  intro x
  have many {d e f L : Nat} (v : w.Criterion p q (e+f) d L) (l : L ≤ C) (a : d ≤ e+f) :
      Dense w.O d e f u (u+25*(C*C)) C := by
    intro n _ j
    apply Classical.byContradiction
    intro bad
    have y : w.clear (e+f) d n L := by
      intro i i₀ i₁ m
      rw [show i+(e+f)-d=i+(e+f-d) by omega] at m
      exact bad ⟨i,i₀,by omega,m⟩
    have b := (v.2.1 n y).2.2
    change ¬q ≤ u+25*(C*C)+w.c at x
    omega
  obtain ⟨A,H,B⟩ := w.threeWindows z ex
  exact (w.corridor z k).notDense w.ha (by omega) (by omega) e (Nat.le_refl _)
    (many B (by omega) (by omega)) (many H (by omega) (by omega)) (many A (by omega) (by omega))

end Play
end Wedge

