import Slices
namespace Wedge

namespace Triangle
variable {o : Nat → Prop} {q d e f p : Nat} (h : Triangle o q d e f)
include h

theorem reaches (p0 : 0 < p) (per : Period o q p) (pd : 0 < d) (pe : 0 < e) (pf : 0 < f)
    {t L : Nat} (lt : q ≤ t) (c : Column o t (e+f)) (eq : L=d+e ∨ L=d+f) :
    ∀ n, q ≤ n → ReachQuiet o d e f L n := by
  let g := Nat.gcd d (Nat.gcd e f)
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have ge : g ∣ e := Nat.dvd_trans (Nat.gcd_dvd_right d _) (Nat.gcd_dvd_left e f)
  have gf : g ∣ f := Nat.dvd_trans (Nat.gcd_dvd_right d _) (Nat.gcd_dvd_right e f)
  have pos : 0 < g := Nat.pos_of_dvd_of_pos gd pd
  have perG : Period (ReachQuiet o d e f L) q g := h.quietGcd p0 per eq
  intro n l
  let T := t+q*(e+f)
  have cT : Column o T (e+f) := by
    intro i
    rw [show T+i*(e+f)=t+(q+i)*(e+f) by unfold T;rw [Nat.add_mul,Nat.add_assoc]]
    exact c _
  have sz : q ≤ T/g*g := by
    have v := Nat.le_of_dvd pe ge
    have u := Nat.mod_lt T pos
    have e' := Nat.div_add_mod' T g
    have i := Nat.mul_le_mul_left q (show 2 ≤ e+f by omega)
    by_cases k : q=0
    · omega
    have j := Nat.le_mul_of_pos_left (e+f) (show 0 < q by omega)
    unfold T at *
    omega
  let z := T/g*g
  have gz : g ∣ z := by unfold z; rw [Nat.mul_comm];exact Nat.dvd_mul_right _ _
  have r := Nat.mod_lt n pos
  have u := Nat.mod_lt T pos
  have tz : z+T%g=T := Nat.div_add_mod' T g
  let y := z+n%g
  have yq : q ≤ y := Nat.le_trans sz (Nat.le_add_right _ _)
  have base : Column o y (e+f) := by
    intro i
    have gi : g ∣ z+i*(e+f) := Nat.dvd_add gz (Nat.dvd_mul_left_of_dvd (Nat.dvd_add ge gf) i)
    have K := blockLaw h.law pd pe pf gd ge gf _ gi
    rw [show y+i*(e+f)=z+i*(e+f)+n%g by unfold y;omega,K _ r,← K _ u,
      show z+i*(e+f)+T%g=T+i*(e+f) by omega]
    exact cT _
  have ok : ReachQuiet o d e f L y := by
    refine ⟨0,?_⟩
    rw [Nat.zero_mul,Nat.add_zero]
    intro i m
    exact (h.along m.1).mp (by
      rw [show y+i*(e+f)+(e+f)=y+(i+1)*(e+f) by rw [Nat.succ_mul];omega]
      exact base _) m.2
  have v := perG.mul (n/g) y yq
  have z' := Nat.div_add_mod' n g
  have U : y+n/g*g=n+T/g*g := by unfold y z;omega
  rw [← v,U,perG.mul _ n l] at ok
  exact ok

theorem columnClear (p0 : 0 < p) (per : Period o q p) (pd : 0 < d) (pe : 0 < e) (pf : 0 < f)
    {t : Nat} (lt : q ≤ t) (c : Column o t (e+f)) :
    ∀ n, q ≤ n → ¬Link o d e f n := by
  have z (L s : Nat) (eq : L=d+e ∨ L=d+f) (lo : q ≤ s)
      (x : Column (Link o d e f) s L) : False := by
    obtain ⟨i,r⟩ := h.reaches p0 per pd pe pf lt c eq s lo
    have v := r 0
    rw [Nat.zero_mul,Nat.add_zero] at v
    exact v (x i)
  intro n l m
  rcases h.lines l m with a|⟨j,b⟩
  · exact z _ n (.inr rfl) l a
  · exact z _ _ (.inl rfl) (by omega) b

theorem clearOne (p0 : 0 < p) (per : Period o q p) (pd : 0 < d) (pe : 0 < e) (pf : 0 < f) :
    (∀ n, q ≤ n → ¬Link o d e f n) ∨ (∀ n, q ≤ n → ¬Link o e d f n) ∨
    (∀ n, q ≤ n → ¬Link o f d e n) := by
  by_cases v : ∃ n, q ≤ n ∧ Link o d e f n
  · obtain ⟨n,l,m⟩ := v
    right
    rcases h.lines l m with a|⟨j,b⟩
    · exact .inl (h.swap.columnClear p0 per pe pd pf l (fun i => (a i).1))
    · exact .inr (h.rot.rot.columnClear p0 per pf pd pe (t:=n+j*(d+f))
        (by omega) (fun i => (b i).1))
  · exact .inl (fun i l x => v ⟨i,l,x⟩)

end Triangle

namespace Play
variable (w : Play)

theorem cover {p q Q : Nat} (s : w.Zone) (ex : Exact w.a w.b w.c p q Q) :
    p ∣ w.a+w.b ∨ p ∣ w.a+w.c ∨ p ∣ w.b+w.c := by
  have := w.ha
  have := w.hb
  have := w.hc
  have g := s
  unfold Zone Narrow at g
  have per : Period w.O q p := ((ex.2 q _ ex.1).1).mpr ⟨Nat.dvd_refl _,Nat.le_refl _⟩
  have get {d e f L : Nat} (tri : d ≤ e+f) (k : w.Criterion p q (e+f) d L)
      (v : ∀ n, q ≤ n → ¬Link w.O d e f n) : p ∣ e+f := by
    apply k.1.mpr
    refine ⟨q,fun i l _ => ?_⟩
    rw [show i+(e+f)-d=i+(e+f-d) by omega]
    exact v i l
  obtain ⟨A,H,B⟩ := w.threeWindows s ex
  rcases (w.triangle s ex.1 per).clearOne ex.1 per w.ha (by omega) (by omega) with b|h|a
  · exact .inr (.inr (get (by omega) B b))
  · exact .inr (.inl (get (by omega) H h))
  · exact .inl (get (by omega) A a)

end Play

theorem branchCoverage (a b c p q Q : Nat) (h : region a b c)
    (ex : Exact a b c p q Q) : p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c := by
  let w := (encode a b c h).play
  have r : w.a=a ∧ w.b=b ∧ w.c=c := recovered a b c h
  have e : Exact w.a w.b w.c p q Q := by rwa [r.1,r.2.1,r.2.2]
  have t := w.cover (encode a b c h).zone.1 e
  rwa [r.1,r.2.1,r.2.2] at t

end Wedge

