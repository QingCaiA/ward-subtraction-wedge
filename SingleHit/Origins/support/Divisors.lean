import Polynomial

namespace Wedge
def scale (a b c : Nat) := Nat.gcd a (Nat.gcd b c)
def hitGcd (a b c p : Nat) :=
  Nat.gcd (selected p (a+b)) (Nat.gcd (selected p (a+c)) (selected p (b+c)))

def possible (a b c p d : Nat) : Prop :=
  scale a b c ∣ d ∧ d ∣ hitGcd a b c p ∧ ¬d ∣ a ∧ ¬d ∣ b ∧ ¬d ∣ c ∧
  ¬d ∣ a+b+c ∧ (d ∣ a+b → p ∣ a+b) ∧ (d ∣ a+c → p ∣ a+c) ∧ (d ∣ b+c → p ∣ b+c)

theorem adjacent {o : Nat → Prop} {n k : Nat} (x : o n) (y : ¬o (n+k)) :
    ∃ t, n ≤ t ∧ o t ∧ ¬o (t+1) := by
  induction k with
  | zero => exact False.elim (y x)
  | succ k ih =>
    by_cases u : o (n+k)
    · exact ⟨n+k,by omega,u,y⟩
    exact ih u

theorem changeBlock {o : Nat → Prop} {d e f t : Nat} (law : MoveLaw o d e f)
    (pd : 0 < d) (pe : 0 < e) (pf : 0 < f) (x : o t) (y : ¬o (t+1)) :
    scale d e f ∣ t+1 := by
  let g := scale d e f
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have ge : g ∣ e := Nat.dvd_trans (Nat.gcd_dvd_right d _) (Nat.gcd_dvd_left e f)
  have gf : g ∣ f := Nat.dvd_trans (Nat.gcd_dvd_right d _) (Nat.gcd_dvd_right e f)
  have pos : 0 < g := Nat.pos_of_dvd_of_pos gd pd
  have b := Nat.mod_lt t pos
  have r := Nat.div_add_mod' t g
  by_cases l : t%g+1 < g
  · have K := blockLaw law pd pe pf gd ge gf _ (Nat.dvd_mul_left g (t/g))
    apply False.elim
    apply y
    rwa [show t+1=t/g*g+(t%g+1) by omega,K _ l,← K _ b,r]
  change g ∣ t+1
  rw [show t+1=(t/g+1)*g by rw [Nat.succ_mul];omega]
  exact Nat.dvd_mul_left _ _

theorem selectedDiv (p u : Nat) : p ∣ selected p u := by
  unfold selected
  split
  · assumption
  · exact Nat.dvd_zero _

namespace Play
variable (w : Play)

theorem existsLoss (q : Nat) : ∃ t, q ≤ t ∧ w.O t := by
  by_cases h : w.O (q+w.c)
  · exact ⟨_,by omega,h⟩
  have := w.hb
  have := w.hc
  rcases (w.lawO _).mp h with a|b|c
  · exact ⟨q+w.c-w.a,by omega,a.2⟩
  · exact ⟨q+w.c-w.b,by omega,b.2⟩
  · exact ⟨q+w.c-w.c,by omega,c.2⟩

theorem necessary {p q Q : Nat} (z : w.Zone) (ex : Exact w.a w.b w.c p q Q) :
    possible w.a w.b w.c p p := by
  have := w.ha
  have := w.hb
  have := w.hc
  have per : Period w.O q p := ((ex.2 q _ ex.1).1).mpr ⟨Nat.dvd_refl _,Nat.le_refl _⟩
  obtain ⟨n,l,x⟩ := w.existsLoss q
  have ban (d : Nat) (y : ¬w.O (n+d)) : ¬p ∣ d := by
    rintro ⟨m,rfl⟩
    apply y
    rwa [Nat.mul_comm,per.mul m _ l]
  have a := w.lawO.push _ x
  refine ⟨?_,Nat.dvd_gcd (selectedDiv _ _) (Nat.dvd_gcd (selectedDiv _ _) (selectedDiv _ _)),
    ban _ a,ban _ (w.lawO.rot.push _ x),ban _ (w.lawO.rot.rot.push _ x),
    ban _ ((w.triangle z ex.1 per).apart _ l x),id,id,id⟩
  obtain ⟨t,lo,u,v⟩ := adjacent x a
  have b := changeBlock w.lawO w.ha (by omega) (by omega) u v
  have u' : w.O (t+p) := by rwa [per _ (by omega)]
  have v' : ¬w.O (t+p+1) := by rwa [show t+p+1=t+1+p by omega,per _ (by omega)]
  have c := changeBlock w.lawO w.ha (by omega) (by omega) u' v'
  have h := Nat.dvd_sub c b
  rwa [show t+p+1-(t+1)=p by omega] at h

end Play

theorem twiceScale {a b c p : Nat} (v : p ∣ a+b) (u : p ∣ a+c) (t : p ∣ b+c) :
    p ∣ 2*scale a b c := by
  have k (i j s : Nat) (h : p ∣ i+j) (g : p ∣ i+s) (y : p ∣ j+s) : p ∣ 2*i := by
    have := Nat.dvd_sub (Nat.dvd_add h g) y
    rwa [show i+j+(i+s)-(j+s)=2*i by omega] at this
  unfold scale
  rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (k _ _ _ v u t) (Nat.dvd_gcd
    (k _ _ _ (by rwa [Nat.add_comm b a] : p ∣ b+a) t u)
    (k c a b (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) v))

theorem tripleExact {a b c p : Nat} (ha : 0 < a) (hp : 0 < p) (k : possible a b c p p)
    (v : p ∣ a+b) (u : p ∣ a+c) (t : p ∣ b+c) :
    p=2*scale a b c ∧ hitGcd a b c p=p := by
  have gd : scale a b c ∣ a := Nat.gcd_dvd_left _ _
  have l := Nat.pos_of_dvd_of_pos gd ha
  have s : p ≤ 2*scale a b c := Nat.le_of_dvd (by omega) (twiceScale v u t)
  have h : p ≠ scale a b c := fun g => k.2.2.1 (by rwa [g])
  have ge : 2*scale a b c ≤ p := by
    obtain ⟨m,e⟩ := k.1
    have m2 : 2 ≤ m := by
      by_cases a0 : m=0
      · rw [a0,Nat.mul_zero] at e;omega
      by_cases a1 : m=1
      · rw [a1,Nat.mul_one] at e;omega
      omega
    rw [e,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ m2
  have y : p=2*scale a b c := by omega
  refine ⟨y,Nat.dvd_antisymm ?_ k.2.1⟩
  let G := hitGcd a b c p
  have E : G=Nat.gcd (a+b) (Nat.gcd (a+c) (b+c)) := by
    unfold G hitGcd selected
    rw [ite_eq_left v,ite_eq_left u,ite_eq_left t]
  have d := twiceScale (p:=G) (a:=a) (b:=b) (c:=c)
    (by rw [E];exact Nat.gcd_dvd_left _ _)
    (by rw [E];exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    (by rw [E];exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  rw [← y] at d
  exact d

end Wedge

