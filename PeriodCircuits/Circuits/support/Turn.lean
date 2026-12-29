import Necklace
namespace Wedge.Necklace
open Ledger

def read (o : Nat → Prop) (t u i : Nat) := o (t+i*u)
def D (u v w : Nat) := Nat.gcd (u+v) (u+w)

variable {o : Nat → Prop} {p q u v w : Nat}

theorem common (u v w : Nat) : Nat.gcd (D u v w) u=scale u v w := by
  let d := Nat.gcd (D u v w) u
  have a : d ∣ u := Nat.gcd_dvd_right _ _
  have b : d ∣ u+v := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have c : d ∣ u+w := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have x := Nat.dvd_sub b a
  have y := Nat.dvd_sub c a
  rw [Nat.add_sub_cancel_left] at x y
  have m : scale u v w ∣ u := Nat.gcd_dvd_left _ _
  have n : scale u v w ∣ v := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have r : scale u v w ∣ w := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  exact Nat.dvd_antisymm (Nat.dvd_gcd a (Nat.dvd_gcd x y))
    (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_add m n) (Nat.dvd_add m r)) m)

theorem blockPeriod (h : Stage o p q) (a : Triangle o q u v w)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w) : scale u v w ∣ p := by
  have z : ∃ i, q ≤ i ∧ o i := by
    by_cases j : o (q+u+v+w)
    · exact ⟨_,by omega,j⟩
    rcases (a.law _).mp j with x|x|x
    · exact ⟨_,by omega,x.2⟩
    · exact ⟨_,by omega,x.2⟩
    · exact ⟨_,by omega,x.2⟩
  obtain ⟨i,l,m⟩ := z
  obtain ⟨t,k,x,y⟩ := adjacent m (a.law.push _ m)
  have b := changeBlock a.law pu pv pw x y
  have c := changeBlock a.law pu pv pw (t:=t+p) (by rwa [h.per _ (by omega)])
    (by rw [show t+p+1=t+1+p by omega,h.per _ (by omega)];exact y)
  have d := Nat.dvd_sub c b
  rwa [show t+p+1-(t+1)=p by omega] at d

theorem walkPeriod {t g : Nat} (l : q ≤ t) (per : Period o q p) (u₁ : g ∣ u) (p₁ : g ∣ p) :
    Period (read o t u) 0 (p/g) := by
  intro i _
  have e : p/g*u=u/g*p := by
    calc
      _ = p/g*(g*(u/g)) := congrArg (p/g * ·) (Nat.mul_div_cancel' u₁).symm
      _ = _ := by rw [← Nat.mul_assoc,Nat.div_mul_cancel p₁,Nat.mul_comm]
  unfold read
  rw [Nat.add_mul,e,← Nat.add_assoc,per.mul _ _ (by omega)]

theorem spacing (h : Stage o p q) (a : Triangle o q u v w) (pu : 0 < u)
    (A : p ∣ u+v) (B : p ∣ u+w) {t : Nat} (l : q ≤ t) : Gaps (read o t u) := by
  have ab := (h.2 q _ (by omega : 0<u+v)).mpr ⟨A,Nat.le_refl _⟩
  have ac := (h.2 q _ (by omega : 0<u+w)).mpr ⟨B,Nat.le_refl _⟩
  intro i
  have X := doubleLocal a ab ac (n:=t+i*u+u) (by omega)
  rw [Nat.add_assoc (t+i*u) u v,ab _ (by omega)] at X
  have Y := a.law.push (t+i*u)
  unfold read
  rw [Nat.succ_mul,← Nat.add_assoc,show (i+2)*u=i*u+u+u by rw [Nat.add_mul,Nat.two_mul,Nat.add_assoc]]
  grind -ring only

theorem blockOrbit (a : Triangle o q u v w) (pu : 0 < u) (pv : 0 < v) (pw : 0 < w)
    (per : Period o q (D u v w)) {t : Nat} (l : q ≤ t) (g : scale u v w ∣ t)
    (n : Nat) (lo : t ≤ n) :
    ∃ i, i < D u v w ∧ ∀ j, o (n+j*u)=read o t u (i+j) := by
  let d := scale u v w
  let m := D u v w
  have du : d ∣ u := Nat.gcd_dvd_left _ _
  have dv : d ∣ v := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have dw : d ∣ w := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have pd := Nat.pos_of_dvd_of_pos du pu
  have pm : 0<m := Nat.gcd_pos_of_pos_left _ (by omega)
  let k := (n-t)/d*d
  have dk : d ∣ k := Nat.dvd_mul_left _ _
  have eq : n=t+k+(n-t)%d := by have := Nat.div_add_mod' (n-t) d;unfold k;omega
  obtain ⟨i,b,r⟩ := modOrbit (d:=u) (a:=0) (b:=k) pm
    (by unfold m;rw [common,Nat.zero_mod,Nat.mod_eq_zero_of_dvd dk])
  rw [Nat.zero_add] at r
  refine ⟨i,b,?_⟩
  intro j
  have R (x : Nat) : o (t+x+j*u)=o (t+x%m+j*u) := by
    have E := per.mul (x/m) (t+x%m+j*u) (by omega)
    change o (t+x%m+j*u+x/m*m)=_ at E
    rwa [show t+x%m+j*u+x/m*m=t+x+j*u by have := Nat.div_add_mod' x m;omega] at E
  have e := blockLaw a.law pu pv pw du dv dw (t+k+j*u)
    (Nat.dvd_add (Nat.dvd_add g dk) (Nat.dvd_trans du (Nat.dvd_mul_left _ _))) _ (Nat.mod_lt (n-t) pd)
  unfold read
  rw [show n+j*u=t+k+j*u+(n-t)%d by omega,e,Nat.add_mul,← Nat.add_assoc,R k,R (i*u),r]

end Wedge.Necklace
