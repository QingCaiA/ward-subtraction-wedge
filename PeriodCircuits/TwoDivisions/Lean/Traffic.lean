import Arithmetic
namespace Wedge

def Run (P : Nat → Prop) (t D N : Nat) := ∀ i, i < N → P (t+i*D)

noncomputable def load (o : Nat → Prop) (D d t N : Nat) :=
  total (fun i => cross o D d (t+i*D)) 0 N

theorem smallBit (P : Prop) : bit P ≤ 1 := by unfold bit;split <;> omega

theorem crossOn {o : Nat → Prop} {e f d t : Nat} (tri : d ≤ e+f)
    (m : Link o d e f t) : cross o (e+f) d t = 1 := by
  unfold cross bit
  rw [ite_eq_left ⟨m.1,by omega,by rw [show t+(e+f)-d=t+(e+f-d) by omega];exact m.2⟩]

theorem loadStep {o : Nat → Prop} {e f d : Nat} (law : MoveLaw o e f d)
    (t N : Nat) : load o (e+f) d (t+d) N ≤ load o (e+f) d t N + 1 := by
  suffices load o (e+f) d (t+d) N + bit (o t) ≤
      load o (e+f) d t N + bit (o (t+N*(e+f))) from by have := smallBit (o (t+N*(e+f)));omega
  induction N with
  | zero => simp [load,total];exact Nat.le_refl 0
  | succ N ih =>
    have k := law.step (t+N*(e+f))
    have u (s : Nat) : load o (e+f) d s (N+1) =
        load o (e+f) d s N + cross o (e+f) d (s+N*(e+f)) := by
      change load o (e+f) d s N + cross o (e+f) d (s+(0+N)*(e+f)) = _
      rw [Nat.zero_add]
    rw [u,u,Nat.succ_mul,← Nat.add_assoc t (N*(e+f)),show t+d+N*(e+f)=t+N*(e+f)+d by omega]
    omega

theorem limitLoad {o : Nat → Prop} {e f d t N : Nat} (law : MoveLaw o e f d)
    (c : Run o t (e+f) (N+1)) (r : Nat) :
    load o (e+f) d (t+r*d) N ≤ r := by
  induction r with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    suffices ∀ k, k ≤ N → load o (e+f) d t k = 0 from Nat.le_of_eq (this N (Nat.le_refl _))
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro l
      have a := law.splitPair _ (c k (by omega))
      have b := c (k+1) (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc] at b
      have z : cross o (e+f) d (t+k*(e+f)) = 0 := by
        unfold cross bit
        rw [ite_eq_right (fun u => a.mp b u.2)]
      have v := ih (by omega)
      change load o (e+f) d t k + cross o (e+f) d (t+(0+k)*(e+f)) = _
      rw [Nat.zero_add,z,v]
  | succ r ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact Nat.le_trans (loadStep law _ _) (by omega)

theorem alignFinite {o : Nat → Prop} {d e f t s N L : Nat} (law : MoveLaw o e f d)
    (tri : d ≤ e+f) (D0 : 0 < e+f) (L0 : 0 < L)
    (run : Run o t (e+f) (N+1)) (links : Run (Link o d e f) s L (2*(e+f)))
    (lo : t+(e+f)*d ≤ s) (hi : s+2*(e+f)*L ≤ t+N*(e+f))
    (eq : t%Nat.gcd (Nat.gcd (e+f) L) d=s%Nat.gcd (Nat.gcd (e+f) L) d) : False := by
  let D := e+f
  let m := Nat.gcd D L
  have lm : m ≤ D := Nat.gcd_le_left _ D0
  obtain ⟨r,i,r0,_,vis⟩ := squareHit D0 eq
  have rd := Nat.mul_le_mul_right d (Nat.le_trans (Nat.le_of_lt r0) lm)
  let a := t+r*d
  have al : a ≤ s := by unfold a D at *;omega
  let b (k : Nat) := s+(i+k*(D/m))*L
  let j (k : Nat) := (b k - a)/D
  have rep (k : Nat) (h : k < m) : a+j k*D=b k := by
    have u : b k % D = a % D := (vis k h).2
    have v : a ≤ b k := Nat.le_trans al (Nat.le_add_right _ _)
    have w := Nat.div_add_mod' (b k) D
    have g := Nat.div_add_mod' a D
    have z : D ∣ b k-a := by
      have y := Nat.dvd_sub (Nat.dvd_mul_left D (b k/D)) (Nat.dvd_mul_left D (a/D))
      rwa [show b k-a=b k/D*D-a/D*D by omega]
    unfold j
    rw [Nat.div_mul_cancel z];omega
  have size (k : Nat) (h : k < m) : j k < N := by
    have h₀ : i+k*(D/m) < 2*D := (vis k h).1
    have bound := Nat.mul_lt_mul_of_pos_right h₀ L0
    have g := rep _ h
    apply Nat.lt_of_not_ge
    intro z
    have v := Nat.mul_le_mul_right D z
    unfold a b D at *
    omega
  have inc (k : Nat) (h : k < m) : j k < j (k+1) := by
    have B : D ≤ D/m*L := by
      have q : m ∣ D := Nat.gcd_dvd_left _ _
      have U := Nat.mul_le_mul_left (D/m) (show m ≤ L from Nat.gcd_le_right _ L0)
      rwa [Nat.div_mul_cancel q] at U
    have incB : b (k+1)=b k+D/m*L := by
      unfold b;rw [Nat.succ_mul,← Nat.add_assoc i,Nat.add_mul,Nat.add_assoc]
    have step : j k*D+D ≤ b (k+1)-a := by have := rep k h;omega
    have lt := (Nat.le_div_iff_mul_le D0).mpr
      (show (j k+1)*D ≤ b (k+1)-a by rw [Nat.succ_mul];exact step)
    exact lt
  have hit (k : Nat) (h : k < m) : 1 ≤ cross o (e+f) d (a+j k*(e+f)) := by
    change 1 ≤ cross o (e+f) d (a+j k*D)
    rw [rep k h,crossOn tri (links _ (vis k h).1)];omega
  have large : m ≤ load o (e+f) d a N := manyHits _ _ _ j inc size hit
  exact Nat.not_le.mpr r0 (Nat.le_trans large (limitLoad law run r))

end Wedge

