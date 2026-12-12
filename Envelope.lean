import Data

namespace Wedge.Param
variable (w : Param)

/-- An upper bound with its complete equality condition. -/
def Sharp (lhs rhs : Nat) (condition : Prop) : Prop :=
  lhs ≤ rhs ∧ (lhs = rhs ↔ condition)

private theorem factors :
    6*w.k + w.y + 2*w.r ≤ w.c ∧
    (w.x = 1 → w.y = 2 → 6*w.k + w.y + 2*w.r = w.c) ∧
    2*w.H + (w.y + 2*w.x) = 3*w.c ∧ 2*w.H ≤ w.k*w.H := by
  have hx := w.hx
  have hy := w.hy
  have hs := w.size
  have he := w.eq
  have hl := Nat.mul_le_mul_left w.k (show 3 ≤ w.x+w.y by omega)
  rw [Nat.mul_comm w.k 3] at hl
  unfold c
  refine ⟨by omega, ?_, by omega, Nat.mul_le_mul_right w.H w.hk⟩
  intro h₁ h₂
  rw [h₁,h₂,show 1+2 = 3 by decide,Nat.mul_comm w.k 3] at he
  omega

private theorem productBound (d : Nat) (hd : 6*w.k + d ≤ w.c) :
    12*(w.k*w.H) + 2*(d*w.H) + (w.y+2*w.x)*w.c ≤ 3*(w.c*w.c) ∧
    (6*w.k + d = w.c →
     12*(w.k*w.H) + 2*(d*w.H) + (w.y+2*w.x)*w.c = 3*(w.c*w.c)) := by
  have he := congrArg (· * w.c) w.factors.2.2.1
  change (2*w.H + (w.y+2*w.x))*w.c = (3*w.c)*w.c at he
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm w.H w.c,Nat.mul_assoc 3] at he
  have hm := Nat.mul_le_mul_right w.H hd
  rw [Nat.add_mul,Nat.mul_assoc] at hm
  refine ⟨by omega, ?_⟩
  intro h
  have hm' := congrArg (· * w.H) h
  change (6*w.k+d)*w.H = w.c*w.H at hm'
  rw [Nat.add_mul,Nat.mul_assoc] at hm'
  omega

/-- The onset gap has two branches. -/
theorem onset_gap :
    w.qG = w.qO + (if w.r = 0 then w.a else 3*w.a + w.x) := by
  have hs := w.size
  have hf := w.factors
  have hy := w.hy
  have hx := w.hx
  unfold qG qO a
  rw [Nat.sub_mul,Nat.one_mul]
  split <;> omega

private theorem tilt (n : Nat) (hn : n ≤ w.c) :
    4*w.c + n*(w.y+2*w.x) ≤ (w.y+2*w.x)*w.c + 4*n := by
  have hx := w.hx
  have hy := w.hy
  have h0 := Nat.mul_le_mul_right w.c (show 4 ≤ w.y+2*w.x by omega)
  have h1 := Nat.mul_le_mul_right n (show 4 ≤ w.y+2*w.x by omega)
  have h2 := Nat.mul_le_mul_left (w.y+2*w.x-4) hn
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm _ n] at h2
  rw [Nat.mul_comm _ n] at h1
  omega

private theorem nonzeroOutcome (hr : w.r ≠ 0) :
    Sharp (12*w.qO + 22*w.c) (3*(w.c*w.c)+52)
      (w.x = 1 ∧ w.y = 2 ∧ w.r = 1) := by
  have hx := w.hx
  have hy := w.hy
  have hrx := w.hr
  have hk := w.hk
  have hf := w.factors
  have hs := w.size
  have hc : w.c = 2*w.P + w.y := rfl
  have hp := w.productBound 4 (by omega)
  have ht := w.tilt 16 (by omega)
  have hq : w.qO = w.k*w.H - w.P + w.x + w.r := ite_eq_right hr
  have hq' : w.qO + w.P = w.k*w.H + w.x + w.r := by omega
  clear hq
  refine ⟨by omega, fun h => by omega, ?_⟩
  rintro ⟨h₁,h₂,h₃⟩
  have he := hf.2.1 h₁ h₂
  have hv := hp.2 (by omega)
  rw [h₁,h₂,show 2+2*1 = 4 by decide] at hv
  omega

private theorem zeroOutcome (hr : w.r = 0) :
    Sharp (12*w.qO + 34*w.c) (3*(w.c*w.c)+92)
      (w.x = 1 ∧ w.y = 2) := by
  have hx := w.hx
  have hy := w.hy
  have hk := w.hk
  have hf := w.factors
  have hs := w.size
  have hc : w.c = 2*w.P + w.y := rfl
  have hp := w.productBound w.y (by omega)
  have ht := w.tilt 14 (by omega)
  have hm : 4*w.H + 50*(w.y-2) ≤ 2*(w.y*w.H) := by
    by_cases h : w.y = 2
    · rw [h]
      omega
    have hv := Nat.mul_le_mul_left (w.y-2) (show 25 ≤ w.H by omega)
    rw [Nat.sub_mul _ _ w.H,Nat.mul_comm _ 25] at hv
    omega
  have hm' : 4*w.H + 50*w.y ≤ 2*(w.y*w.H)+100 := by omega
  clear hm
  have hq : w.qO = (w.k-1)*w.H + w.W - w.a := ite_eq_left hr
  rw [Nat.sub_mul,Nat.one_mul] at hq
  unfold a at hq
  have hq' : w.qO + w.P + w.H = w.k*w.H + w.W + w.x := by omega
  clear hq
  refine ⟨by omega, fun h => by omega, ?_⟩
  rintro ⟨h₁,h₂⟩
  have he := hf.2.1 h₁ h₂
  have hv := hp.2 (by omega)
  rw [h₁,h₂,show 2+2*1 = 4 by decide] at hv
  omega

/-- Sharper bounds on the exact-divisibility branch. The last two bounds
measure prefix lengths through the end of the second length-c window. -/
theorem sharp_zero (hr : w.r = 0) :
    Sharp (12*w.qG + 28*w.c) (3*(w.c*w.c)+68) (w.x = 1 ∧ w.y = 2) ∧
    Sharp (12*w.qO + 34*w.c) (3*(w.c*w.c)+92) (w.x = 1 ∧ w.y = 2) ∧
    Sharp (12*(w.qG+w.H+w.c)) (3*(w.c*w.c)+2*w.c+44) (w.x = 1 ∧ w.y = 2) ∧
    Sharp (12*(w.qO+w.H+w.c)+4*w.c) (3*(w.c*w.c)+68) (w.x = 1 ∧ w.y = 2) := by
  have ho := w.zeroOutcome hr
  have hg := w.onset_gap
  rw [ite_eq_left hr] at hg
  have hc : w.c = 2*w.P + w.y := rfl
  have ha : w.a + w.x = w.P := by
    have := w.size
    unfold a
    omega
  have hx := w.hx
  have hy := w.hy
  have hh := w.factors.2.2.1
  by_cases he : w.x = 1 ∧ w.y = 2
  · have h := ho.2.mpr he
    clear ho
    unfold Sharp
    exact ⟨⟨by omega,fun _ => he,fun _ => by omega⟩,⟨by omega,fun _ => he,fun _ => by omega⟩,
      ⟨by omega,fun _ => he,fun _ => by omega⟩,⟨by omega,fun _ => he,fun _ => by omega⟩⟩
  have h := Nat.lt_of_le_of_ne ho.1 (mt ho.2.mp he)
  clear ho
  simp only [Sharp,he,iff_false]
  omega

/-- Exact quadratic envelopes for both preperiods and both window endpoints. -/
theorem sharp_envelope :
    Sharp (12*w.qG + 4*w.c + 8) (3*(w.c*w.c)) (w.x = 1 ∧ w.y = 2 ∧ w.r = 1) ∧
    Sharp (12*w.qO + 22*w.c) (3*(w.c*w.c)+52) (w.x = 1 ∧ w.y = 2 ∧ w.r = 1) ∧
    Sharp (12*(w.qG+w.H+w.c)+32) (3*(w.c*w.c)+26*w.c) (w.x = 1 ∧ w.y = 2 ∧ w.r = 1) ∧
    Sharp (12*(w.qO+w.H+w.c)) (3*(w.c*w.c)+8*w.c+28) (w.x = 1 ∧ w.y = 2 ∧ w.r = 1) := by
  have hx := w.hx
  have hy := w.hy
  have hc : w.c = 2*w.P + w.y := rfl
  have hs := w.size
  by_cases hr : w.r = 0
  · obtain ⟨hg,ho,heg,heo⟩ := w.sharp_zero hr
    have hg' := hg.1
    have ho' := ho.1
    have heg' := heg.1
    have heo' := heo.1
    clear hg ho heg heo
    simp only [Sharp,hr,Nat.zero_ne_one,and_false,iff_false]
    omega
  have ho := w.nonzeroOutcome hr
  have hg := w.onset_gap
  rw [ite_eq_right hr] at hg
  have ha : w.a + w.x = w.P := by unfold a; omega
  by_cases he : w.x = 1 ∧ w.y = 2 ∧ w.r = 1
  · have h := ho.2.mpr he
    clear ho
    unfold Sharp
    exact ⟨⟨by omega,fun _ => he,fun _ => by omega⟩,⟨by omega,fun _ => he,fun _ => by omega⟩,
      ⟨by omega,fun _ => he,fun _ => by omega⟩,⟨by omega,fun _ => he,fun _ => by omega⟩⟩
  have h := Nat.lt_of_le_of_ne ho.1 (mt ho.2.mp he)
  clear ho
  simp only [Sharp,he,iff_false]
  omega

/-- In particular, the proposed product bound also holds for the later onset. -/
theorem bounds : 0 < w.qO ∧ w.qO < w.qG ∧ w.qG < w.b*w.c := by
  have hx := w.hx
  have hy := w.hy
  have hs := w.size
  have hf := w.factors.2.2.2
  have ha : w.a + w.x = w.P := by unfold a; omega
  have h₁ : 0 < w.qO := by
    unfold qO
    rw [Nat.sub_mul,Nat.one_mul]
    split <;> omega
  have h₂ := w.onset_gap
  have h₃ := w.sharp_envelope.1.1
  have h₄ := Nat.mul_le_mul_right w.c (show w.c ≤ 2*w.b by unfold c b; omega)
  rw [Nat.mul_assoc] at h₄
  exact ⟨h₁,by split at h₂ <;> omega,by omega⟩

/-- The extremal families in the two branches are primitive and unbounded. -/
theorem attainment (N r : Nat) (hr : r ≤ 1) :
    ∃ v : Param, N < v.c ∧ Nat.gcd (Nat.gcd v.a v.b) v.c = 1 ∧
      v.x = 1 ∧ v.y = 2 ∧ v.r = r ∧ v.k = N+2 ∧
      v.a = 3*(N+2)+r-1 ∧ v.b = 6*(N+2)+2*r-1 ∧ v.c = 6*(N+2)+2*r+2 := by
  let v : Param := ⟨1,2,N+2,r,(N+2)*3+r,by decide,by decide,by omega,hr,rfl⟩
  have ha : v.a = 3*(N+2)+r-1 := by
    change (N+2)*3+r-1 = _
    omega
  have hb : v.b = 6*(N+2)+2*r-1 := by
    change 2*((N+2)*3+r)-1 = _
    omega
  have hc : v.c = 6*(N+2)+2*r+2 := by
    change 2*((N+2)*3+r)+2 = _
    omega
  have h := Nat.dvd_sub (Nat.gcd_dvd_right v.a v.b)
    (Nat.dvd_add (Nat.gcd_dvd_left v.a v.b) (Nat.gcd_dvd_left v.a v.b))
  rw [show v.b - (v.a + v.a) = 1 by omega] at h
  have h₁ := Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd v.a v.b) v.c) h
  exact ⟨v,by omega,Nat.dvd_one.mp h₁,rfl,rfl,rfl,rfl,ha,hb,hc⟩

/-- Neither branch admits a uniform eventual leading coefficient below 1/4,
even for the earlier outcome onset and even on primitive triples. -/
theorem quadratic_optimal (N n d r : Nat) (h : 4*n < d) (hr : r ≤ 1) :
    ∃ v : Param, N < v.c ∧ Nat.gcd (Nat.gcd v.a v.b) v.c = 1 ∧
      v.x = 1 ∧ v.y = 2 ∧ v.r = r ∧
      n*(v.c*v.c) < d*v.qO ∧ d*v.qO < d*v.qG := by
  obtain ⟨v,hv,hg,hx,hy,hrv,_⟩ := attainment (N+34*d) r hr
  have hq : 3*(v.c*v.c) ≤ 12*v.qO + 34*v.c := by
    by_cases hz : v.r = 0
    · have he := (v.sharp_zero hz).2.1.2.mpr ⟨hx,hy⟩
      omega
    have he := v.sharp_envelope.2.1.2.mpr ⟨hx,hy,by omega⟩
    omega
  have h₁ := Nat.mul_le_mul_left d hq
  rw [Nat.mul_add,← Nat.mul_assoc d 3,Nat.mul_comm d 3,← Nat.mul_assoc d 12,
      Nat.mul_comm d 12,← Nat.mul_assoc d 34,Nat.mul_comm d 34] at h₁
  have h₂ := Nat.mul_le_mul_right (v.c*v.c) (show 12*n + 1 ≤ 3*d by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 12] at h₂
  have h₃ := (Nat.mul_lt_mul_right (show 0 < v.c by omega)).mpr
    (show 34*d < v.c by omega)
  rw [Nat.mul_assoc 3, Nat.mul_assoc 12] at h₁
  rw [Nat.mul_assoc 3] at h₂
  exact ⟨v,by omega,hg,hx,hy,hrv,by omega,
    (Nat.mul_lt_mul_left (show 0 < d by omega)).mpr v.bounds.2.1⟩

end Wedge.Param
