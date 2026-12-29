import MiddleCut

namespace Wedge.Road
open Single Lift.Merge

variable {o : Nat → Prop} {K N P Q d e f q p m i j t S : Nat}

theorem cancelPhase {t i j S : Nat} (l : i<S) (h : j<S)
    (k : (t+i)%S=(t+j)%S) : i=j := by
  have E := plusMod (S-t%S) k
  have L (d : Nat) (a : d<S) : (t+d+(S-t%S))%S=d := by
    have := Nat.mod_lt t (show 0<S by omega)
    have x : (t+(S-t%S))%S=0 := by
      rw [← Nat.mod_add_mod,show t%S+(S-t%S)=S by omega,Nat.mod_self]
    rw [Nat.add_right_comm,← Nat.mod_add_mod,x,Nat.zero_add,Nat.mod_eq_of_lt a]
  rwa [L _ l,L _ h] at E

theorem pack (a : MoveLaw o d e f) (per : Period o q (d+e))
    (kd : K ∣ d) (ke : K ∣ e) (kf : K ∣ f) (k0 : 0<K) (ks : K ∣ S)
    (L : Nat) (g : Nat → Nat)
    (allT : ∀ i, Tip o d e f q (g i) ∧ (g i)%K=t%K ∧
      ∃ x, x<S ∧ Route o d e f (L+x) (g i))
    (inj : ∀ i j, i<m → j<m → (g i)%(d+e)=(g j)%(d+e) → i=j) : m*K≤S := by
  let z (i : Nat) := Classical.choose (allT i).2.2
  have ok (i : Nat) : z i<S ∧ Route o d e f (L+z i) (g i) :=
    Classical.choose_spec (allT i).2.2
  have slim : m≤S/K := by
    apply cap m _ (fun i => z i/K)
    · intro i _
      apply (Nat.div_lt_iff_lt_mul k0).mpr
      rw [Nat.div_mul_cancel ks]
      exact (ok i).1
    intro i j l h eq
    have u : (L+z i)%K=(L+z j)%K := by
      rw [← (ok i).2.residue kd ke kf,← (ok j).2.residue kd ke kf,(allT i).2.1,(allT j).2.1]
    have b : z i=z j := by
      rw [← Nat.add_mod_mod,← Nat.add_mod_mod L (z j)] at u
      have t := cancelPhase (Nat.mod_lt (z i) k0) (Nat.mod_lt (z j) k0) u
      change z i/K=z j/K at eq
      have y := Nat.div_add_mod' (z i) K
      rw [t,eq,Nat.div_add_mod'] at y
      exact y.symm
    have r := (ok i).2
    rw [b] at r
    exact inj _ _ l h (sameTip a per (allT i).1 (allT j).1 r (ok j).2)
  exact (Nat.le_div_iff_mul_le k0).mp slim

theorem tipBound (s : Only o p q e d f) (fact : d+e=m*p)
    (kd : K ∣ d) (ke : K ∣ e) (kf : K ∣ f) (kp : K ∣ p) (ks : K ∣ S)
    (L : Nat) (source : ∀ t, N≤t → Link o d e f t → ∃ x, x<S ∧ Route o d e f (L+x) t) :
    m*K≤S := by
  obtain ⟨t,b,y⟩ := hasTip s N
  have g (i : Nat) : Tip o d e f q (t+i*p) := tipShift (s.stage.per.mul i) y
  apply pack s.swap.tri.law s.swap.per kd ke kf (Nat.pos_of_dvd_of_pos kp s.stage.1)
    ks (t:=t) L (fun i => t+i*p)
  · intro i
    refine ⟨g i,?_,source _ (by omega) (g i).2.1⟩
    obtain ⟨j,k⟩ := Nat.dvd_mul_left_of_dvd kp i
    rw [k,Nat.add_mul_mod_self_left]
  intro i j l h eq
  have u : i*p<d+e := by rw [fact];exact Nat.mul_lt_mul_of_pos_right l s.stage.1
  have v : j*p<d+e := by rw [fact];exact Nat.mul_lt_mul_of_pos_right h s.stage.1
  exact Nat.eq_of_mul_eq_mul_right s.stage.1 (cancelPhase u v eq)

end Wedge.Road

namespace Wedge.Param
open Road Single

variable (w : Param)

theorem gateDiv : w.unitG ∣ w.gateSize := by
  have a : w.unitG ∣ w.a := Nat.gcd_dvd_left _ _
  have b : w.unitG ∣ w.b := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have c : w.unitG ∣ w.c := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨_,_,_,_,hx,hw,_,_⟩ := w.geometry
  have r : w.unitG ∣ w.W := by rw [← hw];exact Nat.dvd_sub c b
  have x : w.unitG ∣ w.x := by rw [← hx];exact Nat.dvd_sub b (Nat.dvd_mul_left_of_dvd a 2)
  have t : w.unitG ∣ w.r := by
    rw [show w.r=w.P-w.k*w.W by have e : w.P=w.k*w.W+w.r := w.eq;omega]
    rw [← w.geometry.2.2.2.2.2.2.1]
    exact Nat.dvd_sub (Nat.dvd_sub b a) (Nat.dvd_mul_left_of_dvd r _)
  have dm {i j : Nat} (z : w.unitG ∣ i) (v : w.unitG ∣ j) : w.unitG ∣ min i j := by
    by_cases e : i≤j
    · rwa [Nat.min_eq_left e]
    rwa [Nat.min_eq_right (by omega : j≤i)]
  rw [w.gates.2]
  exact dm (dm x (Nat.dvd_sub t x))
    (dm (Nat.dvd_sub r (Nat.dvd_mul_left_of_dvd x 2)) (Nat.dvd_sub r t))

def launch := w.base+(w.P-w.W)+w.gateLo

theorem gateOrigin (n : Nat) (k : w.base≤n) (h : w.play.central n) :
    ∃ x, x<w.gateSize ∧ Route w.play.O w.b w.a w.c (w.launch+x) n := by
  obtain ⟨t,l,u,_,r⟩ := w.middleGate n k h
  refine ⟨t-w.gateLo,by unfold gateSize;omega,?_⟩
  rw [show w.launch+(t-w.gateLo)=w.gateAt t by unfold launch gateAt;omega]
  exact r

theorem midA {p q m : Nat} (s : SoloCase w.play p q w.a w.b w.c m) :
    m*w.unitG≤w.gateSize := by
  exact tipBound s.only (by rw [Nat.add_comm];exact s.ratio)
    (dirDiv s.trio.two) (dirDiv s.trio.one) (dirDiv s.trio.three) s.gp
    w.gateDiv _ (w.gateOrigin)

theorem midB {p q m : Nat} (s : SoloCase w.play p q w.b w.c w.a m) :
    m*w.unitG≤w.gateSize := by
  apply tipBound s.only.swap s.ratio (dirDiv s.trio.one) (dirDiv s.trio.two)
    (dirDiv s.trio.three) s.gp w.gateDiv (N:=w.base) w.launch
  intro t l y
  obtain ⟨x,k,r⟩ := w.gateOrigin t l (linkSwap.mp y)
  exact ⟨x,k,r.swap⟩

end Wedge.Param
