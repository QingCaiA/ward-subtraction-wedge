import Portals

namespace Wedge.Param
open Single Lift Lift.Merge
variable (w : Param)

def unitG := scale w.a w.b w.c
def slot (i : Nat) := if i<w.r then i-w.depth else i-2*w.depth

theorem scales : w.unitG ∣ w.base ∧ w.unitG ∣ w.depth ∧ w.unitG ∣ w.W-2*w.depth := by
  have a : w.unitG ∣ w.a := Nat.gcd_dvd_left _ _
  have b : w.unitG ∣ w.b := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have c : w.unitG ∣ w.c := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨_,_,_,_,hx,hw,_,hh⟩ := w.geometry
  have dx : w.unitG ∣ w.x := by rw [← hx];exact Nat.dvd_sub b (Nat.dvd_mul_left_of_dvd a 2)
  have dw : w.unitG ∣ w.W := by rw [← hw];exact Nat.dvd_sub c b
  have x : w.unitG ∣ w.depth := by
    have := w.size
    have := w.hr
    have := w.hx
    have := w.geometry
    unfold depth
    by_cases h : w.x≤w.r-w.x
    · rwa [Nat.min_eq_left h]
    rw [Nat.min_eq_right (by omega : w.r-w.x≤w.x),show w.r-w.x=w.a-w.L by omega]
    exact Nat.dvd_sub a (Nat.dvd_trans dw w.multiple)
  exact ⟨by unfold base;rw [hh];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_add a c) _,
    x,by rw [← hw];exact Nat.dvd_sub (Nat.dvd_sub c b) (Nat.dvd_mul_left_of_dvd x 2)⟩

theorem slotSpec {i : Nat} (s : w.anchor i) :
    w.slot i<w.W-2*w.depth ∧ (w.slot i)%w.unitG=(w.base+i)%w.unitG := by
  have := w.size
  have := w.ht
  have := w.hr
  have := w.hy
  have := w.hx
  have da : w.depth=min w.x (w.r-w.x) := rfl
  obtain ⟨m,h⟩ := w.scales.1
  have ed : w.unitG ∣ i-w.slot i := by
    unfold anchor portal notch at s
    unfold slot
    split
    · rw [show i-(i-w.depth)=w.depth by omega]
      exact w.scales.2.1
    rw [show i-(i-2*w.depth)=2*w.depth by omega]
    exact Nat.dvd_mul_left_of_dvd w.scales.2.1 2
  obtain ⟨j,e⟩ := ed
  have l : w.slot i≤i := by unfold slot;split <;> omega
  refine ⟨by unfold anchor portal notch at s;unfold slot;split <;> omega,?_⟩
  rw [h,Nat.add_comm (w.unitG*m),Nat.add_mul_mod_self_left]
  have k := Nat.add_mul_mod_self_left (w.slot i) w.unitG j
  rw [← e,Nat.add_sub_cancel' l] at k
  exact k.symm

theorem slotUnique {i j : Nat} (a : w.anchor i) (b : w.anchor j) (eq : w.slot i=w.slot j) :
    i=j := by
  have := w.hx
  have := w.hr
  have da : w.depth=min w.x (w.r-w.x) := rfl
  unfold anchor portal notch at *
  unfold slot at eq
  split at eq <;> split at eq <;> omega

variable {p q m u v h t : Nat}

theorem lateCapacity
    (s : SoloCase w.play p q u v h m) (k : w.base≤t) (l : q+w.W≤t)
    (x : Trap w.shiftView.diff u v h t) :
    m*w.unitG≤w.W-2*w.depth := by
  have hp := s.only.stage.1
  have g0 : 0<w.unitG := Nat.pos_of_dvd_of_pos s.gp hp
  have W0 : 0<w.W := by have := w.size;have := w.hx;omega
  let Q := q+w.W-1
  have H : Period w.shiftView.diff (Q+1) p := by
    rw [show Q+1=q+w.W by unfold Q;omega]
    exact lagPeriod s.only.stage.per w.W
  have t0 : Q<t := by unfold Q;omega
  have r : Period w.shiftView.diff (Q+1) (u+v) := by rw [s.ratio];exact H.mul m
  let f (i : Nat) := t+i*p
  have b (i : Nat) : Q<f i ∧ Trap w.shiftView.diff u v h (f i) ∧ (f i)%w.unitG=t%w.unitG := by
    refine ⟨by unfold f;omega,translateTrap (H.mul i) t0 x,?_⟩
    obtain ⟨j,e⟩ := Nat.dvd_mul_left_of_dvd s.gp i
    change i*p=w.unitG*j at e
    unfold f
    rw [e,Nat.add_mul_mod_self_left]
  have inj (i j : Nat) (a : i<m) (c : j<m) (e : (f i)%(u+v)=(f j)%(u+v)) : i=j := by
    have a1 : i*p<u+v := by rw [s.ratio];exact Nat.mul_lt_mul_of_pos_right a hp
    have a2 : j*p<u+v := by rw [s.ratio];exact Nat.mul_lt_mul_of_pos_right c hp
    have E := plusMod (u+v-t%(u+v)) e
    have L1 (d : Nat) (l : d<u+v) :
        (t+d+(u+v-t%(u+v)))%(u+v)=d := by
      have := Nat.mod_lt t (show 0<u+v by omega)
      have eq : (t+(u+v-t%(u+v)))%(u+v)=0 := by
        rw [← Nat.mod_add_mod,show t%(u+v)+(u+v-t%(u+v))=u+v by omega,Nat.mod_self]
      rw [Nat.add_right_comm,← Nat.mod_add_mod,eq,Nat.zero_add,Nat.mod_eq_of_lt l]
    rw [show f i=t+i*p by rfl,show f j=t+j*p by rfl,L1 _ a1,L1 _ a2] at E
    exact Nat.eq_of_mul_eq_mul_right hp E
  have src (i : Nat) := w.cutSource (P:=PairClass Q u v (f i))
    (show w.base≤f i by unfold f;omega) (b i).2.1.1 (.here ⟨(b i).1,.inl rfl⟩)
  let R (i : Nat) := Classical.choose (src i)
  have ok (i : Nat) : w.anchor (R i) ∧ w.shiftView.diff (w.seedAt (R i)) ∧
      ToGoal w.shiftView (PairClass Q u v (f i)) (w.seedAt (R i)) ∧
      (w.base+R i)%w.unitG=(f i)%w.unitG := Classical.choose_spec (src i)
  have idx (i : Nat) := w.slotSpec (ok i).1
  have cmp : m≤(w.W-2*w.depth)/w.unitG := by
    apply cap m _ (fun i => w.slot (R i)/w.unitG)
    · intro i _
      apply (Nat.div_lt_iff_lt_mul g0).mpr
      rw [Nat.div_mul_cancel w.scales.2.2]
      exact (idx i).1
    intro i j il jl eq
    have e : R i=R j := by
      apply w.slotUnique (ok i).1 (ok j).1
      have h1 := Nat.div_add_mod' (w.slot (R i)) w.unitG
      rw [eq,(idx i).2,(ok i).2.2.2,(b i).2.2,← (b j).2.2,← (ok j).2.2.2,
        ← (idx j).2,Nat.div_add_mod'] at h1
      exact h1.symm
    have a1 := (ok i).2.2.1
    rw [e] at a1
    exact inj i j il jl (uniquePair s.narrow s.trio r (b i).1 (b j).1
      (b i).2.1 (b j).2.1 ⟨_,(ok j).2.1,a1,(ok j).2.2.1⟩)
  exact (Nat.le_div_iff_mul_le g0).mp cmp

end Wedge.Param
