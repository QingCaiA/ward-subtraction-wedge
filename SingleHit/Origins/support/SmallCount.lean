import SmallStrip

namespace Wedge.Road
open Lift.Merge
variable {h K m : Nat}

theorem countSpaced (k : 0<K) (y : 0<h) (I : Nat → Nat)
    (b : ∀ i, I i<h) (r : ∀ i j, I i%K=I j%K)
    (inj : ∀ i j, i<m → j<m → I i=I j → i=j) : (m-1)*K<h := by
  have s : m≤(h-1)/K+1 := by
    apply cap m _ (fun i => I i/K)
    · intro i _
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (show I i≤h-1 by have := b i;omega))
    intro i j l t e
    apply inj i j l t
    have g := Nat.div_add_mod' (I i) K
    change I i/K=I j/K at e
    rw [e,r i j,Nat.div_add_mod'] at g
    exact g.symm
  have z := (Nat.le_div_iff_mul_le k).mp (Nat.sub_le_iff_le_add.mpr s)
  omega

theorem stripDiv {g : Nat} (k : 0<K) (d : g ∣ K) (a : g ∣ h) (b : (m-1)*K<h) :
    m*g≤h := by
  have r := Nat.mul_le_mul_left (m-1) (Nat.le_of_dvd k d)
  obtain ⟨s,r1⟩ := a
  have t : m≤s := by
    apply Nat.le_of_not_gt
    intro e
    have := Nat.mul_le_mul_right g (show s≤m-1 by omega)
    rw [Nat.mul_comm g s] at r1
    omega
  rw [r1,Nat.mul_comm g s]
  exact Nat.mul_le_mul_right _ t

end Wedge.Road

namespace Wedge.Param
open Single Road
variable (w : Param)

def smallSlot (i : Nat) := if i<w.r then w.W+i-w.r else i-w.r

theorem smallSlotSpec (i : Nat) (h : i<w.W) (a : ¬w.pattern i) (b : ¬w.pattern (w.x+i)) :
    w.smallSlot i<w.W-2*w.x := by
  have := w.hr
  have := w.size
  have := w.ht
  have := w.hy
  have := w.hx
  unfold smallSlot
  split
  next e =>
    have := (not_congr (w.atStart i h)).mp a
    have := (not_congr (w.atStart (w.x+i) (by omega))).mp b
    omega
  have s := (w.strip w.L (w.P-1-(w.x+i)) w.multiple).2
  unfold pattern at b
  rw [s (by omega) (by omega)] at b
  omega

theorem slotResidue {i K : Nat} (dv : K ∣ w.W) :
    (w.base+w.r+w.smallSlot i)%K=(w.base+i)%K := by
  have := w.ht
  have := w.size
  unfold smallSlot
  split
  · obtain ⟨u,k⟩ := dv
    rw [show w.base+w.r+(w.W+i-w.r)=w.base+i+K*u by omega,Nat.add_mul_mod_self_left]
  rw [show w.base+w.r+(i-w.r)=w.base+i by omega]

theorem smallInject {i j : Nat} (l : i<w.W) (h : j<w.W)
    (eq : w.smallSlot i=w.smallSlot j) : i=j := by
  have := w.ht
  have := w.size
  unfold smallSlot at eq
  split at eq <;> split at eq <;> omega

theorem lowCopies {p q m K : Nat} (kp : K ∣ p) (kw : K ∣ w.W)
    {e f : Nat} (h : Only w.play.O p q e w.a f)
    (arr : e=w.b ∧ f=w.c ∨ e=w.c ∧ f=w.b) (eq : w.a+e=m*p) (pos : 0<K) :
    (m-1)*K<w.W-2*w.x := by
  have := w.geometry
  have := w.size
  have := w.hx
  have := w.hy
  have ds : K ∣ w.a+e := by rw [eq];exact Nat.dvd_mul_left_of_dvd kp m
  have dw : K ∣ w.a+w.b ∧ K ∣ w.a+w.c := by
    have z : w.a+w.c=w.a+w.b+w.W := by omega
    rcases arr with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨ds,by rw [z];exact Nat.dvd_add ds kw⟩
    have t := Nat.dvd_sub ds kw
    rw [show w.a+w.c-w.W=w.a+w.b by omega] at t
    exact ⟨t,ds⟩
  obtain ⟨t,b,y⟩ := hasTip h w.base
  have g (i : Nat) : Tip w.play.O w.a e f q (t+i*p) := tipShift (h.stage.per.mul i) y
  have x (i : Nat) : w.lowSource (t+i*p) := by
    apply w.traceLow _ (by omega)
    have z := (g i).2.1
    rcases arr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z
    exact linkSwap.mp z
  let I (i : Nat) := Classical.choose (x i)
  have ok (i : Nat) : I i<w.W ∧ w.smallSlot (I i)<w.W-2*w.x ∧
      (w.base+w.r+w.smallSlot (I i))%K=t%K ∧
      Joined w.play.O w.a e f (w.base+I i) (t+i*p) := by
    obtain ⟨l,a,c,d⟩ := Classical.choose_spec (x i)
    obtain ⟨z,v⟩ := d K dw.1 dw.2
    refine ⟨l,w.smallSlotSpec _ l a c,?_,?_⟩
    · obtain ⟨u,k⟩ := Nat.dvd_mul_left_of_dvd kp i
      rw [w.slotResidue kw,show (w.base+I i)%K=(t+i*p)%K from z,k,Nat.add_mul_mod_self_left]
    rcases arr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact v
    exact v.swap
  apply countSpaced pos (by omega) (fun i => w.smallSlot (I i)) (fun i => (ok i).2.1)
  · intro i j
    have u := (ok i).2.2.1.trans (ok j).2.2.1.symm
    rw [← Nat.add_mod_mod,← Nat.add_mod_mod (w.base+w.r) (w.smallSlot (I j))] at u
    exact cancelPhase (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) u
  intro i j l z v
  have same := w.smallInject (ok i).1 (ok j).1 v
  have r := (ok i).2.2.2
  rw [same] at r
  have c := Joined.trans h.swap.tri.law r.symm (ok j).2.2.2
  have ph := c.tips h.swap.per (g i) (g j)
  have u1 : i*p<w.a+e := by rw [eq];exact Nat.mul_lt_mul_of_pos_right l h.stage.1
  have v1 : j*p<w.a+e := by rw [eq];exact Nat.mul_lt_mul_of_pos_right z h.stage.1
  exact Nat.eq_of_mul_eq_mul_right h.stage.1 (cancelPhase u1 v1 ph)

end Wedge.Param
