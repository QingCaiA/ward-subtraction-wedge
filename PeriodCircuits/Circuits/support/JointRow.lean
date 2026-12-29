import JointRoad

namespace Wedge.Param
open Road
variable (w : Param)

theorem lowPresent {i : Nat} (hi : i<w.W) (u : ¬w.pattern i)
    (v : ¬w.pattern (w.x+i)) : w.play.lowMark (w.base+i) := by
  have := w.geometry
  have := w.size
  have := w.hr
  have a : ¬w.pattern (w.x+(i+w.W)) := by
    rw [← Nat.add_assoc,← w.repeats (w.x+i+w.W) (by omega) (by omega),
      Nat.add_sub_cancel]
    exact v
  refine ⟨(w.stripA _ (by omega)).mpr u,?_⟩
  let n := w.base+i+(w.b+w.c-w.a)
  have s : ¬w.play.O (n-w.a) := by
    rw [show n-w.a=w.base+(2*w.P+(i+w.W)) by unfold n;omega]
    exact fun b => a ((w.farC _ (by omega)).mp b)
  have t : ¬w.play.O (n-w.b) := by
    rw [show n-w.b=w.base+(w.P+(i+w.W)) by unfold n;omega]
    exact fun b => a ((w.farB _ (by omega)).mp b)
  have r : ¬w.play.O (n-w.c) := by
    rw [show n-w.c=w.base+(w.P+i) by unfold n;omega]
    exact fun b => v ((w.farB _ (by omega)).mp b)
  apply Classical.byContradiction
  intro z
  rcases (w.play.lawO n).mp z with b|b|b
  · exact s b.2
  · exact t b.2
  exact r b.2

theorem sourceEarly (j i : Nat) (l : j<w.k) (h : w.sourceC i) :
    w.play.outer (j*w.H+i) := by
  have := w.geometry
  have := w.size
  have := w.hx
  have := w.hr
  have := w.hy
  obtain ⟨lo,hi,_⟩ := h
  have f (t : Nat) (p : t<w.a)
      (z : w.L-w.W+w.x≤w.P-1-t ∨ (w.P-1-t)%w.W≥w.x) :
      w.play.O (j*w.H+t) := by
    have d := Nat.mul_le_mul_right w.H (show j+1≤w.k by omega)
    rw [Nat.succ_mul] at d
    change nim w.a w.b w.c _=0
    rw [w.formula _ (by rw [Nat.succ_mul w.k];omega),w.read_word _ _ (by omega)]
    unfold readRow block
    rw [ite_eq_left (by omega)]
    have sm (m : Nat) (k : m+w.W≤w.L) (mul : w.W ∣ m) :
        w.growA m (w.P-1-t)=0 := by
      let u := w.P-1-t
      have low : w.x≤u := by unfold u;omega
      have high : u<m+w.x → m≤u → (w.P-1-t)%w.W<w.x := by
        intro a b
        obtain ⟨z1,ez⟩ := mul
        rw [show w.P-1-t=(u-m)+w.W*z1 by unfold u;omega,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
        omega
      unfold growA U
      change (if u<w.x then 1 else if u<m then (if u%w.W<w.x then 1 else 0) else
        if u<m+w.x then 2 else 0)=0
      unfold u at *
      split
      · omega
      split
      · split <;> omega
      split <;> omega
    unfold row
    split
    · exact sm (j*w.W) (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right w.W (by omega))
        (Nat.dvd_mul_left _ _)
    exact sm (w.L-w.W) (by omega) (Nat.dvd_sub w.multiple (Nat.dvd_refl _))
  refine ⟨f i (by omega) (.inl (by omega)),?_⟩
  change w.play.O (j*w.H+i+(w.a+w.b-w.c))
  rw [Nat.add_assoc]
  apply f _ (by omega)
  right
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem sourcePin (i : Nat) (h : w.sourceC i) : w.play.outer (w.base+i) := by
  have := w.geometry
  have := w.size
  obtain ⟨lo,hi,z⟩ := h
  refine ⟨(w.stripA i (by omega)).mpr (fun a => by have := (w.atStart i hi).mp a;omega),?_⟩
  change w.play.O (w.base+i+(w.a+w.b-w.c))
  rw [show w.base+i+(w.a+w.b-w.c)=w.base+(w.a+i-w.W) by omega]
  exact (w.stripA _ (by omega)).mpr (fun a => by have := (w.lastStrip _ hi).mp a;omega)

theorem sourceRoute (i : Nat) (h : w.sourceC i) :
    Route w.play.O w.c w.a w.b i (w.base+i) := by
  have := w.geometry
  have all (j : Nat) (l : j≤w.k) : Route w.play.O w.c w.a w.b i (j*w.H+i) := by
    induction j with
    | zero => rw [Nat.zero_mul,Nat.zero_add];exact .here
    | succ j ih =>
      refine (ih (by omega)).later ⟨?_,.inl (by rw [Nat.succ_mul];omega)⟩
      by_cases k : j+1<w.k
      · exact w.sourceEarly (j+1) i k h
      rw [show j+1=w.k by omega]
      exact w.sourcePin _ h
  exact all w.k (Nat.le_refl _)

def leftH (j : Nat) := j<w.W ∧ j<w.r-2*w.x ∨
  w.r≤j ∧ j<w.W ∧ j-w.r<w.W-2*w.x

def pool := w.W-w.r+min (w.r-w.x) (2*(w.r-2*w.x))

def place (j : Nat) :=
  if w.r≤j then j-w.r else if 3*w.x≤w.r ∨ j<w.r-2*w.x then w.W-w.r+j
  else w.W-w.r+(w.r-2*w.x)+(j-w.x)

theorem leftRange {i : Nat} (l : i<w.W) (a : ¬w.pattern i) (b : ¬w.pattern (w.x+i)) :
    w.leftH i := by
  have := w.smallSlotSpec i l a b
  have := w.ht
  have := w.size
  unfold smallSlot at *
  unfold leftH
  split at * <;> omega

theorem placement {i : Nat} (l : w.leftH i ∨ w.sourceC i) : w.place i<w.pool := by
  have := w.hr
  have := w.ht
  have := w.size
  unfold leftH sourceC at l
  unfold place pool
  split <;> (try split) <;> omega

theorem placeInject {i j : Nat} (l : w.leftH i ∨ w.sourceC i)
    (r : w.leftH j ∨ w.sourceC j) (e : w.place i=w.place j) : i=j := by
  have := w.hr
  have := w.ht
  have := w.size
  unfold leftH sourceC at l r
  unfold place at e
  split at e <;> (try split at e) <;> (try split at e) <;> (try split at e) <;> omega

end Wedge.Param

