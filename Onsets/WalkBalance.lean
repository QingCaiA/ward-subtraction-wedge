import WheelPeriod
namespace Wedge.Walk
open Ledger Single

variable {z : Nat → Nat} {N l t i : Nat}

theorem totalBound (c : ∀ i, z i≤1) (i l : Nat) : total z i l≤l := by
  induction l with
  | zero => exact Nat.le_refl _
  | succ l ih => rw [add];have := c (i+l);omega

theorem sumLe (u : ∀ i, z i≤t) (n : Nat) : total z 0 n≤n*t := by
  induction n with
  | zero => rw [Nat.zero_mul];exact Nat.le_refl _
  | succ n ih => rw [add,Nat.succ_mul];have := u (0+n);omega

theorem leSum (u : ∀ i, t≤z i) (n : Nat) : n*t≤total z 0 n := by
  induction n with
  | zero => simp
  | succ n ih => rw [add,Nat.succ_mul];have := u (0+n);omega

theorem levels (p : Period z 0 N)
    (b : N*t<l*total z 0 N) (a : l*total z 0 N<N*(t+1)) :
    (∃ i, total z (i+1) l≤t) ∧ (∃ i, t<total z (i+1) l) := by
  have y := avg (p.later (show 0≤1 by omega)) l
  have s := rotate p 1
  rw [Nat.zero_add] at s
  rw [s] at y
  let w := fun i => total z (i+1) l
  have h (n : Nat) : total w 0 n=total (fun i => total z i l) 1 n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [add,add,ih,Nat.zero_add,Nat.add_comm 1 n]
  rw [← h] at y
  constructor
  · apply Classical.byContradiction
    intro no
    have u : ∀ i, t+1≤w i := fun i => Nat.lt_of_not_ge (fun r => no ⟨i,r⟩)
    have := leSum u N
    omega
  apply Classical.byContradiction
  intro no
  have u : ∀ i, w i≤t := fun i => Nat.le_of_not_gt (fun r => no ⟨i,r⟩)
  have := sumLe u N
  omega

theorem everywhere {P : Nat → Prop} (p : Period P 0 N) (h : 0<N)
    (s : ∀ i, P i → P (i+1)) (e : ∃ i, P i) (j : Nat) : P j := by
  obtain ⟨i,x⟩ := e
  have a : ∀ m, i≤m → P m := by
    intro m b
    induction b with
    | refl => exact x
    | step _ ih => exact s _ ih
  rw [← p.mul i j (by omega)]
  exact a _ (by have := Nat.le_mul_of_pos_right i h;omega)

theorem crosses (p : Period z 0 N) (h : 0<N) (c : ∀ i, z i≤1)
    (b : N*t<l*total z 0 N) (a : l*total z 0 N<N*(t+1)) :
    (∃ i, total z (i+1) l=t+1 ∧ z i=0 ∧ z (i+l)=1) ∧
    (∃ i, total z (i+1) l=t ∧ z i=1 ∧ z (i+l)=0) := by
  have per (i : Nat) : total z (i+N) l=total z i l := by
    clear a b
    induction l with
    | zero => rfl
    | succ k ih =>
      rw [add,add,ih,Nat.add_right_comm i N k,p _ (by omega)]
  have low : Period (fun i => total z i l≤t) 0 N := by intro i _;simp only [per]
  have high : Period (fun i => t<total z i l) 0 N := by intro i _;simp only [per]
  obtain ⟨⟨i,u⟩,⟨j,v⟩⟩ := levels p b a
  constructor
  · apply Classical.byContradiction
    intro no
    have s : ∀ m, total z m l≤t → total z (m+1) l≤t := by
      intro m y
      have := c (m+l)
      have := slide z m l
      by_cases k : total z (m+1) l≤t
      · exact k
      exact False.elim (no ⟨m,by omega,by omega,by omega⟩)
    exact Nat.not_le_of_gt v (everywhere low h s ⟨_,u⟩ (j+1))
  apply Classical.byContradiction
  intro no
  have s : ∀ m, t<total z m l → t<total z (m+1) l := by
    intro m y
    have := c m
    have := slide z m l
    by_cases k : t<total z (m+1) l
    · exact k
    exact False.elim (no ⟨m,by omega,by omega,by omega⟩)
  exact Nat.not_le_of_gt (everywhere high h s ⟨_,v⟩ (i+1)) u

end Wedge.Walk
