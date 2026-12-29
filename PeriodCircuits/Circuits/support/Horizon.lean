import Bounded
namespace Wedge

theorem sumAtMost {f : Nat → Nat} (h : ∀ i, f i ≤ 1) (s k : Nat) : total f s k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    change total f s k + f (s+k) ≤ _
    have := h (s+k)
    omega

theorem totalPlus (f g : Nat → Nat) (k : Nat) :
    total (fun i => f i+g i) 0 k = total f 0 k + total g 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change total (fun i => f i+g i) 0 k + (f (0+k)+g (0+k)) =
      total f 0 k + f (0+k) + (total g 0 k + g (0+k))
    omega

theorem defectCap {o : Nat → Prop} {e f d : Nat} (law : MoveLaw o e f d) (k : Nat) :
    total (defect o (e+f) d) 0 k ≤ e+f+d := by
  have a := law.balance 0 k
  have b := sumAtMost (f:=fun i => bit (o i)) (fun i => smallBit _) (0+k) (e+f)
  have c := sumAtMost (f:=cross o (e+f) d) (fun i => smallBit _) 0 d
  omega

namespace Play
variable (w : Play)
noncomputable def faults (i : Nat) :=
  defect w.O (w.c+w.a) w.b i + defect w.O (w.b+w.c) w.a i

theorem fault (t : Nat) (x : w.J t) : 1 ≤ w.faults t := by
  obtain ⟨z,a,b,c⟩ := x
  have k (u d : Nat) (p : w.O (t+u)) (n : ¬w.O (t+d)) : defect w.O u d t = 1 := by
    unfold defect bit
    rw [ite_eq_left ⟨p,z,n⟩]
  unfold faults
  rcases (w.lawO t).mp z with r|r|r
  · have y := (w.lawO.two t z a b c r).2
    rw [Nat.add_comm w.a w.c] at y
    rw [k _ _ y b];omega
  · have y := (w.lawO.rot.two t z b c a r).1
    rw [k _ _ y a];omega
  · have y := (w.lawO.rot.rot.two t z c a b r).1
    rw [k _ _ y b];omega

theorem budget (k : Nat) : total w.faults 0 k ≤ 2*w.span := by
  have g := defectCap w.lawO.rot k
  have h := defectCap w.lawO.rot.rot k
  unfold faults span
  rw [totalPlus];omega

theorem gap (m : Nat) : ∃ i, i ≤ 2*w.span ∧ ∀ t, i*m ≤ t → t < i*m+m → ¬w.J t := by
  apply Classical.byContradiction
  intro h
  let M := 2*w.span+1
  have event (i : Nat) : ∃ t, i < M → (i*m ≤ t ∧ t < i*m+m ∧ w.J t) := by
    by_cases k : i < M
    · have a : ∃ t, i*m ≤ t ∧ t < i*m+m ∧ w.J t := by
        apply Classical.byContradiction
        intro r
        exact h ⟨i,by unfold M at k;omega,fun t l u v => r ⟨t,l,u,v⟩⟩
      obtain ⟨t,v⟩ := a
      exact ⟨t,fun _ => v⟩
    · exact ⟨0,fun e => False.elim (k e)⟩
  let j := fun i => if i < M then Classical.choose (event i) else i*m
  have lo (i : Nat) : i*m ≤ j i := by
    unfold j
    split
    · exact (Classical.choose_spec (event i) (by assumption)).1
    · omega
  have hi (i : Nat) (k : i < M) : j i < i*m+m ∧ w.J (j i) := by
    unfold j
    rw [ite_eq_left k]
    exact (Classical.choose_spec (event i) k).2
  have g : M ≤ total w.faults 0 (M*m) := by
    apply manyHits _ _ _ j
    · intro i k
      have := lo (i+1)
      rw [Nat.succ_mul] at this
      have := (hi i k).1
      omega
    · intro i k
      have := Nat.mul_le_mul_right m (show i+1 ≤ M by omega)
      rw [Nat.succ_mul] at this
      exact Nat.lt_of_lt_of_le (hi i k).1 this
    · intro i k; exact w.fault _ (hi i k).2
  have v := w.budget (M*m)
  unfold M at g v
  omega

def horizon := (2*w.span)*w.corridorSize+25*(w.span*w.span)+w.c

theorem cubic {p q Q : Nat} (z : w.Zone) (ex : Exact w.a w.b w.c p q Q) :
    q ≤ w.horizon := by
  obtain ⟨i,l,g⟩ := w.gap w.corridorSize
  have := w.noHolesBound z ex g
  have := Nat.mul_le_mul_right w.corridorSize l
  unfold horizon
  omega

end Play
end Wedge

