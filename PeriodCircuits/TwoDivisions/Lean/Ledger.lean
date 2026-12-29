import Final
namespace Wedge

def Stage (o : Nat → Prop) (p q : Nat) :=
  0 < p ∧ ∀ s d, 0 < d → (Period o s d ↔ p ∣ d ∧ q ≤ s)

theorem Stage.per {o : Nat → Prop} {p q : Nat} (h : Stage o p q) :
    Period o q p := (h.2 q p h.1).mpr ⟨Nat.dvd_refl _,Nat.le_refl _⟩

namespace Ledger

noncomputable def F (o : Nat → Prop) (i : Nat) := bit (o i)
noncomputable def I (o : Nat → Prop) (S d n : Nat) : Int :=
  (total (F o) n S : Int) - total (cross o S d) n d
noncomputable def J (o : Nat → Prop) (u v w n : Nat) :=
  I o (u+v) w n + I o (u+w) v n - I o (v+w) u n

theorem add (f : Nat → Nat) (n k : Nat) : total f n (k+1) = total f n k+f (n+k) := rfl

theorem countSum (f g : Nat → Nat) (n k : Nat) :
    total (fun i => f i+g i) n k = total f n k+total g n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [add,add,add,ih];omega

theorem countConst (n k c : Nat) : total (fun _ => c) n k = k*c := by
  induction k with
  | zero => simp [total];rfl
  | succ k ih => rw [add,ih,Nat.succ_mul]

theorem constSum {f : Nat → Nat} {n k a : Nat} (r : ∀ i, n ≤ i → f i=a) :
    total f n k=k*a := by
  induction k with
  | zero => simp [total];rfl
  | succ k ih => rw [add,ih,Nat.succ_mul,r _ (by omega)]

theorem rotate {f : Nat → Nat} {p q : Nat} (per : Period f q p) (t : Nat) :
    total f (q+t) p=total f q p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := slide f (q+t) p
    rw [per _ (by omega),ih] at h
    rw [← Nat.add_assoc];omega

theorem avg {f : Nat → Nat} {p q : Nat} (per : Period f q p) (k : Nat) :
    total (fun i => total f i k) q p=k*total f q p := by
  induction k with
  | zero => rw [Nat.zero_mul];exact (constSum (a:=0) (fun _ _ => rfl)).trans (Nat.mul_zero _)
  | succ k ih =>
    simp only [add,countSum,ih,Nat.succ_mul]
    have e (n : Nat) : total (fun i => f (i+k)) q n=total f (q+k) n := by
      induction n with
      | zero => rfl
      | succ n h => rw [add,add,h,show q+n+k=q+k+n by omega]
    rw [e,rotate per]

theorem zeroAfter {f : Nat → Nat} {p q : Nat} (per : Period f q p) (hp : 0 < p)
    (g : total f q p=0) (n : Nat) (l : q ≤ n) : f n=0 := by
  have s := rotate per (n-q)
  rw [Nat.add_sub_cancel' l,g] at s
  have h (k : Nat) (a : 0 < k) : f n ≤ total f n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [add]
      by_cases e : k=0
      · rw [e,Nat.add_zero];omega
      have := ih (by omega);omega
  have := h p hp;omega

variable {o : Nat → Prop} {p q u v w : Nat}

theorem delta (h : MoveLaw o u v w) (n : Nat) :
    I o (u+v) w (n+1) = I o (u+v) w n + defect o (u+v) w n := by
  have a := h.balance n 1
  rw [add,show total (defect o (u+v) w) n 0=0 from rfl,Nat.zero_add] at a
  simp only [Nat.add_zero] at a
  unfold I F;omega

theorem iffHole (h : MoveLaw o u v w) (n : Nat) :
    defect o (u+v) w n = 1 ↔ Hole o n u v w ∧ o (n+(u+v)) := by
  unfold defect bit Hole
  have a := h.push (n+v)
  have b := h.rot.push (n+u)
  rw [show n+v+u=n+(u+v) by omega] at a
  rw [Nat.add_assoc] at b
  grind only

theorem rise (h : MoveLaw o u v w) (n : Nat) :
    J o u v w (n+1) - J o u v w n =
      (defect o (u+v) w n : Int)+defect o (u+w) v n-defect o (v+w) u n ∧
    J o u v w n ≤ J o u v w (n+1) ∧ J o u v w (n+1) ≤ J o u v w n + 2 := by
  have k := h.rot.rot.swap
  have A := delta h n
  have B := delta k n
  have C := delta h.rot n
  have a := smallBit (o (n+(u+v)) ∧ ¬o n ∧ ¬o (n+w))
  have b := smallBit (o (n+(u+w)) ∧ ¬o n ∧ ¬o (n+v))
  have c := smallBit (o (n+(v+w)) ∧ ¬o n ∧ ¬o (n+u))
  change defect o (u+v) w n ≤ 1 at a
  change defect o (u+w) v n ≤ 1 at b
  change defect o (v+w) u n ≤ 1 at c
  unfold J
  by_cases y : defect o (v+w) u n = 1
  · obtain ⟨⟨z,V,W,U⟩,_⟩ := (iffHole h.rot n).mp y
    have X : o (n+(u+v)) ∨ o (n+(u+w)) := by
      rcases (h _).mp z with g|g|g
      · exact .inl (h.two n z U V W g).1
      · have := (h.rot.two n z V W U g).2
        rw [Nat.add_comm v u] at this;exact .inl this
      · have := (h.rot.rot.two n z W U V g).1
        rw [Nat.add_comm w u] at this;exact .inr this
    rcases X with g|g
    · have := (iffHole h n).mpr ⟨⟨z,U,V,W⟩,g⟩;omega
    · have := (iffHole k n).mpr ⟨⟨z,U,W,V⟩,g⟩;omega
  omega

theorem mono (h : MoveLaw o u v w) {n m : Nat} (l : n ≤ m) : J o u v w n ≤ J o u v w m := by
  induction l with
  | refl => omega
  | @step m _ ih => exact Int.le_trans ih (rise h m).2.1

end Ledger
end Wedge
