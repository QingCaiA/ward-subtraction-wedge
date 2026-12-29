import Sum

namespace Wedge

def visits (f : Nat → Nat) (n y : Nat) := ∃ i, i < n ∧ f i = y

noncomputable def weight (N : Nat) (P : Nat → Prop) :=
  total (fun y => bit (P y)) 0 N

theorem total_plus (f g : Nat → Nat) (n : Nat) :
    total (fun y => f y+g y) 0 n = total f 0 n + total g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun y => f y+g y) 0 n + (f (0+n)+g (0+n)) =
      total f 0 n+f (0+n)+(total g 0 n+g (0+n))
    omega

theorem single_weight (y n : Nat) :
    total (fun i => bit (i=y)) 0 n = bit (y<n) := by
  induction n with
  | zero => simp [total,bit];rfl
  | succ n ih =>
    change total (fun i => bit (i=y)) 0 n + bit (0+n=y) = bit (y<n+1)
    rw [ih];unfold bit;split <;> split <;> split <;> omega

theorem freshVisits (f : Nat → Nat) (N : Nat) (h : ∀ i, f i < N)
    (k : Nat) (new : ∀ i j, i < j → j < k → f i ≠ f j) :
    weight N (visits f k) = k := by
  induction k with
  | zero =>
    have eq : (fun y => bit (visits f 0 y)) = (fun _ : Nat => 0) := by
      funext y
      simp [bit,visits]
    unfold weight
    rw [eq]
    clear h
    induction N with
    | zero => rfl
    | succ n ih => exact ih
  | succ k ih =>
    have step : (fun y => bit (visits f (k+1) y)) =
        (fun y => bit (visits f k y) + bit (y=f k)) := by
      funext y
      have E : visits f (k+1) y ↔ visits f k y ∨ y=f k := by
        constructor
        · rintro ⟨i,hi,e⟩
          by_cases u : i=k
          · subst i; exact .inr e.symm
          exact .inl ⟨i,by omega,e⟩
        · rintro (⟨i,hi,e⟩|e)
          · exact ⟨i,by omega,e⟩
          · exact ⟨k,by omega,e.symm⟩
      have F : visits f k y → y ≠ f k := by
        rintro ⟨i,hi,e⟩ g
        exact new i k hi (by omega) (e.trans g)
      unfold bit
      grind only
    have a := ih (fun i j x y => new i j x (by omega))
    unfold weight at *
    rw [step,total_plus,single_weight,a]
    simp [bit,h k]

def Signature (f : Nat → Nat) (q p : Nat) : Prop :=
  ∀ i d, 0 < d → (f (i+d) = f i ↔ q ≤ i ∧ p ∣ d)

theorem freshRange {f : Nat → Nat} {q p : Nat} (sg : Signature f q p)
    (i j : Nat) (ij : i < j) (endpt : j < q+p) : f i ≠ f j := by
  intro eq
  have z := (sg i (j-i) (by omega)).mp (by rw [Nat.add_sub_cancel' (by omega),eq])
  have := Nat.le_of_dvd (by omega : 0 < j-i) z.2
  omega

theorem capacity {f : Nat → Nat} {q p : Nat} (sg : Signature f q p)
    {N : Nat} (h : ∀ i, f i < N) : q+p ≤ N := by
  obtain ⟨i,j,e,le,x⟩ := repeatIndex _ _ h
  exact Nat.le_trans (Nat.le_of_not_lt (fun lt => freshRange sg i j e lt x)) le

theorem weight_formula {f : Nat → Nat} {q p : Nat} (sg : Signature f q p)
    (pos : 0 < p) {N : Nat} (h : ∀ i, f i < N) :
    weight N (visits f N) = q+p := by
  have e := capacity sg h
  have up : visits f N = visits f (q+p) := by
    funext y
    apply propext
    constructor
    · rintro ⟨i,_,rfl⟩
      suffices ∀ i, visits f (q+p) (f i) from this i
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        by_cases r : j < q+p
        · exact ⟨j,r,rfl⟩
        have t := (sg (j-p) p pos).mpr ⟨by omega,Nat.dvd_refl _⟩
        rw [Nat.sub_add_cancel (by omega)] at t
        rw [t]
        exact ih (j-p) (by omega)
    · rintro ⟨i,hi,ei⟩
      exact ⟨i,by omega,ei⟩
  rw [up]
  exact freshVisits _ _ h _ (freshRange sg)

theorem lateWeight {f : Nat → Nat} {q p : Nat} (sg : Signature f q p)
    (pos : 0 < p) {N : Nat} (h : ∀ i, f i < N) :
    weight N (visits (fun i => f (N+i)) N) = p := by
  have e := capacity sg h
  have t : Signature (fun i => f (N+i)) 0 p := by
    intro i d hd
    change f (N+(i+d)) = f (N+i) ↔ _
    rw [← Nat.add_assoc,sg _ _ hd]
    have : q ≤ N+i := by omega
    simp [this]
  simpa using weight_formula t pos (fun i => h (N+i))

end Wedge
