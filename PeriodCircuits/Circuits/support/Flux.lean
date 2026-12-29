import Windows

namespace Wedge

def Period {α : Sort _} (f : Nat → α) (s d : Nat) : Prop :=
  ∀ n, s ≤ n → f (n+d) = f n

def Hole (f : Nat → Prop) (n : Nat) (a b c : Nat) :=
  ¬f n ∧ ¬f (n+a) ∧ ¬f (n+b) ∧ ¬f (n+c)

def MoveLaw (f : Nat → Prop) (a b c : Nat) :=
  ∀ n, ¬f n ↔ (a ≤ n ∧ f (n-a)) ∨ (b ≤ n ∧ f (n-b)) ∨ (c ≤ n ∧ f (n-c))

theorem law {a b c : Nat} (ha : 0 < a) (hb : a < b) (hc : b < c) :
    MoveLaw (loss a b c) a b c := by
  intro n
  unfold loss
  rw [losing, Classical.not_not]
  constructor
  · rintro ⟨t,h,_,h',z⟩
    rcases h with rfl|rfl|rfl
    · exact .inl ⟨h',z⟩
    · exact .inr (.inl ⟨h',z⟩)
    · exact .inr (.inr ⟨h',z⟩)
  · rintro (⟨h,z⟩|⟨h,z⟩|⟨h,z⟩)
    · exact ⟨a,by simp,ha,h,z⟩
    · exact ⟨b,by simp,by omega,h,z⟩
    · exact ⟨c,by simp,by omega,h,z⟩

namespace MoveLaw
variable {f : Nat → Prop} {a b c : Nat} (h : MoveLaw f a b c)
include h

theorem rot : MoveLaw f b c a := by
  intro n
  rw [h]
  grind only

theorem swap : MoveLaw f b a c := by
  intro n
  rw [h]
  grind only

theorem push (n : Nat) (hn : f n) : ¬ f (n+a) :=
  (h _).mpr (.inl ⟨by omega,by rwa [Nat.add_sub_cancel]⟩)

theorem splitPair (n : Nat) (hn : f n) :
    f (n+(a+b)) ↔ ¬ (c ≤ n+(a+b) ∧ f (n+(a+b)-c)) := by
  have h₁ := h.push n hn
  have h₂ := h.rot.push n hn
  have e := h (n+(a+b))
  rw [show n+(a+b)-a=n+b by omega, show n+(a+b)-b=n+a by omega] at e
  grind only

theorem two (n : Nat) (h₀ : ¬f n) (h₁ : ¬f (n+a)) (h₂ : ¬f (n+b))
    (h₃ : ¬f (n+c)) (p : a ≤ n ∧ f (n-a)) : f (n+(a+b)) ∧ f (n+(a+c)) := by
  have e₁ : ¬f (n+b-a) := by rw [show n+b-a=n-a+b by omega]; exact h.rot.push _ p.2
  have e₂ : ¬f (n+c-a) := by rw [show n+c-a=n-a+c by omega]; exact h.rot.rot.push _ p.2
  have d₁ := (h _).mp h₂
  have d₂ := (h _).mp h₃
  rw [Nat.add_sub_cancel] at d₁ d₂
  have d₃ : c ≤ n+b ∧ f (n+b-c) := by grind only
  have d₄ : b ≤ n+c ∧ f (n+c-b) := by grind only
  have e₃ : ¬f (n+(a+b)-c) := by
    rw [show n+(a+b)-c=n+b-c+a by omega]; exact h.push _ d₃.2
  have e₄ : ¬f (n+(a+c)-b) := by
    rw [show n+(a+c)-b=n+c-b+a by omega]; exact h.push _ d₄.2
  have s := h (n+(a+b))
  have t := h (n+(a+c))
  rw [show n+(a+b)-a=n+b by omega, show n+(a+b)-b=n+a by omega] at s
  rw [show n+(a+c)-a=n+c by omega, show n+(a+c)-c=n+a by omega] at t
  grind only

end MoveLaw

open Classical in
noncomputable def bit (P : Prop) := if P then (1 : Nat) else 0

def total (g : Nat → Nat) (s k : Nat) : Nat :=
  Nat.rec 0 (fun i z => z + g (s+i)) k

theorem slide (g : Nat → Nat) (s k : Nat) :
    total g (s+1) k + g s = total g s k + g (s+k) := by
  induction k with
  | zero => simp [total]; rfl
  | succ k ih =>
    change total g (s+1) k + g (s+1+k) + g s = total g s k + g (s+k) + g (s+(k+1))
    rw [show s+1+k=s+(k+1) by omega]
    omega

theorem total_eq (g : Nat → Nat) (s d k : Nat) (hp : Period g s d) :
    total g (s+d) k = total g s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change total g (s+d) k + g (s+d+k) = total g s k + g (s+k)
    rw [ih,show s+d+k=s+k+d by omega,hp _ (by omega)]

noncomputable def cross (f : Nat → Prop) (u t n : Nat) :=
  bit (f n ∧ t ≤ n+u ∧ f (n+u-t))

noncomputable def defect (f : Nat → Prop) (u t n : Nat) :=
  bit (f (n+u) ∧ ¬f n ∧ ¬f (n+t))

namespace MoveLaw
variable {f : Nat → Prop} {a b c : Nat} (h : MoveLaw f a b c)
include h

theorem step (n : Nat) :
    bit (f (n+(a+b))) + cross f (a+b) c n =
    bit (f n) + cross f (a+b) c (n+c) + defect f (a+b) c n := by
  have p := h.splitPair n
  have q := h.rot.rot.push n
  unfold cross defect bit
  rw [show n+c+(a+b)-c=n+(a+b) by omega]
  have h₄ : c ≤ n+c+(a+b) := by omega
  by_cases x : f n
  · have := p x
    have := q x
    grind (splits := 35) -ring only
  · by_cases y : f (n+c) <;> by_cases z : f (n+(a+b)) <;> simp [x,y,z,h₄]

theorem balance (s k : Nat) :
    total (fun i => bit (f i)) (s+k) (a+b) + total (cross f (a+b) c) s c =
    total (fun i => bit (f i)) s (a+b) + total (cross f (a+b) c) (s+k) c +
      total (defect f (a+b) c) s k := by
  induction k with
  | zero => simp [total]; rfl
  | succ k ih =>
    rw [← Nat.add_assoc s k 1]
    have h₁ := slide (fun i => bit (f i)) (s+k) (a+b)
    have h₂ := slide (cross f (a+b) c) (s+k) c
    have h₃ := h.step (s+k)
    have h₄ : total (defect f (a+b) c) s (k+1) =
        total (defect f (a+b) c) s k + defect f (a+b) c (s+k) := rfl
    omega

theorem noDefect (tri : c ≤ a+b) {s d : Nat} (hd : 0 < d) (hp : Period f s d) :
    ¬ (f (s+(a+b)) ∧ ¬f s ∧ ¬f (s+c)) := by
  intro bad
  have p : Period (fun i => bit (f i)) s d := by
    intro i hi
    simp only [hp i hi]
  have q : Period (cross f (a+b) c) s d := by
    intro i hi
    unfold cross
    rw [hp i hi]
    rw [show i+d+(a+b)-c=i+(a+b)-c+d by omega,hp _ (by omega)]
    simp [show c ≤ i+(a+b) by omega,show c ≤ i+d+(a+b) by omega]
  have b₀ := h.balance s d
  rw [total_eq _ _ _ _ p,total_eq _ _ _ _ q] at b₀
  have pos (k : Nat) (hk : 0 < k) : 0 < total (defect f (a+b) c) s k := by
    induction k with
    | zero => omega
    | succ k ih =>
      change 0 < total (defect f (a+b) c) s k + defect f (a+b) c (s+k)
      by_cases he : k = 0
      · subst k
        simp [defect,bit,bad]
      · have := ih (by omega); omega
  have := pos d hd
  omega

end MoveLaw
end Wedge
