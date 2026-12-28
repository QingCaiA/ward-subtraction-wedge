import Reverse

namespace Wedge

theorem unit (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> omega

theorem repeatIndex (M : Nat) (f : Nat → Nat) (h : ∀ i, f i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ f i = f j := by
  induction M generalizing f with
  | zero => have := h 0;omega
  | succ M ih =>
    by_cases u : ∃ i, i ≤ M ∧ f i = f (M+1)
    · obtain ⟨i,e,g⟩ := u
      exact ⟨i,M+1,by omega,by omega,g⟩
    let g (i : Nat) := if f i < f (M+1) then f i else f i-1
    by_cases z : M=0
    · have := h 0
      have := h (M+1)
      exact False.elim (u ⟨0,by omega,by omega⟩)
    obtain ⟨i,j,ij,jM,e⟩ := ih g (by
      intro i
      have := h i
      have := h (M+1)
      unfold g
      split <;> omega)
    have l : f i ≠ f (M+1) := fun eq => u ⟨i,by omega,eq⟩
    have r : f j ≠ f (M+1) := fun eq => u ⟨j,by omega,eq⟩
    refine ⟨i,j,ij,by omega,?_⟩
    unfold g at e
    split at e <;> split at e <;> omega

def digits (g : Nat → Nat) (base count : Nat) : Nat :=
  Nat.rec 0 (fun j r => r*base + g j) count

theorem digits_lt (g : Nat → Nat) (b n : Nat) (h : ∀ j, g j < b) :
    digits g b n < b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have le := Nat.mul_le_mul_right b (show digits g b n+1 ≤ b^n from ih)
    rw [Nat.succ_mul] at le
    rw [Nat.pow_succ]
    change digits g b n*b+g n < _
    have := h n
    omega

theorem unpack {x y i j b : Nat} (hi : i < b) (hj : j < b)
    (e : x*b+i = y*b+j) : x=y ∧ i=j := by
  have m := congrArg (· % b) e
  change (x*b+i)%b=(y*b+j)%b at m
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at m
  have n : x*b=y*b := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) n,m⟩

theorem digits_eq (g l : Nat → Nat) (b n : Nat) (h : ∀ j, g j < b) (k : ∀ j, l j < b)
    (e : digits g b n=digits l b n) : ∀ i, i<n → g i=l i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change digits g b n*b+g n=digits l b n*b+l n at e
    have p := unpack (h n) (k n) e
    intro i hi
    by_cases f : i=n
    · exact f.symm ▸ p.2
    exact ih p.1 i (by omega)

namespace MoveLaw
variable {a b c : Nat} {f : Nat → Prop}

open Classical in
noncomputable def pair (f : Nat → Prop) (a n : Nat) :=
  if f (n+a) then 2 else bit (f n)
open Classical in
noncomputable def triple (f : Nat → Prop) (a n : Nat) :=
  if f (n+a) then 4 else bit (f n)+2*bit (f (n+2*a))

theorem pairBound (n : Nat) : pair f a n < 3 := by
  unfold pair
  have := unit (f n)
  split <;> omega

theorem tripleBound (n : Nat) : triple f a n < 5 := by
  unfold triple
  have := unit (f n)
  have := unit (f (n+2*a))
  split <;> omega

variable (h : MoveLaw f a b c)
include h

theorem pairRead (n m : Nat) (e : pair f a n=pair f a m) :
    f n=f m ∧ f (n+a)=f (m+a) := by
  have := h.push n
  have := h.push m
  unfold pair bit at e
  grind only

theorem tripleRead (n m : Nat) (e : triple f a n=triple f a m) :
    f n=f m ∧ f (n+a)=f (m+a) ∧ f (n+2*a)=f (m+2*a) := by
  have := h.push n
  have := h.push m
  have u := h.push (n+a)
  have v := h.push (m+a)
  rw [show n+a+a=n+2*a by omega] at u
  rw [show m+a+a=m+2*a by omega] at v
  unfold triple bit at e
  grind (splits := 40) -ring only

noncomputable def state (f : Nat → Prop) (a c n : Nat) :=
  digits (fun j => triple f a (n+j)) 5 (c-2*a) * 3^(3*a-c) +
    digits (fun j => pair f a (n+(c-2*a)+j)) 3 (3*a-c)

omit h in
theorem stateBound (n : Nat) : state f a c n < 5^(c-2*a)*3^(3*a-c) := by
  have p := digits_lt (fun j => triple f a (n+j)) 5 (c-2*a) (fun _ => tripleBound _)
  have q := digits_lt (fun j => pair f a (n+(c-2*a)+j)) 3 (3*a-c) (fun _ => pairBound _)
  have g := Nat.mul_le_mul_right (3^(3*a-c)) (Nat.succ_le_of_lt p)
  rw [Nat.succ_mul] at g
  unfold state
  omega

theorem stateRead (lo : 2*a < c) (hi : c < 3*a) (n m : Nat)
    (e : state f a c n = state f a c m) :
    ∀ i, i < c → f (n+i) = f (m+i) := by
  have low (k : Nat) := digits_lt (fun j => pair f a (k+(c-2*a)+j)) 3 (3*a-c)
    (fun _ => pairBound _)
  unfold state at e
  have r := unpack (low n) (low m) e
  have p (j : Nat) (hj : j < c-2*a) := h.tripleRead (n+j) (m+j)
    (digits_eq _ _ _ _ (fun _ => tripleBound _) (fun _ => tripleBound _) r.1 j hj)
  have q (j : Nat) (hj : j < 3*a-c) := h.pairRead (n+(c-2*a)+j) (m+(c-2*a)+j)
    (digits_eq _ _ _ _ (fun _ => pairBound _) (fun _ => pairBound _) r.2 j hj)
  have fst (j : Nat) (hj : j < a) : f (n+j)=f (m+j) ∧ f (n+j+a)=f (m+j+a) := by
    by_cases small : j < c-2*a
    · exact ⟨(p j small).1,(p j small).2.1⟩
    have e₁ := q (j-(c-2*a)) (by omega)
    rwa [show n+(c-2*a)+(j-(c-2*a))=n+j by omega,
      show m+(c-2*a)+(j-(c-2*a))=m+j by omega] at e₁
  intro i hi'
  by_cases s : i < a
  · exact (fst i s).1
  by_cases t : i < 2*a
  · rw [show n+i=n+(i-a)+a by omega,show m+i=m+(i-a)+a by omega]
    exact (fst _ (by omega)).2
  rw [show n+i=n+(i-2*a)+2*a by omega,show m+i=m+(i-2*a)+2*a by omega]
  exact (p _ (by omega)).2.2

end MoveLaw
end Wedge
