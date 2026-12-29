import OnePeriod
namespace Wedge.Stretch
open Lift

def Changes {α : Sort _} (z : Nat → α) (n : Nat) := n=0 ∨ z n≠z (n-1)

structure ScaleMap (f : Nat → Nat) : Prop where
  zero : f 0=0
  inc : ∀ n m, n<m → f n<f m

def Fits (x : Nat → Nat) (f : Nat → Nat) (d D : Nat) :=
  ∀ n, Changes x n → f (n+d)=f n+D

def Blocks {α : Sort _} (x y : Nat → α) (f : Nat → Nat) :=
  ∀ n i, f n≤i → i<f (n+1) → y i=x n

variable {f x y : Nat → Nat} {a b c A B C n m i d D : Nat}

theorem ScaleMap.mono (h : ScaleMap f) (n m : Nat) : f n≤f m ↔ n≤m := by
  have := h.inc n m
  have := h.inc m n
  by_cases e : n=m
  · rw [e];simp
  omega

theorem ScaleMap.locate (h : ScaleMap f) (t : Nat) : ∃ n, f n≤t ∧ t<f (n+1) := by
  induction t with
  | zero => exact ⟨0,by rw [h.zero];omega,by have := h.inc 0 (0+1) (by omega);omega⟩
  | succ t ih =>
    obtain ⟨k,l,r⟩ := ih
    by_cases s : t+1<f (k+1)
    · exact ⟨k,by omega,s⟩
    exact ⟨k+1,by omega,by have := h.inc (k+1) (k+1+1) (by omega);omega⟩

theorem lastChange (x : Nat → Nat) (n : Nat) :
    ∃ j, j≤n ∧ Changes x j ∧ ∀ k, j≤k → k≤n → x k=x j := by
  induction n with
  | zero => exact ⟨0,by omega,.inl rfl,fun k _ l => by rw [show k=0 by omega]⟩
  | succ n ih =>
    by_cases g : x (n+1)=x n
    · obtain ⟨j,l,h,r⟩ := ih
      refine ⟨j,by omega,h,?_⟩
      intro k a b
      by_cases e : k=n+1
      · rw [e,g,r _ l (Nat.le_refl _)]
      exact r _ a (by omega)
    exact ⟨_,Nat.le_refl _,.inr g,fun k p q => by rw [show k=n+1 by omega]⟩

theorem optionValue (h : ScaleMap f) (z : Fits x f d D) (p : 0<d) (q : 0<D)
    (l : f n≤i) (r : i<f (n+1)) (map : ∀ j, j<i → ∀ m, f m≤j → j<f (m+1) → y j=x m) :
    (if 0<D ∧ D≤i then y (i-D) else 4) = (if 0<d ∧ d≤n then x (n-d) else 4) := by
  have cut (k : Nat) (g : Changes x k) : f k+D≤i ↔ k+d≤n := by
    rw [← z k g]
    have := (h.mono (n+1) (k+d))
    have := (h.mono (k+d) n)
    omega
  have e := cut 0 (.inl rfl)
  rw [h.zero,Nat.zero_add,Nat.zero_add] at e
  by_cases a : D≤i
  · obtain ⟨m,w,t⟩ := h.locate (i-D)
    rw [ite_eq_left ⟨q,a⟩,ite_eq_left ⟨p,e.mp a⟩,map _ (by omega) _ w t]
    obtain ⟨j,j1,j2,j3⟩ := lastChange x m
    obtain ⟨k,k1,k2,k3⟩ := lastChange x (n-d)
    have jn := (cut j j2).mp (by have := (h.mono _ _).mpr j1;omega)
    have km := (cut k k2).mpr (by omega)
    have k0 : k≤m := by have := h.mono (m+1) k;omega
    rcases Nat.le_total m (n-d) with v|v
    · rw [k3 _ k0 v,k3 _ k1 (Nat.le_refl _)]
    rw [j3 _ j1 (Nat.le_refl _),j3 _ (by omega) v]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem sgBlocks (h : ScaleMap f) (pa : 0<a) (pb : a<b) (pc : b<c)
    (pA : 0<A) (pB : A<B) (pC : B<C)
    (u : Fits (nim a b c) f a A) (v : Fits (nim a b c) f b B)
    (w : Fits (nim a b c) f c C) : Blocks (nim a b c) (nim A B C) f := by
  intro n i l r
  induction i using Nat.strongRecOn generalizing n with
  | ind i ih =>
    conv => lhs; rw [nim]
    conv => rhs; rw [nim]
    rw [optionValue h u pa pA l r ih,optionValue h v (by omega) (by omega) l r ih,
      optionValue h w (by omega) (by omega) l r ih]

theorem lossBlocks (u : Blocks (nim a b c) (nim A B C) f) :
    Blocks (loss a b c) (loss A B C) f := by
  intro n i l r
  unfold loss
  rw [u n i l r]

theorem lossFit (u : Fits (nim a b c) f d D) (n : Nat) (h : jump (loss a b c) n) :
    f (n+d)=f n+D := by
  apply u
  by_cases e : n=0
  · exact .inl e
  right
  intro y
  exact h (by rw [old,and_iff_right (by omega : 0<n),loss,y,loss])

end Wedge.Stretch
