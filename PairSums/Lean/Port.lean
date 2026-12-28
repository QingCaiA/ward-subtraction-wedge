import Boundary
namespace Wedge.Lift
open Necklace
variable {o : Nat → Prop} {u v w p q n m : Nat} {i j : Int}

theorem finiteCut (o : Nat → Prop) (u v w : Nat) (a : Int) (k : Nat) :
    ∃ t, ∀ l : Int, a≤l → l≤a+k → ∀ n, t≤n → X o u v w l n → Live o u v w l := by
  have single (l : Int) : ∃ t, ∀ n, t≤n → X o u v w l n → Live o u v w l := by
    by_cases h : Live o u v w l
    · exact ⟨0,fun _ _ _ => h⟩
    apply Classical.byContradiction
    intro g
    apply h
    intro t
    exact Classical.byContradiction fun r => g ⟨t,fun n s x => False.elim (r ⟨n,s,x⟩)⟩
  induction k with
  | zero =>
    obtain ⟨t,r⟩ := single a
    exact ⟨t,fun l x y => by rw [show l=a by omega];exact r⟩
  | succ k ih =>
    obtain ⟨t,r⟩ := ih
    obtain ⟨s,g⟩ := single (a+↑(k+1 : Nat))
    refine ⟨t+s,?_⟩
    intro l x y n z h
    by_cases e : l≤a+k
    · exact r l x e n (by omega) h
    rw [show l=a+↑(k+1 : Nat) by omega] at h ⊢
    exact g n (by omega) h

theorem Weak.down (h : Weak o u v w) (a : Ever o u v w i)
    (b : Live o u v w j) (l : i≤j) : Live o u v w i := by
  obtain ⟨m,_,x⟩ := b 0
  have e : Ever o u v w j := ⟨m,x⟩
  suffices ∀ k : Nat, ∀ t : Int, i≤t → t≤j → j-t≤k → Live o u v w t from
    this (j-i).toNat i (by omega) l (by omega)
  intro k
  induction k with
  | zero =>
    intro t r s g
    rwa [show t=j by omega]
  | succ k ih =>
    intro t r s g
    by_cases eq : t=j
    · rwa [eq]
    have u1 := h (t+1) (a.between e (by omega) (by omega))
      (ih (t+1) (by omega) (by omega) (by omega))
    rwa [Int.add_sub_cancel] at u1

theorem first (h : Weak o u v w) (b : Board o u v w) (r : Period o q (D u v w))
    (l : q+1≤n) (y : Enter o u n) (x : X o u v w i (n+u))
    (z : Live o u v w i) (a : Ever o u v w j) : i≤j := by
  apply Int.le_of_not_gt
  intro g
  obtain ⟨m,s,k⟩ := h i (a.between ⟨_,x⟩ (by omega) (by omega)) z (q+1)
  have := noLeft b r l y x (k:=i-1) (by simp) k
  omega

theorem Weak.period (h : Weak o u v w) (s : Stage o p q) (a : Triangle o q u v w)
    (pu : 0<u) (pv : 0<v) (pw : 0<w)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) : p=D u v w := by
  have b : Board o u v w := ⟨a.law,pu,pv,pw⟩
  have d : p ∣ D u v w := Nat.dvd_gcd A B
  have pd : 0<D u v w := Nat.gcd_pos_of_pos_left _ (by omega)
  have r := (s.2 q _ pd).mpr ⟨d,Nat.le_refl _⟩
  obtain ⟨t,c⟩ := finiteCut o u v w (-(q:Int)-D u v w) (2*q+D u v w+1)
  obtain ⟨k,l,g⟩ := entry s a pu pv pw A B C
  let n := k+t*p
  have lo : t≤n ∧ q+1≤n := by have := Nat.le_mul_of_pos_right t s.1; unfold n;omega
  have y : Enter o u n := by unfold n;rw [(enterPer s.per u).mul t _ l];exact g
  have z : Enter o u (n+p) := by rw [enterPer s.per u n lo.2];exact y
  have pick (m : Nat) (mt : t≤m) (mq : q+1≤m) (e : Enter o u m) :
      ∃ i, X o u v w i (m+u) ∧ ∀ j, Ever o u v w j → i≤j := by
    obtain ⟨i,x⟩ := b.each e.2
    have v1 := boundedEntry b r mq e x
    have live := c i v1.1 (by omega) _ (by omega) x
    exact ⟨i,x,fun _ j => first h b r mq e x live j⟩
  obtain ⟨i,x,f⟩ := pick n lo.1 lo.2 y
  obtain ⟨j,x',f'⟩ := pick (n+p) (by omega) (by omega) z
  have eq := Int.le_antisymm (f j ⟨_,x'⟩) (f' i ⟨_,x⟩)
  subst j
  have e := Int.dvd_sub x'.phase x.phase
  rw [show (↑(n+p+u):Int)-i*u-(↑(n+u)-i*u)=p by omega,Int.ofNat_dvd] at e
  exact Nat.dvd_antisymm d e

theorem three {a b c Q : Nat} (h : region a b c) (e : Exact a b c p q Q) :
    let o := loss a b c
    (p ∣ a+b → p ∣ a+c → ¬p ∣ b+c → Weak o a b c → p=Nat.gcd (a+b) (a+c)) ∧
    (p ∣ a+b → p ∣ b+c → ¬p ∣ a+c → Weak o b a c → p=Nat.gcd (a+b) (b+c)) ∧
    (p ∣ a+c → p ∣ b+c → ¬p ∣ a+b → Weak o c a b → p=Nat.gcd (a+c) (b+c)) := by
  obtain ⟨s,t,x,y,z,_⟩ := Ledger.setup h e
  refine ⟨fun m n f g => g.period s t x (by omega) (by omega) m n f,?_,?_⟩
  · intro m n f g
    rw [Nat.add_comm a b] at m ⊢
    exact g.period s t.swap (by omega) x (by omega) m n f
  intro m n f g
  rw [Nat.add_comm a c] at m ⊢
  rw [Nat.add_comm b c] at n ⊢
  exact g.period s t.rot.rot (by omega) x (by omega) m n f

end Wedge.Lift
