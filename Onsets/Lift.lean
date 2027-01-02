import Turn
namespace Wedge.Lift
open Necklace

def old (o : Nat → Prop) (n : Nat) := 0<n ∧ o (n-1)
def jump (o : Nat → Prop) (n : Nat) := o n ≠ old o n
def Edge (u v w d : Nat) (e : Int) :=
  (d=u ∧ e=1) ∨ ((d=v ∨ d=w) ∧ e= -1)

inductive X (o : Nat → Prop) (u v w : Nat) : Int → Nat → Prop where
  | root : X o u v w 0 0
  | step {n d : Nat} {i e : Int} : X o u v w i n → Edge u v w d e →
      jump o (n+d) → X o u v w (i+e) (n+d)

def Ever (o : Nat → Prop) (u v w : Nat) (i : Int) := ∃ n, X o u v w i n
def Live (o : Nat → Prop) (u v w : Nat) (i : Int) := ∀ t, ∃ n, t≤n ∧ X o u v w i n
def Window (o : Nat → Prop) (u v w : Nat) :=
  ∀ i n, X o u v w i n → (∃ j, X o u v w (i-1) j ∧ j+u≤n) →
    ∃ m, X o u v w (i-1) m ∧ n≤m+u ∧ m≤n+w
def Last (o : Nat → Prop) (u v w : Nat) :=
  ∀ i n, X o u v w i n → Ever o u v w (i-1) → ∃ m, X o u v w (i-1) m ∧ n≤m+u
def Weak (o : Nat → Prop) (u v w : Nat) :=
  ∀ i, Ever o u v w (i-1) → Live o u v w i → Live o u v w (i-1)

variable {o : Nat → Prop} {u v w n d : Nat} {i e : Int}

theorem Window.last (h : Window o u v w) : Last o u v w := by
  rintro j m x ⟨t,y⟩
  by_cases a : t+u≤m
  · obtain ⟨k,b,c,_⟩ := h j m x ⟨_,y,a⟩
    exact ⟨_,b,c⟩
  exact ⟨_,y,by omega⟩

theorem Last.weak (a : Last o u v w) : Weak o u v w := by
  intro j y z t
  obtain ⟨m,b,x⟩ := z (t+u)
  obtain ⟨k,r,s⟩ := a _ _ x y
  exact ⟨k,by omega,r⟩

structure Board (o : Nat → Prop) (u v w : Nat) : Prop where
  law : MoveLaw o u v w
  pu : 0<u
  pv : 0<v
  pw : 0<w

theorem Board.start (b : Board o u v w) : o 0 := by
  have := b.pu
  have := b.pv
  have := b.pw
  exact Classical.byContradiction fun a => by have := (b.law 0).mp a; omega

theorem Board.pos (b : Board o u v w) (h : Edge u v w d e) : 0<d := by
  have := b.pu
  have := b.pv
  have := b.pw
  unfold Edge at h
  omega

theorem X.changed (x : X o u v w i n) (b : Board o u v w) : jump o n := by
  cases x with
  | root => simp [jump,old,b.start]
  | step _ _ a => exact a

theorem Board.opposite (b : Board o u v w) (h : Edge u v w d e)
    (a : jump o n) (c : jump o (n+d)) : o (n+d) ↔ ¬o n := by
  have f (m : Nat) : o m → ¬o (m+d) := by
    rcases h with ⟨rfl,_⟩|⟨rfl|rfl,_⟩
    · exact b.law.push _
    · exact b.law.rot.push _
    · exact b.law.rot.rot.push _
  have k : old o n → ¬old o (n+d) := by
    rintro ⟨p,r⟩ ⟨_,s⟩
    apply f _ r
    rwa [show n-1+d=n+d-1 by omega]
  have := f n
  unfold jump at *
  grind only

theorem X.sign (x : X o u v w i n) (b : Board o u v w) : o n ↔ i%2=0 := by
  induction x with
  | root => simp [b.start]
  | @step m t j z y r a ih =>
    rw [b.opposite r (y.changed b) a,ih]
    unfold Edge at r
    omega

theorem X.bounds (x : X o u v w i n) (b : Board o u v w) : -(n:Int)≤i ∧ i≤n := by
  induction x with
  | root => omega
  | step _ a _ ih =>
    have := b.pos a
    unfold Edge at a
    omega

theorem X.phase (x : X o u v w i n) : (D u v w:Int) ∣ (n:Int)-i*u := by
  induction x with
  | root => simp
  | @step m t j z y r a ih =>
    rw [Int.add_mul,Int.natCast_add,show (m:Int)+t-(j*u+z*u)=(m-j*u)+(t-z*u) by omega]
    apply Int.dvd_add ih
    rcases r with ⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · simp
    · rw [show (t:Int)- -1*(u:Int)=↑(u+t) by omega]
      exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    · rw [show (t:Int)- -1*(u:Int)=↑(u+t) by omega]
      exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)

theorem X.cross (x : X o u v w i n) (k : Int)
    (h : (0≤k ∧ k≤i) ∨ (i≤k ∧ k≤0)) : ∃ m, m≤n ∧ X o u v w k m := by
  induction x with
  | root => exact ⟨0,by omega,by rw [show k=0 by omega];exact .root⟩
  | @step m t j z y r a ih =>
    by_cases f : k=j+z
    · exact ⟨_,Nat.le_refl _,f.symm ▸ X.step y r a⟩
    have hh : (0≤k ∧ k≤j) ∨ (j≤k ∧ k≤0) := by unfold Edge at r;grind only
    obtain ⟨b,c,d⟩ := ih hh
    exact ⟨b,by omega,d⟩

theorem Ever.between {j k : Int} (a : Ever o u v w i) (b : Ever o u v w j)
    (l : i≤k) (r : k≤j) : Ever o u v w k := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  by_cases a : 0≤k
  · obtain ⟨m,_,z⟩ := y.cross k (by omega)
    exact ⟨_,z⟩
  obtain ⟨m,_,z⟩ := x.cross k (by omega)
  exact ⟨_,z⟩

theorem Board.each (b : Board o u v w) (h : jump o n) : ∃ j, X o u v w j n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n=0
    · subst n; exact ⟨0,.root⟩
    have k (t : Nat) (g : 0<t) (z : Int) (h : Edge u v w t z)
        (r : t≤n ∧ jump o (n-t)) : ∃ j, X o u v w j n := by
      obtain ⟨j,x⟩ := ih _ (by omega) r.2
      have e := Nat.sub_add_cancel r.1
      exact ⟨j+z,e ▸ X.step x h (by rwa [e])⟩
    have aux (t : Nat) (g : ¬(t≤n ∧ jump o (n-t))) :
        (t≤n ∧ o (n-t)) ↔ (t≤n-1 ∧ o (n-1-t)) := by
      by_cases y : t≤n
      · have z : o (n-t)=old o (n-t) := Classical.byContradiction (fun c => g ⟨y,c⟩)
        rw [z,old,show n-t-1=n-1-t by omega]
        grind only
      grind only
    by_cases a : u≤n ∧ jump o (n-u)
    · exact k _ b.pu 1 (.inl ⟨rfl,rfl⟩) a
    by_cases c : v≤n ∧ jump o (n-v)
    · exact k _ b.pv (-1) (.inr ⟨.inl rfl,rfl⟩) c
    by_cases d : w≤n ∧ jump o (n-w)
    · exact k _ b.pw (-1) (.inr ⟨.inr rfl,rfl⟩) d
    have f : (¬o n) ↔ ¬o (n-1) := by
      rw [b.law n,b.law (n-1),aux _ a,aux _ c,aux _ d]
    apply False.elim
    apply h
    unfold old
    grind only

end Wedge.Lift
