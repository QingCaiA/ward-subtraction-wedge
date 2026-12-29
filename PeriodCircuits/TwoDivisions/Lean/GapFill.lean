import Frontier
namespace Wedge.Lift
open Necklace Ledger

def Solid (P : Int → Prop) :=
  ∀ i j k, P i → P j → i≤k → k≤j → P k

def Mesh (r : Int) (P : Int → Prop) :=
  ∀ i j, P i → P j → i<j → ∃ k, P k ∧ i<k ∧ k≤j ∧ k≤i+r

def Slice (o : Nat → Prop) (u v w s len : Nat) (i : Int) :=
  ∃ n, s≤n ∧ n<s+len ∧ X o u v w i n

def Bottom (o : Nat → Prop) (u v w : Nat) (i : Int) :=
  Ever o u v w i ∧ ∀ j, Ever o u v w j → i≤j

def Keeps (o : Nat → Prop) (u v w : Nat) :=
  ∃ i, Bottom o u v w i ∧ Live o u v w i

variable {o : Nat → Prop} {u v w q n m : Nat} {i j : Int}

theorem Pair.triad (b : Pair o q u v w) (l : q≤n) :
    o (n+u) ↔ ¬o n ∧ ¬o (n+u+u) := by
  rw [doubleLocal b.tri b.ab b.ac (by omega : q≤n+u),Nat.add_assoc n u v,b.ab n l]
  exact and_comm

theorem Pair.missing (b : Pair o q u v w) (l : q<n) (h : jump o n)
    (no : ¬jump o (n+u)) (a : Nat) (la : a≤1) (g : ¬o (n-a)) :
    o (n+u+u-a) := by
  have eq : o (n+u) = old o (n+u) := Classical.byContradiction fun e => no e
  have h1 := b.triad (n:=n) (by omega)
  have h2 := b.triad (n:=n-1) (by omega)
  rw [show n-1+u=n+u-1 by omega,show n+u-1+u=n+u+u-1 by omega] at h2
  unfold jump old at h
  unfold old at eq
  rw [and_iff_right (by omega : 0<n+u)] at eq
  rw [and_iff_right (by omega : 0<n)] at h
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> grind only

theorem X.matchSide (x : X o u v w j m) (b : Pair o q u v w) (l : q<m)
    (k : q<n) (e : (D u v w:Int) ∣ (n:Int)-j*u) (a : Nat) (ha : a≤1) :
    o (n-a) ↔ (j+a)%2=0 := by
  have d := Int.dvd_sub e x.phase
  rw [show (n:Int)-j*u-(m-j*u)=↑(n-a)-↑(m-a) by omega] at d
  rw [periodEq b.per (by omega : q≤n-a) (by omega : q≤m-a) d]
  exact x.side b.toBoard (by omega) a ha

theorem Live.stepThree (x : Live o u v w i) (y : Live o u v w j) (b : Pair o q u v w)
    (l : i<j) (r : j≤i+3) : Live o u v w (i+1) := by
  by_cases eq : j=i+1
  · rwa [← eq]
  obtain ⟨n,ln,z⟩ := x (q+1)
  obtain ⟨m,lm,t⟩ := y (q+1)
  obtain ⟨a,ha,e⟩ : ∃ a : Nat, a≤1 ∧ (i+a)%2≠0 := by
    by_cases f : i%2=0
    · exact ⟨1,by omega,by omega⟩
    exact ⟨0,by omega,by omega⟩
  suffices jump o (n+u) from (z.step (e:=1) (.inl ⟨rfl,rfl⟩) this).live b (by omega)
  apply Classical.byContradiction
  intro no
  have p := b.missing ln (z.changed b.toBoard) no a ha
    (fun g => e ((z.side b.toBoard (by omega) a ha).mp g))
  rcases (show j=i+2 ∨ j=i+3 by omega) with rfl|rfl
  · have d : (D u v w:Int) ∣ (↑(n+u+u):Int)-(i+2)*u := by
      rw [Int.add_mul,Int.two_mul,show (↑(n+u+u):Int)-(i*u+(u+u))=n-i*(u:Int) by omega]
      exact z.phase
    have := (t.matchSide b lm (by omega) d a ha).mp p
    omega
  have d : (D u v w:Int) ∣ (↑(n+u+u+u):Int)-(i+3)*u := by
    rw [Int.add_mul,show (↑(n+u+u+u):Int)-(i*u+3*u)=n-i*(u:Int) by omega]
    exact z.phase
  have f := (t.matchSide b lm (by omega) d a ha).mpr (by omega)
  rw [show n+u+u+u-a=n+u+u-a+u by omega] at f
  exact b.law.push _ p f

theorem Mesh.enclose {P R : Int → Prop} (h : Mesh 3 P) (sub : ∀ i, P i → R i)
    (f : ∀ i j, R i → R j → i<j → j≤i+3 → R (i+1)) :
    ∀ i j k, P i → P j → i≤k → k≤j → R k := by
  suffices ∀ d : Nat, ∀ i j k, P i → P j → i≤k → k≤j → j-i≤d → R k from
    fun i j k a b l r => this (j-i).toNat i j k a b l r (by omega)
  intro d
  induction d with
  | zero =>
    intro i j k a _ l r e
    rw [show k=i by omega]
    exact sub i a
  | succ d ih =>
    intro i j k a y l r e
    by_cases eq : k=i
    · rw [eq];exact sub i a
    obtain ⟨z,t,c,g,p⟩ := h i j a y (by omega)
    by_cases z1 : z≤k
    · exact ih z j k t y z1 r (by omega)
    have v1 := f i z (sub i a) (sub z t) c p
    by_cases eq1 : k=i+1
    · rwa [eq1]
    rw [show k=i+1+1 by omega]
    exact f _ z v1 (sub z t) (by omega) (by omega)

theorem Pair.solid (b : Pair o q u v w) (h : Mesh 3 (Live o u v w)) :
    Solid (Live o u v w) :=
  h.enclose (fun _ a => a) (fun _ _ x y => x.stepThree y b)

end Wedge.Lift
