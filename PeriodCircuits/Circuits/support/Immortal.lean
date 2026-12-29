import Latch
namespace Wedge.Lift
open Necklace

structure Pair (o : Nat → Prop) (q u v w : Nat)  : Prop extends Board o u v w where
  tri : Triangle o q u v w
  ab : Period o q (u+v)
  ac : Period o q (u+w)
  vw : v≤w

variable {o : Nat → Prop} {u v w q n m : Nat} {i j : Int}

theorem Pair.returnJump (b : Pair o q u v w) (l : q+1≤n) (h : jump o n) :
    jump o (n+u) ∨ (jump o (n+v) ∧ jump o (n+w)) := by
  have alt (d : Nat) (p : Period o q (u+d)) (y : ¬jump o (n+d)) : jump o (n+u) := by
    have g : Enter o u (n+d) :=
      ⟨y,by rw [show n+d+u=n+(u+d) by omega,jumpPer p _ l];exact h⟩
    have r := nextJump b.tri b.ab b.ac (by omega) g
    rwa [show n+d+u+u=n+u+(u+d) by omega,jumpPer p _ (by omega)] at r
  by_cases a : jump o (n+u)
  · exact .inl a
  exact .inr ⟨Classical.byContradiction (fun y => a (alt v b.ab y)),
    Classical.byContradiction (fun y => a (alt w b.ac y))⟩

theorem X.repeatBoth (x : X o u v w i n) (b : Pair o q u v w) (l : q+1≤n) :
    X o u v w i (n+(u+v)) ∧ X o u v w i (n+(u+w)) := by
  have y := x.changed b.toBoard
  have aux (d : Nat) (r : d=v ∨ d=w) (p : Period o q (u+d)) :
      X o u v w i (n+(u+d)) := by
    have k : jump o (n+(u+d)) := by rw [jumpPer p _ l];exact y
    have one : Edge u v w u 1 := .inl ⟨rfl,rfl⟩
    have two : Edge u v w d (-1) := .inr ⟨r,rfl⟩
    rcases b.returnJump l y with t|⟨t,h⟩
    · rw [← Nat.add_assoc] at k ⊢
      have r1 := X.step (x.step one t) two k
      rwa [show i+1+ -1=i by omega] at r1
    have g : jump o (n+d) := by rcases r with rfl|rfl <;> assumption
    rw [show n+(u+d)=n+d+u by omega] at k ⊢
    have r1 := X.step (x.step two g) one k
    rwa [show i+ -1+1=i by omega] at r1
  exact ⟨aux v (.inl rfl) b.ab,aux w (.inr rfl) b.ac⟩

theorem X.forward (x : X o u v w i n) (b : Pair o q u v w) (l : q+1≤n) (s t : Nat) :
    X o u v w i (n+s*(u+v)+t*(u+w)) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    induction s with
    | zero => simpa using x
    | succ s ih => rw [Nat.succ_mul,← Nat.add_assoc];exact (ih.repeatBoth b (by omega)).1
  | succ t ih => rw [Nat.succ_mul,← Nat.add_assoc];exact (ih.repeatBoth b (by omega)).2

theorem X.live (x : X o u v w i n) (b : Pair o q u v w) (l : q+1≤n) :
    Live o u v w i := by
  intro k
  have := Nat.le_mul_of_pos_right k (show 0<u+v by have := b.pu;omega)
  exact ⟨_,by omega,x.forward b l k 0⟩

theorem Pair.per (b : Pair o q u v w) : Period o q (D u v w) := b.ab.euclid b.ac

def Occupied (o : Nat → Prop) (q u v w : Nat) (i : Int) :=
  ∃ m, q+1≤m ∧ jump o m ∧ (D u v w:Int) ∣ (m:Int)-i*u

theorem Live.occupied (y : Live o u v w i) (b : Pair o q u v w) : Occupied o q u v w i := by
  obtain ⟨m,h,x⟩ := y (q+1)
  exact ⟨m,h,x.changed b.toBoard,x.phase⟩

theorem Occupied.all (y : Occupied o q u v w i) (b : Pair o q u v w)
    (l : q+1≤n) (e : (D u v w:Int) ∣ (n:Int)-i*u) : jump o n := by
  obtain ⟨m,k,h,d⟩ := y
  have r := Int.dvd_sub e d
  rw [show (n:Int)-i*u-(m-i*u)=n-m by omega] at r
  rwa [periodEq (jumpPer b.per) l k r]

theorem X.descend (x : X o u v w i n) (b : Pair o q u v w) (l : q+1≤n)
    (y : Occupied o q u v w (i-1)) :
    X o u v w (i-1) (n+v) ∧ X o u v w (i-1) (n+w) := by
  have aux (d : Nat) (r : d=v ∨ d=w) (c : D u v w ∣ u+d) : X o u v w (i-1) (n+d) := by
    have s := Int.dvd_add x.phase (Int.ofNat_dvd.mpr c)
    rw [Int.natCast_add,show (n:Int)-i*u+(u+d)=↑(n+d)-(i-1)*(u:Int) by
      rw [Int.sub_mul,Int.one_mul];omega] at s
    exact X.step x (e:= -1) (.inr ⟨r,rfl⟩) (y.all b (by omega) s)
  exact ⟨aux v (.inl rfl) (Nat.gcd_dvd_left _ _),aux w (.inr rfl) (Nat.gcd_dvd_right _ _)⟩

theorem X.dichotomy (x : X o u v w i n) (b : Pair o q u v w) (l : q+1≤n) :
    (X o u v w (i-1) (n+v) ∧ X o u v w (i-1) (n+w) ∧ Live o u v w (i-1)) ∨
    ((∀ m, X o u v w (i-1) m → m≤q) ∧ X o u v w (i+1) (n+u)) := by
  by_cases z : Occupied o q u v w (i-1)
  · have ⟨a,c⟩ := x.descend b l z
    exact .inl ⟨a,c,a.live b (by omega)⟩
  have no (m : Nat) (j : X o u v w (i-1) m) : m≤q :=
    Nat.le_of_not_gt fun h => z ((j.live b h).occupied b)
  right
  refine ⟨no,X.step x (.inl ⟨rfl,rfl⟩) ?_⟩
  rcases b.returnJump l (x.changed b.toBoard) with y|⟨y,_⟩
  · exact y
  have := no _ (x.step (e:= -1) (.inr ⟨.inl rfl,rfl⟩) y)
  omega

end Wedge.Lift
