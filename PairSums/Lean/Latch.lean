import Span
namespace Wedge.Lift
open Necklace
variable {o : Nat → Prop} {u v w t n : Nat} {i : Int}

theorem Board.force (b : Board o u v w) (l : u+v≤n) (r : u+w≤n)
    (x : o (n-(u+v))) (y : o (n-(u+w))) : o n := by
  have z := b.law.rot.push _ x
  have f := b.law.push _ x
  have g := b.law.push _ y
  rw [show n-(u+v)+v=n-u by omega] at z
  rw [show n-(u+v)+u=n-v by omega] at f
  rw [show n-(u+w)+u=n-w by omega] at g
  exact Classical.byContradiction fun h => by have := (b.law _).mp h;grind only

def Row (o : Nat → Prop) (u v w t : Nat) (r : Int) :=
  ∀ n : Nat, t≤n+(u+w) → n<t → (D u v w:Int) ∣ (n:Int)-r → o n

theorem Row.forever {r : Int} (h : Row o u v w t r) (b : Board o u v w)
    (s : v≤w) (l : u+w≤t) (k : t≤n+(u+w)) (e : (D u v w:Int) ∣ (n:Int)-r) : o n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases y : n<t
    · exact h n k y e
    have p := b.pu
    have aux (d : Nat) (a : d≤w) (c : D u v w ∣ u+d) : o (n-(u+d)) := by
      apply ih _ (by omega) (by omega)
      have z := Int.dvd_sub e (Int.ofNat_dvd.mpr c)
      rwa [show (n:Int)-r-↑(u+d)=↑(n-(u+d))-r by omega] at z
    exact b.force (by omega) (by omega) (aux v s (Nat.gcd_dvd_left _ _))
      (aux w (by omega) (Nat.gcd_dvd_right _ _))

def Seal (o : Nat → Prop) (u v w t : Nat) (i : Int) :=
  ∃ j : Int, i-1≤j ∧ j≤i+1 ∧ ∃ h : Nat, h≤1 ∧ (j+h)%2=1 ∧
    Row o u v w t (j*u-h)

theorem X.side (x : X o u v w i n) (b : Board o u v w) (p : 0<n)
    (h : Nat) (l : h≤1) : o (n-h) ↔ (i+h)%2=0 := by
  have e := x.sign b
  have y := x.changed b
  unfold jump old at y
  rw [and_iff_right p] at y
  rcases (show h=0 ∨ h=1 by omega) with rfl|rfl
  · simpa using e
  grind only

theorem Seal.block (z : Seal o u v w t i) (b : Board o u v w)
    (s : v≤w) (l : u+w≤t) (k : t≤n) (x : X o u v w i n) : False := by
  obtain ⟨j,a,c,h,d,e,r⟩ := z
  have p := b.pu
  have f := b.pw
  have g := x.side b (by omega) h d
  have y := x.phase
  rcases (show j=i ∨ j=i-1 ∨ j=i+1 by omega) with rfl|rfl|rfl
  · have m := r.forever b s l (n:=n-h) (by omega)
      (by rw [show (↑(n-h):Int)-(j*u-h)=n-j*(u:Int) by omega];exact y)
    have := g.mp m
    omega
  · have m := r.forever b s l (n:=n-h-u) (by omega)
      (by rw [Int.sub_mul,Int.one_mul,show (↑(n-h-u):Int)-(i*u-u-h)=n-i*(u:Int) by omega];exact y)
    have q := b.law.push _ m
    rw [show n-h-u+u=n-h by omega] at q
    exact q (g.mpr (by omega))
  · have m := r.forever b s l (n:=n-h+u) (by omega)
      (by rw [Int.add_mul,Int.one_mul,show (↑(n-h+u):Int)-(i*u+u-h)=n-i*(u:Int) by omega];exact y)
    exact b.law.push _ (g.mpr (by omega)) m

def Fence (o : Nat → Prop) (u v w t : Nat) (L H : Int) :=
  u+w≤t ∧ v≤w ∧ Seal o u v w t (L-1) ∧ Seal o u v w t (H+1) ∧
    ∀ m, t≤m+max u w → m<t → ∀ j, X o u v w j m → L≤j ∧ j≤H

theorem Fence.hold {L H : Int} (z : Fence o u v w t L H) (b : Board o u v w) :
    Band o u v w (t-max u w) L H := by
  obtain ⟨l,s,a,c,d⟩ := z
  intro n k i x
  induction x with
  | root => exact d 0 (by omega) (by have := b.pu;omega) _ .root
  | @step n r j e y g h ih =>
    by_cases m : n+r<t
    · exact d _ (by omega) m _ (X.step y g h)
    have p : t-max u w≤n := by unfold Edge at g;omega
    have v1 := ih p
    have x1 := X.step y g h
    have e1 : j+e≠L-1 := by
      intro eq
      rw [eq] at x1
      exact a.block b s l (by omega) x1
    have e2 : j+e≠H+1 := by
      intro eq
      rw [eq] at x1
      exact c.block b s l (by omega) x1
    unfold Edge at g
    omega

end Wedge.Lift
