import SeedData
namespace Wedge.Stretch
open Lift

structure Riser where
  h : Nat
  B : Nat
  a : Nat
  b : Nat
  c : Nat

namespace Riser
variable (r : Riser) (s : Seed)

def atN (n : Nat) := (n*r.h+r.B)/s.p

def OK (n : Nat) : Bool := decide (
  r.atN s (n+s.a)=r.atN s n+r.a ∧ r.atN s (n+s.b)=r.atN s n+r.b ∧
  r.atN s (n+s.c)=r.atN s n+r.c)

def pass (n : Nat) : Bool :=
  if n=0 ∨ s.val n≠s.val (n-1) then r.OK s n else true

def check : Bool :=
  decide (r.B<s.p ∧ ∀ n : Fin (s.Q+s.p+1), r.pass s n.val=true)

theorem per (p : 0<s.p) (n : Nat) : r.atN s (n+s.p)=r.atN s n+r.h := by
  unfold atN
  rw [Nat.add_mul, Nat.add_right_comm, Nat.add_mul_div_left _ _ p]

theorem mono (i j : Nat) (l : i≤j) : r.atN s i≤r.atN s j :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)

theorem fit (b : s.Base) (u : r.check s=true) (n : Nat)
    (x : Changes (nim s.a s.b s.c) n) : r.OK s n=true := by
  unfold check at u
  rw [decide_eq_true_eq] at u
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases k : n<s.Q+s.p+1
    · have g := u.2 ⟨n,k⟩
      change r.pass s n=true at g
      unfold pass at g
      unfold Changes at x
      rwa [b.code _ (by unfold Seed.stop;omega),b.code _ (by unfold Seed.stop;omega),ite_eq_left x] at g
    have hp := b.pos
    let m := n-s.p
    have l : s.Q<m := by unfold m;omega
    have H : n=m+s.p := by unfold m;omega
    have j := b.sg.1
    have v : Changes (nim s.a s.b s.c) m := by
      unfold Changes at x ⊢
      rw [H,show m+s.p-1=m-1+s.p by omega,j _ (by omega),j _ (by omega)] at x
      exact .inr (x.resolve_left (by omega))
    have z := ih m (by omega) v
    simp only [OK,decide_eq_true_eq] at z ⊢
    rw [H,show m+s.p+s.a=m+s.a+s.p by omega,show m+s.p+s.b=m+s.b+s.p by omega,
      show m+s.p+s.c=m+s.c+s.p by omega,r.per s hp,r.per s hp,r.per s hp,r.per s hp]
    omega

end Riser

def resize (s : Seed) (u v : Riser) (x y z n : Nat) :=
  n*x+u.atN s n*y+v.atN s n*z

def lin (a b c x y z : Nat) := a*x+b*y+c*z

structure Expansion (s : Seed) (f : Nat → Nat) (a b c p : Nat) : Prop where
  map : ScaleMap f
  addP : ∀ n, f (n+s.p)=f n+p
  A : Fits (nim s.a s.b s.c) f s.a a
  B : Fits (nim s.a s.b s.c) f s.b b
  C : Fits (nim s.a s.b s.c) f s.c c

theorem expand {s : Seed} {u v : Riser} {x : Nat} (base : s.Base) (a : u.check s=true)
    (b : v.check s=true) (px : 0<x) (y z : Nat) :
    Expansion s (resize s u v x y z) (lin s.a u.a v.a x y z) (lin s.b u.b v.b x y z)
      (lin s.c u.c v.c x y z) (lin s.p u.h v.h x y z) := by
  have e (n d A B : Nat) (h : u.atN s (n+d)=u.atN s n+A)
      (k : v.atN s (n+d)=v.atN s n+B) :
      resize s u v x y z (n+d)=resize s u v x y z n+lin d A B x y z := by
    unfold resize lin
    rw [h,k,Nat.add_mul,Nat.add_mul,Nat.add_mul];omega
  refine ⟨⟨?_,?_⟩,fun n => e _ _ _ _ (u.per s base.pos n) (v.per s base.pos n),?_,?_,?_⟩
  · have t : u.B<s.p := (of_decide_eq_true a).1
    have t' : v.B<s.p := (of_decide_eq_true b).1
    simp [resize,Riser.atN,Nat.div_eq_of_lt t,Nat.div_eq_of_lt t']
  · intro i j k
    have := Nat.mul_lt_mul_of_pos_right k px
    have := Nat.mul_le_mul_right y (u.mono s i j (Nat.le_of_lt k))
    have := Nat.mul_le_mul_right z (v.mono s i j (Nat.le_of_lt k))
    unfold resize
    omega
  · intro n k
    exact e _ _ _ _ (of_decide_eq_true (u.fit s base a n k)).1 (of_decide_eq_true (v.fit s base b n k)).1
  · intro n k
    exact e _ _ _ _ (of_decide_eq_true (u.fit s base a n k)).2.1 (of_decide_eq_true (v.fit s base b n k)).2.1
  intro n k
  exact e _ _ _ _ (of_decide_eq_true (u.fit s base a n k)).2.2 (of_decide_eq_true (v.fit s base b n k)).2.2

end Wedge.Stretch
