import Std

namespace Wedge

structure Param where
  x : Nat
  y : Nat
  k : Nat
  r : Nat
  P : Nat
  hx : 0 < x
  hy : x < y
  hk : 2 ≤ k
  hr : r ≤ x
  eq : P = k * (x + y) + r

namespace Param
variable (w : Param)

def W := w.x + w.y
def L := w.k * w.W
def H := 3*w.P + w.y - w.x
def a := w.P - w.x
def b := 2*w.P - w.x
def c := 2*w.P + w.y
def qG := if w.r = 0 then (w.k-1)*w.H + w.W else w.k*w.H + 2*w.P - w.x + w.r
def qO := if w.r = 0 then (w.k-1)*w.H + w.W - w.a else w.k*w.H - w.P + w.x + w.r
def moves (d : Nat) : Prop := d = w.a ∨ d = w.b ∨ d = w.c

theorem size : 2*w.W ≤ w.L ∧ w.P = w.L + w.r ∧ w.W = w.x+w.y ∧
    w.H+w.x = 3*w.P+w.y := by
  have h := Nat.mul_le_mul_right w.W w.hk
  exact ⟨h,w.eq,rfl,by unfold H; have := w.hy; omega⟩

def gap := w.x - w.r
def U (t : Nat) := if t % w.W < w.x then 1 else 0
def V (t : Nat) := if (t-w.x) % w.W < w.x then 0 else 1
def Z (t : Nat) := if (t-w.y) % w.W < w.x then 0 else
  if (t-w.y) % w.W < 2*w.x then 1 else 2

def endA (t : Nat) := if t < w.gap then 1 else if t < w.x then 2 else w.U t
def endB (t : Nat) := if t < w.gap - (w.y-w.x) then 1 else if t < w.x then 2 else w.V t
def endC (t : Nat) := if t < w.gap then 1 else if t < w.y then
  (if t < w.gap+w.x then 2 else 3) else w.Z t

def block (A B C : Nat → Nat) (i : Nat) :=
  if i < w.P then A (w.P-1-i) else
  if i < 2*w.P then B (2*w.P-1-i) else C (w.H-1-i)

def tail (n : Nat) := w.block w.endA w.endB w.endC (n % w.H)

end Param
end Wedge
