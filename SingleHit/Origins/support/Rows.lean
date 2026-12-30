import Data

namespace Wedge

structure Row where
  A : Nat → Nat
  B : Nat → Nat
  C : Nat → Nat

def voidRow : Row := ⟨fun _ => 4, fun _ => 4, fun _ => 4⟩

def mex3 (v u₁ u₂ u₃ : Nat) : Prop :=
  (v ≠ u₁ ∧ v ≠ u₂ ∧ v ≠ u₃) ∧ ∀ z, z < v → z = u₁ ∨ z = u₂ ∨ z = u₃

namespace Param
variable (w : Param)

def growA (m t : Nat) := if t < w.x then 1 else if t < m then w.U t else
  if t < m+w.x then 2 else 0
def growB (m t : Nat) := if t < w.x then 2 else if t < m+2*w.x then w.V t else 1
def growC (m t : Nat) := if t < w.y then 3 else if t < w.y+m then w.Z t else
  if t < w.y+m+w.x then 3 else if t < w.y+m+2*w.x then 1 else 2

def seamC (t : Nat) := if t < w.gap then 2 else w.growC (w.L-w.W) t
def flashA (t : Nat) := if t < w.gap then 3 else w.growA w.L t
def flashB (t : Nat) := if t < w.gap then 3 else if t < w.x then
  (if t+w.r < 3*w.x then 1 else 2) else w.V t
def flashC (t : Nat) := if t < w.y then
  (if t < w.gap then 2 else if t+w.r < w.W then 3 else
    if t+w.r < w.W+w.x then 1 else if t+w.r < w.W+2*w.x then 2 else 3)
  else w.Z t

def grow (m : Nat) : Row := ⟨w.growA m, w.growB m, w.growC m⟩
def seam : Row := ⟨w.growA (w.L-w.W), w.growB (w.L-w.W), w.seamC⟩
def flash : Row := ⟨w.flashA, w.flashB, w.flashC⟩

def row (j : Nat) : Row :=
  if j+1 < w.k then w.grow (j*w.W) else if j < w.k then w.seam else w.flash

def word (n : Nat) :=
  let R := w.row (n/w.H)
  w.block R.A R.B R.C (n%w.H)

def ruleA (D E : Row) : Prop :=
  (∀ t, t < w.x → mex3 (E.A t) (E.A (t+w.P-w.x)) (D.C (t+w.P-w.x)) (D.B (t+w.x))) ∧
  (∀ t, w.x ≤ t → t < w.y → mex3 (E.A t) (D.C (t-w.x)) (D.C (t+w.P-w.x)) (D.B (t+w.x))) ∧
  (∀ t, w.y ≤ t → t < w.P-w.x → mex3 (E.A t) (D.C (t-w.x)) (D.B (t-w.y)) (D.B (t+w.x))) ∧
  (∀ t, w.P-w.x ≤ t → t < w.P → mex3 (E.A t) (D.C (t-w.x)) (D.B (t-w.y)) (D.A (t+w.x-w.P)))

def ruleB (D E : Row) : Prop :=
  (∀ t, t < w.x → mex3 (E.B t) (E.B (t+w.P-w.x)) (E.A (t+w.P-w.x)) (D.C (t+w.y))) ∧
  (∀ t, w.x ≤ t → t < w.P-w.x → mex3 (E.B t) (E.A (t-w.x)) (D.C (t-w.x)) (D.C (t+w.y))) ∧
  (∀ t, w.P-w.x ≤ t → t < w.P → mex3 (E.B t) (E.A (t-w.x)) (D.C (t-w.x)) (D.B (t+w.x-w.P)))

def ruleC (D E : Row) : Prop :=
  (∀ t, t < w.y → mex3 (E.C t) (E.C (t+w.P-w.x)) (E.B (t+w.P-w.y)) (E.A (t+w.x))) ∧
  (∀ t, w.y ≤ t → t < w.P-w.x → mex3 (E.C t) (E.B (t-w.y)) (E.A (t-w.y)) (E.A (t+w.x))) ∧
  (∀ t, w.P-w.x ≤ t → t < w.P+w.y-w.x → mex3 (E.C t) (E.B (t-w.y)) (E.A (t-w.y)) (D.C (t+w.x-w.P)))

def valid (D E : Row) := w.ruleA D E ∧ w.ruleB D E ∧ w.ruleC D E

end Param
end Wedge
