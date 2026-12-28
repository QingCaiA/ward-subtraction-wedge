import Finite
import Input

namespace Wedge

theorem Period.mul {α : Sort _} {f : Nat → α} {q p : Nat} (per : Period f q p)
    (t : Nat) : Period f q (t*p) := by
  induction t with
  | zero => intro i _; simp
  | succ t ih =>
    intro i hi
    rw [Nat.succ_mul,← Nat.add_assoc,per _ (by omega),ih _ hi]

theorem Period.earlier {α : Sort _} {f : Nat → α} {s q p d : Nat}
    (per : Period f q p) (hp : 0 < p) (other : Period f s d) : Period f q d := by
  intro n hn
  have := Nat.mul_le_mul_left s hp
  rw [← per.mul s (n+d) (by omega),← per.mul s n hn,show n+d+s*p=n+s*p+d by omega,
    other _ (by omega)]

theorem Period.lossOf {a b c q p : Nat} (per : Period (nim a b c) q p) :
    Period (loss a b c) q p := by
  intro n hn
  unfold loss
  rw [per n hn]

end Wedge
