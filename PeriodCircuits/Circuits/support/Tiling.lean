import PrefixCost
namespace Wedge.Tiling
open Ledger PrefixCost
variable {o : Nat → Prop} {p q u v w d n : Nat}

/-- At a hit the tail admits a pointwise partition into four types. -/
theorem tile (a : Triangle o q u v w) (per : Period o q (u+v)) (l : q ≤ n) :
    F o (n+w) + F o (n+(u+w)) + cross o (u+w) v n + cross o (v+w) u (n+u) = 1 := by
  have eu := a.te
  have ev := a.td
  have r : o (n+v) → (o (n+w) ↔ ¬o (n+(u+w))) := by
    intro h
    have x := a.swap.along h
    rwa [show n+v+(u+w)=n+w+(u+v) by omega,per _ (by omega),
      show n+v+(u+w-v)=n+(u+w) by omega] at x
  have y := a.law.right n (a.back _ l)
  have k := a.law.push (n+w)
  rw [show n+w+u=n+(u+w) by omega] at k
  have b := a.swap.law.rot.splitPair n
  have c := a.law.rot.splitPair (n+u)
  rw [show n+u+(v+w)=n+w+(u+v) by omega,per _ (by omega)] at c
  unfold F cross bit
  rw [show n+u+(v+w)=n+w+(u+v) by omega]
  have b1 := a.law.rot.rot.push (n+u)
  rw [Nat.add_assoc] at b1
  grind -ring only

theorem rotated {f : Nat → Nat} (s : Period f q p) (d : Nat) :
    total (fun i => f (i+d)) q p = total f q p := by
  have e (n : Nat) : total (fun i => f (i+d)) q n = total f (q+d) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [add,add,ih,show q+n+d=q+d+n by omega]
  exact (e p).trans (rotate s d)

/-- No minimality of the hit sum, coprimality or uniqueness of the hit is required. -/
theorem mass (s : Stage o p q) (a : Triangle o q u v w) (hit : p ∣ u+v)
    (pos : 0 < u+v) :
    2*Z o p q + M o p q (u+w) v + M o p q (v+w) u = p := by
  have t := (s.2 _ _ pos).mpr ⟨hit,Nat.le_refl q⟩
  have h := constSum (k:=p) (f:=fun i => F o (i+w) + F o (i+(u+w)) +
    cross o (u+w) v i + cross o (v+w) u (i+u)) (fun _ l => tile a t l)
  rw [countSum,countSum,countSum,rotated (indicator s),rotated (indicator s),
    rotated (markPeriod s a.td)] at h
  unfold Z M
  omega
end Wedge.Tiling
