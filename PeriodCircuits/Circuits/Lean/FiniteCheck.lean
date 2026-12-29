import CensusRule
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

open Stretch Masks

def noSmaller (s : Seed) (n : Nat) : Bool :=
  Nat.rec true (fun i f => f && decide (win s.x s.q s.c ≠ win s.x (s.q+(i+1)) s.c)) n

theorem seedExact (s : Seed) (h : region s.a s.b s.c) (e : s.valid=true)
    (sm : noSmaller s (s.p-1)=true) : Exact s.a s.b s.c s.p s.q s.Q := by
  have b := s.certify e
  apply exactFrom h b.pos b.out b.sg
  intro d dp per
  apply Nat.le_of_not_gt
  intro lt
  have z (n : Nat) (l : d≤n) (x : noSmaller s n=true) :
      win s.x s.q s.c≠win s.x (s.q+d) s.c := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (noSmaller s n && decide (win s.x s.q s.c≠win s.x (s.q+(n+1)) s.c))=true at x
      rw [Bool.and_eq_true,decide_eq_true_eq] at x
      by_cases y : d=n+1
      · rw [y];exact x.2
      exact ih (by omega) x.1
  apply z _ (by omega) sm
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases k : i<s.c
  · rw [read _ _ _ _ k,read _ _ _ _ k,show s.q+d+i=s.q+i+d by omega]
    have y := per (s.q+i) (by omega)
    unfold loss at y
    have := b.time
    rw [← b.code _ (by unfold Seed.stop;omega),← b.code (s.q+i) (by unfold Seed.stop;omega)] at y
    unfold Seed.val at y
    grind only
  simp [win,k]

def readCount (s : Seed) (D x : Nat) :=
  total (fun i => if s.val i=0 ∧ s.val (i+D-x)=0 then 1 else 0) s.q s.p

theorem readM (s : Seed) (b : s.Base) (D x : Nat)
    (hi : D≤2*s.c) (lo : x≤D) :
    M (loss s.a s.b s.c) s.p s.q D x = readCount s D x := by
  unfold M readCount
  generalize hs : s.p=k
  have := b.time
  suffices ∀ l, l≤s.p → total (cross (loss s.a s.b s.c) D x) s.q l =
      total (fun i => if s.val i=0 ∧ s.val (i+D-x)=0 then 1 else 0) s.q l by
    exact this k (by omega)
  intro l j
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [add,add,ih (by omega)]
    unfold cross loss bit
    rw [b.code _ (by unfold Seed.stop;omega),b.code _ (by unfold Seed.stop;omega)]
    grind -ring only
end Wedge.Circuit
