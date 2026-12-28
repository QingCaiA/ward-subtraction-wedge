import Periods
namespace Wedge

structure Play where
  a : Nat
  b : Nat
  c : Nat
  ha : 0 < a
  hb : a < b
  hc : b < c

namespace Play
variable (w : Play)

noncomputable def G (n : Int) :=
  if n < 0 then 4 else nim w.a w.b w.c n.toNat

theorem natG (n : Nat) : w.G n = nim w.a w.b w.c n := by simp [G];omega

theorem legal {n : Int} (h : w.G n ≠ 4) : 0 ≤ n := by
  unfold G at h
  split at h <;> omega

theorem bound {n : Int} (h : 0 ≤ n) : w.G n ≤ 3 := by
  unfold G
  rw [ite_eq_right (by omega)]
  exact (normalSG _ _ _ _).1

theorem recG {n : Int} (h : 0 ≤ n) :
    w.G n = missing (w.G (n-w.a)) (w.G (n-w.b)) (w.G (n-w.c)) := by
  have aux (d : Nat) (hd : 0 < d) :
      w.G (n-d) = if 0 < d ∧ d ≤ n.toNat then nim w.a w.b w.c (n.toNat-d) else 4 := by
    unfold G
    split
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega),show (n-d).toNat=n.toNat-d by omega]
  have := w.ha
  have := w.hb
  have := w.hc
  rw [aux _ (by omega),aux _ (by omega),aux _ (by omega)]
  unfold G
  rw [ite_eq_right (by omega),nim]

theorem spec {n : Int} (h : 0 ≤ n) :
    mex3 (w.G n) (w.G (n-w.a)) (w.G (n-w.b)) (w.G (n-w.c)) := by
  rw [w.recG h]
  exact (missing_spec _ _ _).1

theorem pair (n : Int) : w.G n = 1 ↔ w.G (n-w.a) = 0 := by
  have := w.ha
  by_cases e : n < w.a
  · have b : w.G (n-w.a)=4 := by unfold G; rw [ite_eq_left (by omega)]
    rw [b]
    by_cases z : n < 0
    · unfold G; rw [ite_eq_left z];omega
    have h := w.spec (show 0 ≤ n by omega)
    have u : w.G (n-w.b) = 4 := by unfold G; have := w.hb;rw [ite_eq_left (by omega)]
    have v : w.G (n-w.c) = 4 := by unfold G; have := w.hb;have := w.hc;rw [ite_eq_left (by omega)]
    have := h.2 0
    omega
  have q := pairing w.ha w.hb w.hc (n-w.a).toNat
  rw [← w.natG,← w.natG,show (↑((n-w.a).toNat+w.a) : Int)=n by omega,
    show (↑((n-w.a).toNat) : Int)=n-w.a by omega] at q
  exact q

theorem lose {n : Int} (h : 0 ≤ n) :
    w.G n = 0 ↔ w.G (n-w.a) ≠ 0 ∧ w.G (n-w.b) ≠ 0 ∧ w.G (n-w.c) ≠ 0 := by
  have e := w.spec h
  have := e.1
  have := e.2 0
  omega

theorem bans (n : Int) (z : w.G n = 0) :
    w.G (n+w.a) ≠ 0 ∧ w.G (n+w.b) ≠ 0 ∧ w.G (n+w.c) ≠ 0 := by
  have := w.legal (by omega : w.G n ≠ 4)
  have p := w.lose (show 0 ≤ n+w.a by omega)
  have q := w.lose (show 0 ≤ n+w.b by omega)
  have r := w.lose (show 0 ≤ n+w.c by omega)
  rw [Int.add_sub_cancel] at p q r
  grind only

end Play
end Wedge
