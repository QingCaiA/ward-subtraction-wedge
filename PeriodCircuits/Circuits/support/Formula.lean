import Transfer
import First
import Moving
import Contact
import Burst

namespace Wedge.Param

variable (w : Param)

def previous : Nat → Row
  | 0 => voidRow
  | j+1 => w.row j

theorem transitions (j : Nat) (hj : j ≤ w.k) : w.valid (w.previous j) (w.row j) := by
  have hk := w.hk
  cases j with
  | zero =>
    rw [previous, row, ite_eq_left (by omega), Nat.zero_mul]
    exact ⟨w.firstA,w.firstB,w.firstC⟩
  | succ j =>
    rw [previous]
    by_cases h : j+2 < w.k
    · have hd := Nat.dvd_mul_left w.W j
      have hb : j*w.W + 3*w.W ≤ w.L := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right w.W (by omega)
      unfold row
      rw [ite_eq_left (by omega : j+1 < w.k), ite_eq_left h, Nat.succ_mul]
      exact ⟨w.movingA _ hd hb,w.movingB _ hd hb,w.movingC _ hd hb⟩
    by_cases g : j+1 < w.k
    · have he : w.L-2*w.W = j*w.W := by
        unfold L
        rw [show w.k = j+2 by omega, Nat.add_mul, Nat.add_sub_cancel]
      unfold row
      rw [ite_eq_left g, ite_eq_right h, ite_eq_left g, ← he]
      exact ⟨w.contactA,w.contactB,w.contactC⟩
    have ha : w.row j = w.seam := by unfold row; grind only
    have hb : w.row (j+1) = w.flash := by unfold row; grind only
    rw [ha,hb]
    exact ⟨w.burstA,w.burstB,w.burstC⟩

theorem read_word (j i : Nat) (hi : i < w.H) : w.word (j*w.H+i) = w.readRow (w.row j) i := by
  have hp : 0 < w.H := by omega
  unfold word
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi,
    Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add]
  rfl

theorem fetch_word (j i d : Nat) (hi : i < w.H) (hd : d ≤ w.H) :
    w.get (j*w.H+i) d = w.fetch (w.previous j) (w.row j) i d := by
  unfold get fetch
  by_cases h : d ≤ i
  · rw [ite_eq_left (by omega), ite_eq_left h, Nat.add_sub_assoc h, w.read_word _ _ (by omega)]
  rw [ite_eq_right h]
  cases j with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add,ite_eq_right h,previous]
    unfold readRow block voidRow
    simp
  | succ j =>
    rw [Nat.succ_mul,ite_eq_left (by omega),previous,
      show j*w.H+w.H+i-d = j*w.H+(w.H+i-d) by omega, w.read_word _ _ (by omega)]

theorem formula (n : Nat) (hn : n < (w.k+1)*w.H) : nim w.a w.b w.c n = w.word n := by
  have H := w.geometry
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hi := Nat.mod_lt n (show 0 < w.H by omega)
    have hj : n/w.H ≤ w.k := by
      have := (Nat.div_lt_iff_lt_mul (show 0 < w.H by omega)).mpr hn
      omega
    have e := w.local_mex _ _ (w.transitions (n/w.H) hj) (n%w.H) hi
    rw [← w.read_word _ _ hi, ← w.fetch_word _ _ _ hi (by omega),
      ← w.fetch_word _ _ _ hi (by omega), ← w.fetch_word _ _ _ hi (by omega),
      show n/w.H*w.H+n%w.H = n by rw [Nat.mul_comm, Nat.div_add_mod]] at e
    have aux : ∀ d, 0 < d →
        (if 0 < d ∧ d ≤ n then nim w.a w.b w.c (n-d) else 4) = w.get n d := by
      intro d hd
      unfold get
      by_cases hdn : d ≤ n
      · rw [ite_eq_left ⟨hd,hdn⟩, ite_eq_left hdn, ih _ (by omega) (by omega)]
      · simp [hdn]
    rw [nim, aux _ (by omega), aux _ (by omega), aux _ (by omega)]
    exact mex_unique (missing_spec _ _ _).1 e

theorem last (i : Nat) (hi : i < w.H) :
    nim w.a w.b w.c (w.k*w.H+i) = w.readRow w.flash i := by
  rw [w.formula _ (by rw [Nat.succ_mul]; omega), w.read_word _ _ hi]
  simp only [row, Nat.lt_irrefl, Nat.not_succ_lt_self, ↓reduceIte]

end Wedge.Param
