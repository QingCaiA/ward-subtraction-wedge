import Data

namespace Wedge.Param

/- The repeating outcomes have a distinguished cyclic position.  We use
   just four observations (on either side of that position) to find it. -/

private theorem mod_inc {u v h : Nat} (e : u%h + v < h) :
    (u+v)%h = u%h+v := by
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt e]

private theorem mod_dec {u v h : Nat} (e : v ≤ u%h) (hh : 0 < h) :
    (u-v)%h = u%h-v := by
  have t := Nat.mod_lt u hh
  have eq : u-v = h*(u/h)+(u%h-v) := by
    have := Nat.mod_add_div u h
    omega
  rw [eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : u%h-v < h)]

variable (w : Param)

private theorem before_L {v : Nat} (hv : 0 < v) (hv' : v ≤ w.W) :
    (w.L-v)%w.W = w.W-v := by
  have hk := w.hk
  have hw := w.size
  have eq : w.L-v = (w.k-1)*w.W+(w.W-v) := by
    rw [Nat.sub_mul, Nat.one_mul]
    change w.L-v = w.L-w.W+(w.W-v)
    omega
  rw [eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : w.W-v < w.W)]

private theorem a_zero (t : Nat) : w.endA t = 0 ↔ w.x ≤ t%w.W := by
  have := Nat.mod_le t w.W
  unfold endA U gap
  grind

private theorem b_zero (t : Nat) :
    w.endB t = 0 ↔ w.x ≤ t ∧ (t-w.x)%w.W < w.x := by
  unfold endB V gap
  grind

private theorem c_zero (t : Nat) :
    w.endC t = 0 ↔ w.y ≤ t ∧ (t-w.y)%w.W < w.x := by
  have := w.hy
  unfold endC Z gap
  grind

private theorem other_rows {t b : Nat} (hb : 0 < b)
    (hz : b ≤ t ∧ (t-b)%w.W < w.x)
    (hz' : b ≤ t-w.x ∧ (t-w.x-b)%w.W < w.x) : False := by
  have h := w.size
  have hy := w.hy
  have e : (t-b)%w.W = (t-w.x-b)%w.W+w.x :=
    calc
      _ = (t-w.x-b+w.x)%w.W := by congr 1; omega
      _ = _ := mod_inc (by omega)
  omega

private theorem tailA {n : Nat} (h : n%w.H < w.P) :
    w.tail n = 0 ↔ w.x ≤ (w.P-1-n%w.H)%w.W := by
  rw [tail, block, ite_eq_left h, a_zero]

private theorem tailB {n : Nat} (l : w.P ≤ n%w.H) (h : n%w.H < 2*w.P) :
    w.tail n = 0 ↔
      w.x ≤ 2*w.P-1-n%w.H ∧ (2*w.P-1-n%w.H-w.x)%w.W < w.x := by
  rw [tail, block, ite_eq_right (Nat.not_lt.mpr l), ite_eq_left h, b_zero]

private theorem tailC {n : Nat} (l : 2*w.P ≤ n%w.H) :
    w.tail n = 0 ↔
      w.y ≤ w.H-1-n%w.H ∧ (w.H-1-n%w.H-w.y)%w.W < w.x := by
  rw [tail, block, ite_eq_right (by omega : ¬n%w.H < w.P), ite_eq_right (Nat.not_lt.mpr l), c_zero]

private def marker (n : Nat) : Prop :=
  w.tail n = 0 ∧ w.tail (n+w.x) = 0 ∧ w.tail (n-1) ≠ 0 ∧ w.tail (n-(w.x+1)) ≠ 0

private theorem unique_marker {n : Nat} (e : w.marker n) : n%w.H = w.r := by
  obtain ⟨hz, hz', hn, hn'⟩ := e
  have hs := w.size
  have hy := w.hy
  have hx := w.hx
  have hr := w.hr
  have hp : 0 < w.H := by omega
  have hw : 0 < w.W := by omega
  by_cases ha : n%w.H < w.P
  · let t := w.P-1-n%w.H
    have ht : w.x ≤ t%w.W := (w.tailA ha).mp hz
    have lt : t < w.L := by
      apply Classical.byContradiction
      intro h
      have eq : t = w.k*w.W+(t-w.L) := by change t = w.L+(t-w.L); omega
      have rt : t-w.L < w.x := by dsimp [t] at *; omega
      rw [eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : t-w.L < w.W)] at ht
      omega
    suffices t+1 = w.L by dsimp [t] at *; omega
    apply Classical.byContradiction
    intro h
    have lt' : t+1 < w.L := by omega
    have ht1 : (t+1)%w.W < w.x := by
      have h1 : 1 ≤ n%w.H := by dsimp [t] at *; omega
      have step := mod_dec h1 hp
      have b : (n-1)%w.H < w.P := by omega
      rw [ne_eq, w.tailA b] at hn
      have d : w.P - 1 - (n-1)%w.H = t+1 := by dsimp [t]; omega
      rw [d] at hn
      omega
    have h0 : (t+1)%w.W = 0 := by
      have := Nat.mod_lt t hw
      by_cases e : t%w.W + 1 < w.W
      · rw [mod_inc e] at ht1; omega
      · rw [← Nat.mod_add_mod, show t%w.W+1 = w.W by omega, Nat.mod_self]
    have dvd : w.W ∣ w.L := ⟨w.k, Nat.mul_comm _ _⟩
    have gap := Nat.le_of_dvd (by omega : 0 < w.L-(t+1))
      (Nat.dvd_sub dvd (Nat.dvd_of_mod_eq_zero h0))
    have h1 : w.x+1 ≤ n%w.H := by dsimp [t] at *; omega
    have step := mod_dec h1 hp
    have b : (n-(w.x+1))%w.H < w.P := by omega
    rw [ne_eq, w.tailA b] at hn'
    have d : w.P - 1 - (n-(w.x+1))%w.H = t+1+w.x := by dsimp [t]; omega
    rw [d, mod_inc (by omega : (t+1)%w.W+w.x < w.W)] at hn'
    omega
  by_cases hb : n%w.H < 2*w.P
  · rw [w.tailB (by omega) hb] at hz
    have step : (n+w.x)%w.H = n%w.H+w.x := mod_inc (by omega)
    rw [w.tailB (by omega) (by omega), step,
      show 2*w.P-1-(n%w.H+w.x) = 2*w.P-1-n%w.H-w.x by omega] at hz'
    exact (w.other_rows (by omega) hz hz').elim
  · rw [w.tailC (by omega)] at hz
    have step : (n+w.x)%w.H = n%w.H+w.x := mod_inc (by omega)
    rw [w.tailC (by omega), step,
      show w.H-1-(n%w.H+w.x) = w.H-1-n%w.H-w.x by omega] at hz'
    exact (w.other_rows (by omega) hz hz').elim

private theorem marker_at (s : Nat) : w.marker ((s+1)*w.H+w.r) := by
  let n := (s+1)*w.H+w.r
  have hs := w.size
  have hy := w.hy
  have hx := w.hx
  have hr := w.hr
  have hp : 0 < w.H := by omega
  have pos : n%w.H = w.r := by
    dsimp [n]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : w.r < w.H)]
  have cross (v : Nat) (vl : w.r < v) (vh : v ≤ w.x+1) : w.tail (n-v) ≠ 0 := by
    have e : n-v = s*w.H + (w.H+w.r-v) := by
      dsimp [n]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have step : (n-v)%w.H = w.H+w.r-v := by
      rw [e, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : w.H+w.r-v < w.H)]
    rw [ne_eq, w.tailC (by omega)]
    omega
  change w.marker n
  refine ⟨?_, ?_, ?_, cross _ (by omega) (by omega)⟩
  · rw [w.tailA (by omega), pos, show w.P-1-w.r = w.L-1 by omega,
      w.before_L (by omega) (by omega)]
    omega
  · have step : (n+w.x)%w.H = n%w.H+w.x := mod_inc (by omega)
    rw [w.tailA (by omega), step, pos, show w.P-1-(w.r+w.x) = w.L-(w.x+1) by omega,
      w.before_L (by omega) (by omega)]
    omega
  · by_cases h : w.r = 0
    · exact cross _ (by omega) (by omega)
    · have step := mod_dec (by omega : 1 ≤ n%w.H) hp
      rw [ne_eq, w.tailA (by omega), step, pos,
        show w.P-1-(w.r-1) = w.L by omega, L, Nat.mul_mod_left]
      omega

/-- Any eventual period of the losing positions of the cyclic tail
is a multiple of its full block length. -/
theorem primitive (s d : Nat) (h : ∀ n, s ≤ n → (w.tail (n+d) = 0 ↔ w.tail n = 0)) :
    w.H ∣ d := by
  let n := (s+1)*w.H+w.r
  have hs := w.size
  have hy := w.hy
  have hx := w.hx
  have hr := w.hr
  have hp : 0 < w.H := by omega
  have lo : s + w.x + 1 ≤ n := by
    dsimp [n]
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.le_mul_of_pos_right s hp
    omega
  have em : w.marker n := w.marker_at s
  have em' : w.marker (n+d) := by
    obtain ⟨hz, hz', hn, hn'⟩ := em
    refine ⟨(h n (by omega)).mpr hz, ?_, ?_, ?_⟩
    · rw [show n+d+w.x = n+w.x+d by omega]
      exact (h _ (by omega)).mpr hz'
    · rw [show n+d-1 = n-1+d by omega]
      exact fun e => hn ((h _ (by omega)).mp e)
    · rw [show n+d-(w.x+1) = n-(w.x+1)+d by omega]
      exact fun e => hn' ((h _ (by omega)).mp e)
  have eq := w.unique_marker em'
  rw [← Nat.mod_add_mod, w.unique_marker em, ← Nat.add_mod_mod] at eq
  have u := Nat.mod_lt d hp
  apply Nat.dvd_of_mod_eq_zero
  by_cases e : w.r+d%w.H < w.H
  · rw [Nat.mod_eq_of_lt e] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : w.r+d%w.H ≥ w.H),
      Nat.mod_eq_of_lt (by omega : w.r+d%w.H-w.H < w.H)] at eq
    omega

end Wedge.Param

