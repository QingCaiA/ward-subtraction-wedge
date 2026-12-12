import Short
import Records

namespace Wedge

/-- Input test using only the proposed move sizes. -/
def region (a b c : Nat) : Prop :=
  2*a < b ∧ b < c ∧ 2*(b-2*a) < c-b ∧ 2 ≤ (b-a)/(c-b) ∧ (b-a)%(c-b) ≤ b-2*a

def selected (p t : Nat) := if p ∣ t then t else 0

def encode (a b c : Nat) (h : region a b c) : Param where
  x := b-2*a
  y := c-b-(b-2*a)
  k := (b-a)/(c-b)
  r := (b-a)%(c-b)
  P := b-a
  hx := by unfold region at h; omega
  hy := by unfold region at h; omega
  hk := h.2.2.2.1
  hr := h.2.2.2.2
  eq := by
    rw [Nat.add_sub_cancel' (by unfold region at h; omega : b-2*a ≤ c-b),Nat.mul_comm,Nat.div_add_mod]

theorem recovered (a b c : Nat) (h : region a b c) :
    (encode a b c h).a = a ∧ (encode a b c h).b = b ∧ (encode a b c h).c = c := by
  dsimp [Param.a,Param.b,Param.c,encode]
  unfold region at h
  omega

namespace Param
variable (w : Param)

theorem input :
    region w.a w.b w.c ∧ (w.b-w.a)/(w.c-w.b) = w.k ∧ (w.b-w.a)%(w.c-w.b) = w.r := by
  obtain ⟨ha,hb,hc,_,hx,hW,hP,_⟩ := w.geometry
  have := w.hy
  have := w.hr
  have hs := w.size
  have hp : 0 < w.W := by omega
  have he : w.P = w.k*w.W + w.r := w.eq
  have div : w.P/w.W = w.k := by
    rw [he,Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have rem : w.P%w.W = w.r := by
    rw [he,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  unfold region
  rw [hx,hW,hP,div,rem]
  have := w.hk
  omega

theorem ward :
    w.c ≠ w.a+w.b ∧ ¬w.H ∣ w.a+w.b ∧ w.H ∣ w.a+w.c ∧ ¬w.H ∣ w.b+w.c ∧
    Nat.gcd (selected w.H (w.a+w.b))
      (Nat.gcd (selected w.H (w.a+w.c)) (selected w.H (w.b+w.c))) = w.H := by
  have h := w.geometry
  have ha : ¬w.H ∣ w.a+w.b := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  have hb : w.H ∣ w.a+w.c := by rw [← h.2.2.2.2.2.2.2]; exact Nat.dvd_refl _
  have hc : ¬w.H ∣ w.b+w.c := by
    intro hd
    have := Nat.le_of_dvd (show 0 < w.b+w.c-w.H by omega) (Nat.dvd_sub hd (Nat.dvd_refl _))
    omega
  refine ⟨by omega,ha,hb,hc,?_⟩
  simp only [selected,ite_eq_right ha,ite_eq_left hb,ite_eq_right hc,Nat.gcd_zero_right,
    Nat.gcd_zero_left]
  exact h.2.2.2.2.2.2.2.symm

theorem lag : w.qG = w.qO + (if w.r = 0 then w.a else w.a+w.b) := by
  have h := w.geometry
  have e := w.onset_gap
  split <;> split at e <;> omega

end Param

/-- All starting heaps and shifts, with the original three inputs. -/
theorem classification (a b c : Nat) (h : region a b c) :
    let w := encode a b c h
    0 < a ∧ a < b ∧ b < c ∧ c < 3*a ∧ c ≠ a+b ∧ w.H = a+c ∧
    nim a b c = w.word ∧ 0 < w.qO ∧ w.qO < w.qG ∧ w.qG < b*c ∧
    (∀ s d, 0 < d →
      ((∀ n, s ≤ n → nim a b c (n+d) = nim a b c n) ↔ a+c ∣ d ∧ w.qG ≤ s) ∧
      ((∀ n, s ≤ n → (nim a b c (n+d) = 0 ↔ nim a b c n = 0)) ↔ a+c ∣ d ∧ w.qO ≤ s)) ∧
    (∀ N, (seen (nim a b c) c N ↔ w.qG+(a+c)+c ≤ N) ∧
      (seen (loss a b c) c N ↔ w.qO+(a+c)+c ≤ N)) := by
  let w := encode a b c h
  have H : w.a = a ∧ w.b = b ∧ w.c = c := recovered _ _ _ h
  have hg := w.geometry
  have hb := w.bounds
  have hf := w.formula
  have hh : w.H = a+c := by omega
  have he := w.ward.1
  have hd := w.cycleG
  have ho := w.cycleO
  have hw := w.first_pair
  rw [H.1,H.2.1,H.2.2] at hf
  rw [H.2.1,H.2.2] at hb
  simp only [H.1,H.2.1,H.2.2,hh] at hd ho hw
  exact ⟨by omega,by omega,by omega,by omega,by omega,hh,hf,hb.1,hb.2.1,hb.2.2,
    fun s d hp => ⟨hd s d hp,ho s d hp⟩,hw⟩

end Wedge
