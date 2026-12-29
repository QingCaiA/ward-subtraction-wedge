import Game

namespace Wedge

/-- Input test using only the proposed move sizes. -/
def region (a b c : Nat) : Prop :=
  2*a < b ∧ b < c ∧ 2*(b-2*a) < c-b ∧ 2 ≤ (b-a)/(c-b) ∧ b-2*a < (b-a)%(c-b)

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
  ht := by
    have h₀ := Nat.mod_lt (b-a) (show 0 < c-b by unfold region at h; omega)
    unfold region at h
    omega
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
  have := w.ht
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

end Param
end Wedge
