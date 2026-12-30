import WheelLast
namespace Wedge.Wheel
variable (f : Wheel) {m p q Q : Nat}

def band (i : Nat) := (i<f.x ∧ f.r≤i+f.x) ∨ f.x≤i%f.r

theorem bandGuard (s : f.r<2*f.x) (h : f.W=m*f.r+2*f.x) : f.Guard f.band := by
  have := f.geo
  have k : 0<m := by
    by_cases a : m=0
    · rw [a,Nat.zero_mul] at h;omega
    omega
  have u := Nat.le_mul_of_pos_left f.r k
  constructor
  · intro i a b
    unfold band
    rw [Nat.mod_eq_of_lt a]
    omega
  · intro i a b d
    have r : f.x≤i%f.r := d.resolve_left (by omega)
    have c : i<m*f.r := by
      by_cases y : i<m*f.r
      · exact y
      rw [show i=m*f.r+(i-m*f.r) by omega,Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega : i-m*f.r<f.r)] at r
      omega
    rw [Nat.mod_eq_of_lt (by omega : i+f.r<f.W)]
    exact .inr (by rwa [Nat.add_mod_right])
  intro i a d
  by_cases e : i+f.x<f.W
  · rw [Nat.mod_eq_of_lt e,band]
    apply not_or_intro (by omega)
    rcases d with d|d
    · rw [Nat.mod_eq_sub_mod (by omega : f.r≤i+f.x),
        Nat.mod_eq_of_lt (by omega : i+f.x-f.r<f.r)]
      omega
    have := Nat.mod_lt i (by omega : 0<f.r)
    rw [← Nat.mod_add_mod,Nat.mod_eq_sub_mod (by omega : f.r≤i%f.r+f.x),
      Nat.mod_eq_of_lt (by omega : i%f.r+f.x-f.r<f.r)]
    omega
  have v : f.x≤i%f.r := d.resolve_left (by omega)
  have low : i<m*f.r+f.r := by
    by_cases y : i<m*f.r+f.r
    · exact y
    rw [show i=m*f.r+(f.r+(i-m*f.r-f.r)) by omega,Nat.mul_add_mod_self_right,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : i-m*f.r-f.r<f.r)] at v
    omega
  rw [Nat.mod_eq_sub_mod (by omega : f.W≤i+f.x),Nat.mod_eq_of_lt (by omega : i+f.x-f.W<f.W),
    band,Nat.mod_eq_of_lt (by omega : i+f.x-f.W<f.r)]
  omega

theorem shortFamily (s : f.r<2*f.x) (h : f.W=m*f.r+2*f.x)
    (e : Exact f.a f.b f.c p q Q) : p=f.H ∧ Road.Once f.a f.b f.c p f.H := by
  have g := f.bandGuard s h
  have := f.geo
  have k : 0<m := by
    by_cases a : m=0
    · rw [a,Nat.zero_mul] at h;omega
    omega
  have u := Nat.le_mul_of_pos_left f.r k
  apply (classify ⟨_,g⟩ e).2.1
  refine ⟨f.r+f.x-1,by omega,?_,?_⟩
  · intro v
    have t := g.cover v
    rw [Nat.mod_eq_of_lt (by omega : f.r+f.x-1<f.W),band,
      show f.r+f.x-1=f.r+(f.x-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at t
    omega
  intro v
  have t := g.cover v
  rw [Nat.mod_eq_of_lt (by omega : f.r+f.x-1+f.x<f.W),band,
    show f.r+f.x-1+f.x=f.r+(f.r+(2*f.x-1-f.r)) by omega,
    Nat.add_mod_left,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at t
  omega

end Wedge.Wheel
