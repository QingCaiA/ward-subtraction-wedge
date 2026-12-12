import Results

namespace Wedge

/-- Three independent weights for each fixed quotient. -/
def coordinates (k u v r : Nat) (hk : 2 ≤ k) (hu : 0 < u) (hx : 0 < v+r) : Param :=
  ⟨v+r, u+(v+r), k, r, k*((v+r)+(u+(v+r)))+r,
    hx, by omega, hk, by omega, rfl⟩

theorem cone (k u v r : Nat) (hk : 2 ≤ k) (hu : 0 < u) (hx : 0 < v+r) :
    let w := coordinates k u v r hk hu hx
    region w.a w.b w.c ∧ w.x = v+r ∧ w.y = u+(v+r) ∧ w.k = k ∧ w.r = r ∧
    w.a = k*u+(2*k-1)*v+2*k*r ∧
    w.b = 2*k*u+(4*k-1)*v+(4*k+1)*r ∧
    w.c = (2*k+1)*u+(4*k+1)*v+(4*k+3)*r := by
  let w := coordinates k u v r hk hu hx
  refine ⟨w.input.1,rfl,rfl,rfl,rfl,?_⟩
  have hv := Nat.le_mul_of_pos_left v (by omega : 0 < k)
  dsimp [Param.a, Param.b, Param.c,coordinates]
  simp only [Nat.add_mul,Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_assoc]
  omega

namespace Param
variable (w : Param)

theorem weights :
    ∃ (u v : Nat) (hu : 0 < u) (hx : 0 < v+w.r),
      w = coordinates w.k u v w.r w.hk hu hx := by
  have hy := w.hy
  have hr := w.hr
  have hx := w.hx
  refine ⟨w.y-w.x,w.x-w.r,by omega,by omega,?_⟩
  cases w with
  | mk x y k r P h₁ h₂ h₃ h₄ he =>
    dsimp only [coordinates]
    congr 1 <;> simp only [Nat.sub_add_cancel h₄,Nat.sub_add_cancel (Nat.le_of_lt h₂),he]

theorem extrema (hx : w.x = 1) (hy : w.y = 2) :
    (w.r = 0 ∧ w.a = 3*w.k-1 ∧ w.b = 6*w.k-1 ∧ w.c = 6*w.k+2 ∧
      w.H = 9*w.k+1 ∧ w.qG+8*w.k = 9*(w.k*w.k)+2 ∧
      w.qO+11*w.k = 9*(w.k*w.k)+3) ∨
    (w.r = 1 ∧ w.a = 3*w.k ∧ w.b = 6*w.k+1 ∧ w.c = 6*w.k+4 ∧
      w.H = 9*w.k+4 ∧ w.qG = 9*(w.k*w.k)+10*w.k+2 ∧ w.qO = 9*(w.k*w.k)+w.k+1) := by
  have he := w.eq
  rw [hx,hy,show 1+2 = 3 by decide,Nat.mul_comm w.k 3] at he
  have hs := w.size
  have hk := w.hk
  have hm := Nat.mul_le_mul_left w.k hk
  rw [Nat.mul_comm w.k 2] at hm
  have hr := w.hr
  have hl := w.lag
  have hb := w.geometry
  have hc : w.c = 2*w.P+w.y := rfl
  by_cases hz : w.r = 0
  · left
    have eq : w.H = 9*w.k+1 := by omega
    have hq : w.qG = (w.k-1)*w.H+w.W := by rw [qG, ite_eq_left hz]
    rw [Nat.sub_mul,Nat.one_mul,eq,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w.k 9] at hq
    rw [ite_eq_left hz] at hl
    omega
  · right
    have eq : w.H = 9*w.k+4 := by omega
    have hq : w.qG = w.k*w.H+2*w.P-w.x+w.r := by rw [qG,ite_eq_right hz]
    rw [eq,Nat.mul_add,Nat.mul_comm w.k 4,Nat.mul_left_comm w.k 9] at hq
    rw [ite_eq_right hz] at hl
    omega

end Param
end Wedge
