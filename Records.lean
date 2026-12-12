import Envelope

namespace Wedge.Param
variable (w : Param)

private def rounds := if w.r = 0 then w.k-1 else w.k

private theorem loose :
    w.qO ≤ w.rounds*w.H ∧ w.qG + 2 ≤ w.rounds*w.H + w.c ∧
    2*w.H+4 ≤ 3*w.c ∧ w.rounds ≤ w.k ∧
    6*w.rounds+4 ≤ w.c := by
  have h := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have hk := w.hk
  have hl := Nat.mul_le_mul_left w.k (show 3 ≤ w.W by omega)
  rw [Nat.mul_comm w.k 3] at hl
  change 3*w.k ≤ w.L at hl
  have hm := Nat.mul_le_mul_right w.H hk
  unfold qG qO rounds a c
  split <;> omega

private theorem typeCases :
    (w.x = 1 ∧ w.y = 2 ∧ w.r = 0 ∧ w.c = 6*w.k+2 ∧ w.rounds+1 = w.k) ∨
    (w.x = 1 ∧ w.y = 2 ∧ w.r = 1 ∧ w.c = 6*w.k+4 ∧ w.rounds = w.k) ∨
    (19 ≤ w.c ∧ 8*w.rounds+5 ≤ w.c) := by
  have h := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have hk := w.hk
  have hc : w.c = 2*w.P+w.y := rfl
  by_cases h₃ : w.W = 3
  · have hl : w.L = w.k*w.W := rfl
    rw [h₃,Nat.mul_comm w.k 3] at hl
    unfold rounds
    split <;> omega
  have hl := Nat.mul_le_mul_left w.k (show 4 ≤ w.W by omega)
  rw [Nat.mul_comm w.k 4] at hl
  change 4*w.k ≤ w.L at hl
  right
  right
  unfold rounds
  split <;> omega

private theorem same (v : Param) (hx : w.x = v.x) (hy : w.y = v.y)
    (hk : w.k = v.k) (hr : w.r = v.r) : w = v := by
  have hp : w.P = v.P := by rw [w.eq,hx,hy,hk,hr,← v.eq]
  cases w
  cases v
  simp only at hx hy hk hr hp
  subst_vars
  rfl

/-- Strict comparison of the two onsets and the two prefix lengths. -/
def Below (v : Param) : Prop :=
    w.qG < v.qG ∧ w.qO < v.qO ∧
    w.qG+w.H+w.c < v.qG+v.H+v.c ∧ w.qO+w.H+w.c < v.qO+v.H+v.c

private theorem oneWins (v : Param) (vx : v.x = 1) (vy : v.y = 2)
    (vr : v.r = 1) (hc : w.c ≤ v.c+3) (hne : w ≠ v) : w.Below v := by
  have vk := v.hk
  have vp := v.eq
  rw [vx,vy,vr,show 1+2 = 3 by decide,Nat.mul_comm v.k 3] at vp
  have vc : v.c = 6*v.k+4 := by unfold c; omega
  have vh : v.H = 9*v.k+4 := by have := v.size; omega
  have vG : v.qG = v.k*v.H+6*v.k+2 := by unfold qG; rw [ite_eq_right (by omega)]; omega
  have vO : v.qO + 3*v.k = v.k*v.H+1 := by
    have hm := Nat.mul_le_mul_right v.H vk
    unfold qO
    rw [ite_eq_right (by omega)]
    omega
  have hj : w.rounds + 1 ≤ v.k := by
    rcases w.typeCases with h | h | h
    · omega
    · apply Classical.byContradiction
      intro hp
      exact hne (w.same v (by omega) (by omega) (by omega) (by omega))
    · omega
  have hw := w.loose
  have h₁ := Nat.mul_le_mul_right v.H hj
  rw [Nat.add_mul,Nat.one_mul] at h₁
  have h₂ := Nat.mul_le_mul_left w.rounds (show w.H ≤ v.H+4 by omega)
  rw [Nat.mul_add,Nat.mul_comm w.rounds 4] at h₂
  unfold Below
  omega

private theorem zeroWins (v : Param) (vx : v.x = 1) (vy : v.y = 2)
    (vr : v.r = 0) (hc : w.c ≤ v.c+1) (h21 : v.k = 3 → w.c ≤ 20)
    (hne : w ≠ v) : w.Below v := by
  have vk := v.hk
  have vp := v.eq
  rw [vx,vy,vr,show 1+2 = 3 by decide,Nat.mul_comm v.k 3] at vp
  have vc : v.c = 6*v.k+2 := by unfold c; omega
  have vh : v.H = 9*v.k+1 := by have := v.size; omega
  have vG : v.qG + v.H = v.k*v.H+3 := by
    have hm := Nat.mul_le_mul_right v.H vk
    unfold qG W
    rw [ite_eq_left vr,Nat.sub_mul,Nat.one_mul]
    omega
  have vO : v.qO + v.H + 3*v.k = v.k*v.H+4 := by
    have ho := v.onset_gap
    rw [ite_eq_left vr] at ho
    unfold a at ho
    omega
  have hw := w.loose
  by_cases hj : w.rounds + 2 ≤ v.k
  · have h₁ := Nat.mul_le_mul_right v.H hj
    rw [Nat.add_mul] at h₁
    have h₂ := Nat.mul_le_mul_left w.rounds (show w.H ≤ v.H+1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at h₂
    unfold Below
    omega
  have hcase : w.x = 1 ∧ w.y = 2 ∧ w.r = 1 ∧ w.k+1 = v.k := by
    rcases w.typeCases with h | h | h
    · exact (hne (w.same v (by omega) (by omega) (by omega) (by omega))).elim
    · omega
    · omega
  obtain ⟨wx,wy,wr,wk⟩ := hcase
  have wp := w.eq
  rw [wx,wy,wr,show 1+2 = 3 by decide,Nat.mul_comm w.k 3] at wp
  have wh : w.H+6 = v.H := by have := w.size; omega
  have wrk : w.rounds = w.k := ite_eq_right (by omega)
  have wc : w.c + 4 = v.c := by unfold c; omega
  have hm : (w.k+1)*v.H = v.k*v.H := by rw [wk]
  rw [Nat.add_mul,Nat.one_mul,← wh,Nat.mul_add,Nat.mul_comm w.k 6] at hm
  rw [wh] at hm
  rw [wrk] at hw
  unfold Below
  omega

/-- At every cutoff N except 21 the same primitive game uniquely maximizes
all four quantities. The smallest possible largest move is 14. -/
theorem records (N : Nat) (hN : 14 ≤ N) (hne : N ≠ 21) :
    ∃ v : Param, v.c ≤ N ∧ Nat.gcd (Nat.gcd v.a v.b) v.c = 1 ∧
      v.x = 1 ∧ v.y = 2 ∧ v.k = (N-2)/6 ∧
      v.r = (if N ≤ 6*v.k+3 then 0 else 1) ∧
      ∀ w : Param, w.c ≤ N → w = v ∨ w.Below v := by
  let k := (N-2)/6
  let r := if N ≤ 6*k+3 then 0 else 1
  have hk : 2 ≤ k := by unfold k; omega
  have hr : r ≤ 1 := by unfold r; split <;> omega
  have hl : 6*k+2 ≤ N ∧ N ≤ 6*k+7 := by unfold k; omega
  obtain ⟨v,_,hg,vx,vy,vr,vk,_,_,vc⟩ := attainment (k-2) r hr
  rw [Nat.sub_add_cancel hk] at vk vc
  have vr' : v.r = (if N ≤ 6*v.k+3 then 0 else 1) := by rw [vk]; exact vr
  have hv : v.c ≤ N := by unfold r at vc; split at vc <;> omega
  refine ⟨v,hv,hg,vx,vy,vk,vr',?_⟩
  intro u hu
  by_cases he : u = v
  · exact Or.inl he
  right
  split at vr'
  · exact zeroWins u v vx vy vr' (by omega) (by omega) he
  · exact oneWins u v vx vy vr' (by omega) he

/-- Below 14 the family is empty. -/
theorem min_cutoff : 14 ≤ w.c := by
  rcases w.typeCases with h|h|h <;> have := w.hk <;> omega

private def exceptional : Param := ⟨1,3,2,1,9,by decide,by decide,by decide,by decide,rfl⟩
private def runnerUp : Param := ⟨1,2,3,0,9,by decide,by decide,by decide,by decide,rfl⟩

private theorem only21 (hc : w.c = 21) : w = exceptional := by
  have h := w.size
  have hx := w.hx
  have hy := w.hy
  have hr := w.hr
  have hk := w.hk
  have hh : w.c = 2*w.P+w.y := rfl
  rcases w.typeCases with h'|h'|h'
  · omega
  · omega
  have h₄ : w.W = 4 := by
    by_cases h₃ : w.W = 3
    · have hl : w.L = w.k*w.W := rfl
      rw [h₃,Nat.mul_comm w.k 3] at hl
      omega
    omega
  have hl : w.L = w.k*w.W := rfl
  rw [h₄,Nat.mul_comm w.k 4] at hl
  apply w.same exceptional <;> unfold exceptional <;> simp only <;> omega

/-- The exceptional cutoff has one joint maximizer and one more maximizer
for the outcome onset alone. All remaining games are strictly below both. -/
theorem records21 :
    ∃ v u : Param, v.a = 8 ∧ v.b = 17 ∧ v.c = 21 ∧ u.a = 8 ∧ u.b = 17 ∧ u.c = 20 ∧
      v.qG = 76 ∧ u.qG = 59 ∧ v.qO = 51 ∧ u.qO = 51 ∧
      v.qG+v.H+v.c = 126 ∧ u.qG+u.H+u.c = 107 ∧
      v.qO+v.H+v.c = 101 ∧ u.qO+u.H+u.c = 99 ∧
      ∀ w : Param, w.c ≤ 21 → w = v ∨ w = u ∨ (w.Below u ∧ w.Below v) := by
  refine ⟨exceptional,runnerUp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro u hu
  by_cases h : u.c = 21
  · exact Or.inl (u.only21 h)
  by_cases h' : u = runnerUp
  · exact Or.inr (Or.inl h')
  have h20 : runnerUp.c = 20 := rfl
  have hv := u.zeroWins runnerUp rfl rfl rfl (by omega) (by omega) h'
  refine Or.inr (Or.inr ⟨hv,?_⟩)
  have hG : runnerUp.qG < exceptional.qG := by decide
  have hO : runnerUp.qO = exceptional.qO := rfl
  have hEG : runnerUp.qG+runnerUp.H+runnerUp.c < exceptional.qG+exceptional.H+exceptional.c := by decide
  have hEO : runnerUp.qO+runnerUp.H+runnerUp.c < exceptional.qO+exceptional.H+exceptional.c := by decide
  unfold Below at *
  omega

/-- Crossing from the previous positive remainder record to the next zero
remainder record increases the SG onset by a single heap. -/
theorem record_step (v : Param) (wx : w.x = 1) (wy : w.y = 2) (wr : w.r = 1)
    (vx : v.x = 1) (vy : v.y = 2) (vr : v.r = 0) (hk : v.k = w.k+1) :
    v.c = w.c+4 ∧ v.qG = w.qG+1 ∧ v.qO = w.qO+6*w.k ∧
    v.qG+v.H+v.c = w.qG+w.H+w.c+11 ∧ v.qO+v.H+v.c = w.qO+w.H+w.c+6*w.k+10 := by
  have wp := w.eq
  have vp := v.eq
  rw [wx,wy,wr,show 1+2 = 3 by decide,Nat.mul_comm w.k 3] at wp
  rw [vx,vy,vr,show 1+2 = 3 by decide,Nat.mul_comm v.k 3] at vp
  have wh := w.size
  have vh := v.size
  have h₁ : v.H = w.H+6 := by omega
  have hg : v.qG = w.qG+1 := by
    unfold qG
    rw [ite_eq_left vr,ite_eq_right (by omega),hk,Nat.add_sub_cancel,h₁,
        Nat.mul_add,Nat.mul_comm w.k 6]
    omega
  have ho := v.onset_gap
  have hw := w.onset_gap
  rw [ite_eq_left vr] at ho
  rw [ite_eq_right (by omega)] at hw
  unfold a at hw ho
  unfold c
  omega

end Wedge.Param
