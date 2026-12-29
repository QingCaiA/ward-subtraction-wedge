import Spread

namespace Wedge.Play
variable (w : Play)

/-- A cofinal losing position on every a-column, via the two-step propagation. -/
theorem column (n : Nat) : ∃ j, 0 < j ∧ w.O (n+j*w.a) := by
  have h := w.ha
  have := w.hb
  have := w.hc
  have seed : w.O (n%w.a) := by
    apply Classical.byContradiction
    intro z
    have := (w.lawO _).mp z
    have := Nat.mod_lt n h
    omega
  have grow (k : Nat) : ∃ t, w.O t ∧ n%w.a+k*w.a ≤ t ∧
      t%w.a=(n%w.a+k*(w.b+w.c))%w.a := by
    induction k with
    | zero => exact ⟨n%w.a,seed,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨t,e,f,g⟩ := ih
      have u := w.lawO.rot.splitPair t e
      have eq : (t+(w.b+w.c))%w.a=(n%w.a+(k+1)*(w.b+w.c))%w.a := by
        rw [Nat.succ_mul,← Nat.add_assoc (n%w.a),Nat.add_mod t,g,← Nat.add_mod]
      by_cases j : w.O (t+(w.b+w.c))
      · exact ⟨_,j,by rw [Nat.succ_mul];omega,eq⟩
      have v : w.O (t+(w.b+w.c)-w.a) := by grind only
      refine ⟨_,v,by rw [Nat.succ_mul];omega,?_⟩
      rw [← eq,← Nat.mod_eq_sub_mod (by omega : w.a ≤ t+(w.b+w.c))]
  obtain ⟨t,ht,ge,eq⟩ := grow ((n+1)*w.a)
  rw [Nat.mul_assoc, Nat.mul_comm w.a (w.b+w.c),← Nat.mul_assoc,
    Nat.add_mul_mod_self_right,Nat.mod_mod] at eq
  have a₀ := Nat.mul_le_mul_right (n+1) h
  have a₁ := Nat.mul_le_mul_right ((n+1)*w.a) h
  rw [Nat.one_mul,Nat.mul_comm w.a] at a₀ a₁
  have l : n < t := by omega
  have c₁ := Nat.mod_add_div n w.a
  have c₂ := Nat.mod_add_div t w.a
  rw [eq] at c₂
  refine ⟨t/w.a-n/w.a,?_,?_⟩
  · have : n/w.a ≤ t/w.a := Nat.div_le_div_right (Nat.le_of_lt l)
    by_cases e : t/w.a=n/w.a
    · rw [e] at c₂;omega
    omega
  rw [Nat.mul_comm _ w.a,Nat.mul_sub]
  rwa [show n+(w.a*(t/w.a)-w.a*(n/w.a))=t by omega]

/-- An arbitrary return time in the cyclic a-column. -/
theorem firstHit {q p : Nat} (per : Period w.O q p) (m : Nat)
    (hm : 0 < m) (hmul : p ∣ m*w.a) (n : Nat) (hn : q+w.a ≤ n) (h : w.High n) :
    ∃ j, 0 < j ∧ j+2 ≤ m ∧ w.O (n+j*w.a) := by
  obtain ⟨l,_,e⟩ := w.column n
  obtain ⟨k,hk⟩ := hmul
  have a : Period w.O q (l/m*(m*w.a)) := by
    rw [hk,Nat.mul_comm p k]
    exact (per.mul k).mul _
  have eq : n+l%m*w.a+l/m*(m*w.a)=n+l*w.a := by
    rw [← Nat.mul_assoc,Nat.add_assoc,← Nat.add_mul,Nat.mul_comm (l/m),Nat.mod_add_div]
  have b := a (n+l%m*w.a) (by omega)
  rw [eq] at b
  have E := (Iff.of_eq b).mp e
  have non : ¬w.O n := by change 2 ≤ w.S n at h;change w.S n ≠ 0;omega
  have hn' : ¬w.O (n-w.a) := by
    have u := w.one (n-w.a)
    rw [Nat.sub_add_cancel (by omega)] at u
    unfold High at h
    exact fun t => (by have := u.mpr t;omega)
  refine ⟨l%m,?_,?_,E⟩
  · by_cases z : l%m=0
    · rw [z,Nat.zero_mul,Nat.add_zero] at E;contradiction
    omega
  have f := Nat.mod_lt l hm
  by_cases z : l%m+1=m
  · have u := per.mul k (n-w.a) (by omega)
    rw [Nat.mul_comm k,← hk,← z,Nat.succ_mul,show n-w.a+(l%m*w.a+w.a)=n+l%m*w.a by omega] at u
    exact False.elim (hn' ((Iff.of_eq u).mp E))
  omega

end Wedge.Play
