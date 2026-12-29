import FanHue

namespace Wedge.Fan
variable {f : Fan} {j i l t : Nat}

theorem smallBlock (h : t<f.W+f.x) :
    (f.O (j*f.H+t) ↔ ¬f.U j t) ∧ (f.O (j*f.H+f.a+t) ↔ f.B j t) := by
  have := f.geo
  by_cases k : t<f.W
  · have b := firstCell k
    simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using
      And.intro (f.atA j b) (f.atB j b)
  have x : f.cell 1 (t-f.W) := nextCell (by omega)
  rw [show j*f.H+f.a+t=j*f.H+f.a+(1*f.W+(t-f.W)) by rw [Nat.one_mul];omega,
     show j*f.H+t=j*f.H+(1*f.W+(t-f.W)) by rw [Nat.one_mul];omega,
     f.atA _ x,f.atB _ x]
  have a : ¬f.U j t := by
    rintro ((z|z)|z)
    · have := bandHigh z h;omega
    · unfold first at z;omega
    unfold second at z;omega
  have b : ¬f.U (j+1) (t-f.W) := fun u => by have := highU u;omega
  exact ⟨iff_of_true b a,iff_of_false (fun u => b u.1) (fun u => a u.1)⟩

theorem rimBlock (k : t<f.W+f.x) (b : f.B j t) : f.O (j*f.H+f.a+t-f.x) ∨ f.O (j*f.H+t-f.x) := by
  have := f.geo
  have a := highU b.1
  rw [Nat.add_sub_assoc a,Nat.add_sub_assoc a,(smallBlock (by omega : t-f.x<f.W+f.x)).2,
      (smallBlock (by omega : t-f.x<f.W+f.x)).1]
  by_cases u : f.U j (t-f.x)
  · left
    refine ⟨u,?_⟩
    rintro ⟨z,_⟩
    unfold trim at z
    unfold B U D first second at b
    rw [narrowBand (by omega)] at b
    omega
  exact .inr u

theorem toneLast (t0 : t<f.W+f.x)
    (n : Nat) (e : n=(j+1)*f.H+3*f.a+t) (z : 2*f.a+f.b≤n) : f.rule n := by
  intro q
  have := f.geo
  have a := q.2
  rw [show n-f.a=(j+1)*f.H+2*f.a+t by omega,(f.rowLaw _).rim _ t0] at a
  apply f.tested _ z q
  rw [show n-2*f.a=(j+1)*f.H+f.a+t by omega,
      show n-3*f.a=(j+1)*f.H+t by omega,
      show n-f.b=(j+1)*f.H+f.a+t-f.x by omega,
      show n-f.a-f.b=(j+1)*f.H+t-f.x by omega,
      (smallBlock t0).1,(smallBlock t0).2]
  by_cases b : f.B (j+1) t
  · exact .inl ⟨b,rimBlock t0 b⟩
  right
  refine ⟨b,?_,?_⟩
  · intro u
    have r : f.trim t ∧ f.T+f.k+2≤j+1 := Classical.byContradiction (fun y => b ⟨u,y⟩)
    exact a (noClip r.1 r.2)
  by_cases l : t<f.x
  · exact smallTail l a
  rw [Nat.add_sub_assoc (by omega : f.x≤t),(smallBlock (by omega : t-f.x<f.W+f.x)).1]
  exact fun u => a ((rimFormula (by omega : f.x≤t)).mpr ⟨u,b⟩)

theorem locateLate {n : Nat} (l : f.start+f.a≤n) :
    ∃ j t, n=(j+1)*f.H+t ∧ t<f.H ∧ f.late (j+1) ∧
      (f.T≤j ∨ f.W≤t) ∧ 2*f.a+f.b≤n := by
  have := f.geo
  have s : f.T*f.H+f.W≤f.start+f.a ∧
      (0<f.s → (f.endRow-1)*f.H≤f.start+f.a) := by
    have a := Nat.succ_mul (f.T-1) f.H
    rw [show (f.T-1).succ=f.T by omega] at a
    have b := Nat.mul_le_mul_right f.H (by omega : f.T≤f.endRow-1)
    unfold start onset
    split <;> omega
  let m := n/f.H
  let i := n%f.H
  have r : i<f.H := Nat.mod_lt _ (by omega)
  have e : m*f.H+i=n := Nat.div_add_mod' _ _
  have t : f.T≤m := (Nat.le_div_iff_mul_le (by omega : 0<f.H)).mpr (by omega)
  have y : f.late m := by
    refine ⟨t,?_⟩
    by_cases z : f.s=0
    · exact .inl z
    exact .inr ((Nat.le_div_iff_mul_le (by omega : 0<f.H)).mpr (by have := s.2 (by omega);omega))
  have w : f.T<m ∨ f.W≤i := by
    by_cases a : f.T<m
    · exact .inl a
    rw [show m=f.T by omega] at e;omega
  have b := Nat.mul_le_mul_right f.H (show 2≤f.T by omega)
  refine ⟨m-1,i,?_,r,?_,by omega,by omega⟩
  · rw [Nat.sub_add_cancel (by omega : 1≤m),e]
  rwa [Nat.sub_add_cancel (by omega : 1≤m)]

theorem highRule {n : Nat} (l : f.start+f.a≤n) : f.rule n := by
  have := f.geo
  obtain ⟨j,t,e,h,a,d,z⟩ := locateLate l
  by_cases k : t<f.a
  · obtain ⟨m,v,r,rfl⟩ := locate k
    have y : f.T≤j+m := by
      by_cases b : m=0
      · rw [b,Nat.zero_mul] at d;have := r.1;omega
      have := a.1;omega
    exact toneA a r y n e z
  by_cases k1 : t<2*f.a
  · obtain ⟨m,v,r,c⟩ := locate (by omega : t-f.a<f.a)
    exact toneB a r n (by omega) z
  by_cases k2 : t<3*f.a
  · exact toneC a (by omega : t-2*f.a<f.a) n (by omega) z
  exact toneLast (j:=j) (by omega : t-3*f.a<f.W+f.x) n (by omega) z

end Wedge.Fan

