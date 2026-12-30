import RippleData
namespace Wedge.Ripple
set_option maxHeartbeats 3500000
variable {f : Ripple} {j l t i m n : Nat}

theorem midFar (h : 4≤t) (v : 0<l) (b : f.cell l t) :
    f.B (j+1) l t ↔ f.U (j+1) l t ∧ ¬f.C j l (t-4) ∧ ¬f.C j (l-1) (t-4) := by
  have := f.geo
  unfold U C B
  unfold cell at b
  by_cases y : t<16
  · simp only [small y, small (by omega : t-4<16)]
    grind -ring (splits := 45) only
  unfold regular
  have z : 4≤t%6 → (t-4)%6<4 := by omega
  grind -ring (splits := 45) only

theorem midStart (h : 4≤t) (b : t<f.W) :
    f.B (j+1) 0 t ↔ f.U (j+1) 0 t ∧ ¬f.C j 0 (t-4) ∧ ¬f.D j (t-4) := by
  have := f.geo
  unfold U C B D
  by_cases y : t<16
  · simp only [small y, small (by omega : t-4<16)]
    grind -ring (splits := 45) only
  unfold regular
  have z : 4≤t%6 → (t-4)%6<4 := by omega
  grind -ring (splits := 45) only

theorem midHead (h : t<4) :
    f.B (j+1) 0 t ↔ f.U (j+1) 0 t ∧ ¬f.D j (f.W+t-4) ∧ ¬f.X j t := by
  have := f.geo
  unfold U B X D
  simp only [small (by omega : t<16),rim (by omega : f.W+t-4<f.W) (by omega)]
  grind -ring (splits := 45) only

theorem midSecond (h : t<4) :
    f.B (j+1) 1 t ↔ f.U (j+1) 1 t ∧ ¬f.C j 0 (f.W+t-4) ∧ ¬f.D j (f.W+t-4) := by
  have := f.geo
  unfold U C B D
  simp only [small (by omega : t<16),rim (by omega : f.W+t-4<f.W) (by omega)]
  grind -ring (splits := 45) only

theorem midOther (h : t<4) (a : 2≤l) (b : f.cell l t) :
    f.B (j+1) l t ↔ f.U (j+1) l t ∧ ¬f.C j (l-1) (f.W+t-4) ∧ ¬f.C j (l-2) (f.W+t-4) := by
  have := f.geo
  unfold cell at b
  unfold U C B
  simp only [small (by omega : t<16),rim (by omega : f.W+t-4<f.W) (by omega)]
  grind -ring (splits := 45) only

theorem prev (f : Ripple) (h : 0<l) : (l-1)*f.W+f.W=l*f.W := by
  rw [← Nat.succ_mul, show (l-1).succ=l by omega]

theorem nextMid (r : f.Correct j) (s : f.AOK (j+1)) : f.BOK (j+1) := by
  intro l t h
  have := f.geo
  have e : (j+1)*f.H=j*f.H+f.H := by rw [Nat.succ_mul]
  have a := f.moveLaw ((j+1)*f.H+f.a+(l*f.W+t))
  rw [show (j+1)*f.H+f.a+(l*f.W+t)-f.a=(j+1)*f.H+(l*f.W+t) by omega,
      show (j+1)*f.H+f.a+(l*f.W+t)-f.b=j*f.H+2*f.a+f.W+(l*f.W+t) by omega,
      show (j+1)*f.H+f.a+(l*f.W+t)-f.c=j*f.H+2*f.a+(l*f.W+t) by omega] at a
  simp only [and_iff_right (by omega : f.a≤(j+1)*f.H+f.a+(l*f.W+t)),
      and_iff_right (by omega : f.b≤(j+1)*f.H+f.a+(l*f.W+t)),
      and_iff_right (by omega : f.c≤(j+1)*f.H+f.a+(l*f.W+t))] at a
  rw [← Classical.not_not (a:=f.O _),a,not_or,not_or,s _ _ h]
  have hc := h; unfold cell at hc
  symm
  by_cases z : 4≤t
  · rw [show j*f.H+2*f.a+f.W+(l*f.W+t)=j*f.H+f.c+(l*f.W+(t-4)) by omega,
        r.Crow _ _ (by unfold cell;omega)]
    by_cases b : l=0
    · subst l
      rw [show j*f.H+2*f.a+(0*f.W+t)=j*f.H+f.b+(t-4) by rw [Nat.zero_mul];omega,r.Drow _ (by omega)]
      exact midStart z h.1
    have := prev (f:=f) (by omega : 0<l)
    rw [show j*f.H+2*f.a+(l*f.W+t)=j*f.H+f.c+((l-1)*f.W+(t-4)) by omega,
      r.Crow _ _ (by unfold cell;omega)]
    exact midFar z (by omega) h
  by_cases b : l=0
  · subst l
    rw [Nat.zero_mul,Nat.zero_add,
      show j*f.H+2*f.a+f.W+t=j*f.H+f.b+(f.W+t-4) by omega,r.Drow _ (by omega),r.Xrow _ (by omega)]
    exact midHead (t:=t) (by omega)
  have := prev (f:=f) (by omega : 0<l)
  rw [show j*f.H+2*f.a+f.W+(l*f.W+t)=j*f.H+f.c+((l-1)*f.W+(f.W+t-4)) by omega,
        r.Crow _ _ (by unfold cell;omega)]
  by_cases b1 : l=1
  · subst l
    rw [show j*f.H+2*f.a+(1*f.W+t)=j*f.H+f.b+(f.W+t-4) by rw [Nat.one_mul];omega,r.Drow _ (by omega)]
    exact midSecond (t:=t) (by omega)
  have h2 := prev (f:=f) (by omega : 0<l-1)
  rw [show l-1-1=l-2 by omega] at h2
  rw [show j*f.H+2*f.a+(l*f.W+t)=j*f.H+f.c+((l-2)*f.W+(f.W+t-4)) by omega,
        r.Crow _ _ (by unfold cell;omega)]
  exact midOther (by omega) (by omega) h

end Wedge.Ripple

