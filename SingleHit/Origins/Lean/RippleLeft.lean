import RippleData
namespace Wedge.Ripple
set_option maxHeartbeats 3500000
variable {f : Ripple} {j l t i m n : Nat}


theorem regularShift (a : 16≤t) :
    f.regular j (t-6) ↔ f.regular (j+f.k) t := by
  unfold regular
  rw [show (t-6)/6+1=t/6 by omega, Nat.succ_mul (t/6)]
  grind -ring (splits := 60) only

theorem leftInner (a : l+1<f.k ∨ (l+1=f.k ∧ t<2)) :
    f.U (j+1) l t ↔ f.C j l t ∨ f.B j (l+1) t ∨ f.B j l t := by
  have := f.geo
  unfold U C B regular
  grind -ring (splits := 60) only

theorem leftEnd (a : l+1=f.k) (b : 2≤t) (c : t<6) :
    f.U (j+1) l t ↔ f.C j l t ∨ f.X j (t-2) ∨ f.B j l t := by
  have := f.geo
  unfold U C B X regular
  grind -ring (splits := 60) only

theorem leftRim (a : l+1=f.k) (b : 6≤t) (c : t<f.W) :
    f.U (j+1) l t ↔ f.C j l t ∨ f.D j (t-6) ∨ f.B j l t := by
  have := f.geo
  unfold U C B D
  by_cases z : t<16
  · simp only [small (by omega : t-6<16),small z]
    grind -ring (splits := 60) only
  rw [regularShift (by omega : 16≤t)]
  unfold regular
  grind -ring (splits := 60) only

theorem leftShort (a : l=f.k) (b : t<2) :
    f.U (j+1) l t ↔ f.C j l t ∨ f.D j (f.W+t-6) ∨ f.B j l t := by
  have := f.geo
  unfold U C B D regular
  grind -ring (splits := 60) only

theorem nextLeft (r : f.Correct j) : f.AOK (j+1) := by
  intro l t h
  have := f.geo
  rw [f.moveLaw,Nat.succ_mul,
    show j*f.H+f.H+(l*f.W+t)-f.a=j*f.H+f.c+(l*f.W+t) by omega,
    show j*f.H+f.H+(l*f.W+t)-f.b=j*f.H+f.a+f.W+(l*f.W+t) by omega,
    show j*f.H+f.H+(l*f.W+t)-f.c=j*f.H+f.a+(l*f.W+t) by omega,
    and_iff_right (by omega : f.a≤j*f.H+f.H+(l*f.W+t)),
    and_iff_right (by omega : f.b≤j*f.H+f.H+(l*f.W+t)),
    and_iff_right (by omega : f.c≤j*f.H+f.H+(l*f.W+t)),
    r.Crow _ _ h,r.Brow _ _ h]
  symm
  unfold cell at h
  by_cases b : l+1<f.k ∨ (l+1=f.k ∧ t<2)
  · rw [show j*f.H+f.a+f.W+(l*f.W+t)=j*f.H+f.a+((l+1)*f.W+t) by rw [Nat.succ_mul];omega,
      r.Brow _ _ ⟨h.1,b⟩]
    exact leftInner b
  by_cases z : l=f.k
  · rw [show j*f.H+f.a+f.W+(l*f.W+t)=j*f.H+f.b+(f.W+t-6) by rw [z];omega,
      r.Drow _ (by omega)]
    exact leftShort z (by omega)
  have a : l+1=f.k := by omega
  have := edge a
  by_cases x : t<6
  · rw [show j*f.H+f.a+f.W+(l*f.W+t)=j*f.H+2*f.a+(t-2) by omega,r.Xrow _ (by omega)]
    exact leftEnd a (by omega) x
  rw [show j*f.H+f.a+f.W+(l*f.W+t)=j*f.H+f.b+(t-6) by omega,r.Drow _ (by omega)]
  exact leftRim a (by omega) h.1

end Wedge.Ripple

