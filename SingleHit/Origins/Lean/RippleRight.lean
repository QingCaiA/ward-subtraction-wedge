import RippleRim
import RippleLeft
namespace Wedge.Ripple
set_option maxHeartbeats 3500000
variable {f : Ripple} {j l t i m n : Nat}

theorem innerRight (a : l+1<f.k) (_b : t+4<f.W) :
    f.C j l t ↔ ¬f.B j (l+1) (t+4) ∧ f.U j (l+1) t ∧ f.U j l t := by
  have := f.geo
  unfold C U B
  by_cases z : t<12
  · simp only [small (by omega : t+4<16), small (by omega : t<16)]
    grind -ring (splits := 50) only
  have z : 4≤t%6 → (t+4)%6<4 := by omega
  unfold regular
  grind -ring (splits := 50) only

theorem edgeRight (a : l+1=f.k) (b : 2≤t) (c : t<f.W) :
    f.C j l t ↔ ¬f.D j (t-2) ∧ ¬f.B j 0 (t-2) ∧ f.U j l t := by
  have := f.geo
  unfold C U D B
  by_cases z : t<16
  · simp only [small z,small (by omega : t-2<16)]
    grind -ring (splits := 55) only
  have z : 4≤t%6 → (t-2)%6<4 := by omega
  unfold regular
  grind -ring (splits := 50) only

theorem finalRow (w : f.AOK j) (y : f.BOK j) (x : f.XOK j) (z : f.DOK j) :
    f.COK j := by
  intro l t h
  have := f.geo
  have a := f.moveLaw (j*f.H+f.c+(l*f.W+t))
  rw [show j*f.H+f.c+(l*f.W+t)-f.c=j*f.H+(l*f.W+t) by omega,
      and_iff_right (by omega : f.a≤j*f.H+f.c+(l*f.W+t)),
      and_iff_right (by omega : f.b≤j*f.H+f.c+(l*f.W+t)),
      and_iff_right (by omega : f.c≤j*f.H+f.c+(l*f.W+t))] at a
  rw [← Classical.not_not (a:=f.O _),a,not_or,not_or,w _ _ h]
  symm
  unfold cell at h
  by_cases q : l+1<f.k
  · rw [show j*f.H+f.c+(l*f.W+t)-f.b=j*f.H+((l+1)*f.W+t) by rw [Nat.succ_mul];omega,
        w _ _ ⟨h.1,.inl q⟩]
    by_cases b : t+4<f.W
    · rw [show j*f.H+f.c+(l*f.W+t)-f.a=j*f.H+f.a+((l+1)*f.W+(t+4)) by rw [Nat.succ_mul];omega,
          y _ _ ⟨b,.inl q⟩]
      exact innerRight q b
    by_cases g : l+2<f.k ∨ t+4-f.W<2
    · rw [show j*f.H+f.c+(l*f.W+t)-f.a=j*f.H+f.a+((l+2)*f.W+(t+4-f.W)) by
            rw [Nat.succ_mul,Nat.succ_mul];omega, y _ _ (by unfold cell;omega)]
      unfold C U B
      simp only [rim h.1 (by omega),small (by omega : t+4-f.W<16)]
      grind -ring (splits := 50) only
    have h1 := edge (f:=f) (l:=l+1) (by omega)
    rw [Nat.succ_mul] at h1
    rw [show j*f.H+f.c+(l*f.W+t)-f.a=j*f.H+2*f.a+(t+2-f.W) by omega,x _ (by omega)]
    unfold C U X
    simp only [rim h.1 (by omega)]
    grind -ring (splits := 50) only
  by_cases g : l=f.k
  · rw [show j*f.H+f.c+(l*f.W+t)-f.a=j*f.H+f.b+(f.W+t-2) by rw [g];omega,
        show j*f.H+f.c+(l*f.W+t)-f.b=j*f.H+f.a+(0*f.W+(f.W+t-2)) by rw [Nat.zero_mul,g];omega,
        z _ (by omega),y _ _ (first (by omega))]
    unfold C U D B
    simp only [small (by omega : t<16),rim (by omega : f.W+t-2<f.W) (by omega)]
    grind -ring (splits := 50) only
  have d : l+1=f.k := by omega
  have := edge d
  by_cases b : t<2
  · rw [show j*f.H+f.c+(l*f.W+t)-f.a=j*f.H+2*f.a+(t+2) by omega,
        show j*f.H+f.c+(l*f.W+t)-f.b=j*f.H+(f.k*f.W+t) by omega,
        x _ (by omega),w _ _ (by unfold cell;omega)]
    unfold C U X regular
    grind -ring (splits := 50) only
  rw [show j*f.H+f.c+(l*f.W+t)-f.a=j*f.H+f.b+(t-2) by omega,
      show j*f.H+f.c+(l*f.W+t)-f.b=j*f.H+f.a+(0*f.W+(t-2)) by rw [Nat.zero_mul];omega,
      z _ (by omega),y _ _ (first (by omega))]
  exact edgeRight d (by omega) h.1

theorem rows (f : Ripple) (j : Nat) : f.Correct j := by
  induction j with
  | zero => exact f.zero
  | succ j ih =>
    have a := nextLeft ih
    have b := nextMid ih a
    have x := nextCap ih b
    have d := nextRim ih a b
    exact ⟨a,b,x,d,finalRow a b x d⟩

end Wedge.Ripple

