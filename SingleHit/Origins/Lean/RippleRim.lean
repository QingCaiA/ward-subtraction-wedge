import RippleMid
namespace Wedge.Ripple
set_option maxHeartbeats 3500000
variable {f : Ripple} {j l t i m n : Nat}

theorem nextCap (r : f.Correct j) (s : f.BOK (j+1)) : f.XOK (j+1) := by
  intro t h
  have := f.geo
  have e : (j+1)*f.H=j*f.H+f.H := by rw [Nat.succ_mul]
  have a := f.moveLaw ((j+1)*f.H+2*f.a+t)
  rw [show (j+1)*f.H+2*f.a+t-f.a=(j+1)*f.H+f.a+(0*f.W+t) by rw [Nat.zero_mul];omega,
      and_iff_right (by omega : f.a≤(j+1)*f.H+2*f.a+t),
      and_iff_right (by omega : f.b≤(j+1)*f.H+2*f.a+t),
      and_iff_right (by omega : f.c≤(j+1)*f.H+2*f.a+t),s _ _ (first (by omega))] at a
  rw [← Classical.not_not (a:=f.O _),a]
  have := prev f (l:=f.k) (by omega)
  by_cases g : t<2
  · have pr := prev f (l:=f.k-1) (by omega)
    rw [show f.k-1-1=f.k-2 by omega] at pr
    rw [show (j+1)*f.H+2*f.a+t-f.b=j*f.H+f.c+((f.k-1)*f.W+(f.W+t-2)) by omega,
        show (j+1)*f.H+2*f.a+t-f.c=j*f.H+f.c+((f.k-2)*f.W+(f.W+t-2)) by omega,
        r.Crow _ _ (penult (by omega)), r.Crow _ _ (by unfold cell;omega)]
    unfold X B C
    simp only [small (by omega : t<16),rim (by omega : f.W+t-2<f.W) (by omega)]
    grind -ring (splits := 40) only
  rw [show (j+1)*f.H+2*f.a+t-f.b=j*f.H+f.c+(f.k*f.W+(t-2)) by omega,
      show (j+1)*f.H+2*f.a+t-f.c=j*f.H+f.c+((f.k-1)*f.W+(t-2)) by omega,
      r.Crow _ _ (by unfold cell;omega), r.Crow _ _ (penult (by omega))]
  unfold X B C regular
  grind -ring (splits := 40) only

theorem insideRim (h : t+4<f.W) : f.D (j+1) t ↔
    ¬f.B (j+1) 0 (t+4) ∧ f.U (j+1) 0 t ∧ ¬f.C j (f.k-1) (t+2) := by
  have := f.geo
  unfold D B U C
  by_cases x : t<12
  · simp only [small (by omega : t+4<16), small (by omega : t+2<16), small (by omega : t<16)]
    grind -ring (splits := 60) only
  have a : 4≤t%6 → (t+4)%6<4 ∧ (t+2)%6<4 := by omega
  unfold regular
  grind -ring (splits := 50) only

theorem nextRim (r : f.Correct j) (s : f.AOK (j+1)) (y : f.BOK (j+1)) : f.DOK (j+1) := by
  intro t h
  have := f.geo
  have e : (j+1)*f.H=j*f.H+f.H := by rw [Nat.succ_mul]
  have a := f.moveLaw ((j+1)*f.H+f.b+t)
  rw [show (j+1)*f.H+f.b+t-f.b=(j+1)*f.H+(0*f.W+t) by rw [Nat.zero_mul];omega,
      and_iff_right (by omega : f.a≤(j+1)*f.H+f.b+t),
      and_iff_right (by omega : f.b≤(j+1)*f.H+f.b+t),
      and_iff_right (by omega : f.c≤(j+1)*f.H+f.b+t)] at a
  rw [← Classical.not_not (a:=f.O _),a,not_or,not_or,s _ _ (first h)]
  have := prev f (l:=f.k) (by omega)
  symm
  by_cases z : t+4<f.W
  · rw [show (j+1)*f.H+f.b+t-f.a=(j+1)*f.H+f.a+(0*f.W+(t+4)) by rw [Nat.zero_mul];omega,
        show (j+1)*f.H+f.b+t-f.c=j*f.H+f.c+((f.k-1)*f.W+(t+2)) by omega,
        y _ _ (first z),r.Crow _ _ (penult (by omega))]
    exact insideRim z
  rw [show (j+1)*f.H+f.b+t-f.a=(j+1)*f.H+f.a+(1*f.W+(t+4-f.W)) by rw [Nat.one_mul];omega,
      y _ _ (by unfold cell;omega)]
  by_cases b : t+2<f.W
  · rw [show (j+1)*f.H+f.b+t-f.c=j*f.H+f.c+((f.k-1)*f.W+(t+2)) by omega,
        r.Crow _ _ (penult b)]
    unfold D B U C
    simp only [rim h (by omega),rim b (by omega),small (by omega : t+4-f.W<16)]
    grind -ring (splits := 50) only
  rw [show (j+1)*f.H+f.b+t-f.c=j*f.H+f.c+(f.k*f.W+(t+2-f.W)) by omega,
      r.Crow _ _ (by unfold cell;omega)]
  unfold D B U C
  simp only [rim h (by omega),small (by omega : t+4-f.W<16), small (by omega : t+2-f.W<16)]
  grind -ring (splits := 50) only

end Wedge.Ripple

