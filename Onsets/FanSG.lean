import FanMismatch
namespace Wedge.Fan
variable {f : Fan} {n j i : Nat}

theorem secondCovered (s : f.r≤3*f.x) (a : f.second i) (l : f.endRow-1≤j) :
    f.O (j*f.H+3*f.a+i) := by
  have := f.geo
  unfold second at a
  have h := Nat.succ_mul (f.k-1) f.W
  rw [show (f.k-1).succ=f.k by omega] at h
  let v := f.z+i-f.x
  have z : f.cell (f.k-1) v := by unfold cell v;omega
  rw [show j*f.H+3*f.a+i=j*f.H+f.c+((f.k-1)*f.W+v) by unfold v;omega,f.atD _ z]
  left
  unfold v
  exact ⟨2,by omega,by omega,by omega,by omega⟩

theorem lastHigh (l : 3*f.x<f.r) (j : Nat) :
    f.high (j*f.H+3*f.a+(f.r+f.z-1)) := by
  have := f.geo
  let i := f.r+f.z-1
  let v := f.z+i-f.x
  have r : f.r+f.z=i+1 := by unfold i;omega
  have e : v+f.x=f.z+i := by unfold v;omega
  change f.high (j*f.H+3*f.a+i)
  constructor
  · have h := Nat.succ_mul (f.k-1) f.W
    rw [show (f.k-1).succ=f.k by omega] at h
    by_cases a : v<f.W
    · have z : f.cell (f.k-1) v := by unfold cell;omega
      rw [show j*f.H+3*f.a+i=j*f.H+f.c+((f.k-1)*f.W+v) by omega,f.atD _ z,
        D,narrowBand (by omega)]
      unfold first;omega
    have z : f.cell f.k (v-f.W) := by unfold cell;omega
    rw [show j*f.H+3*f.a+i=j*f.H+f.c+(f.k*f.W+(v-f.W)) by omega,f.atD _ z,
      (before (by omega : v-f.W<f.z)).2.2]
    unfold first;omega
  rw [show j*f.H+3*f.a+i-f.a=j*f.H+2*f.a+i by omega,(f.rowLaw _).rim i (by omega),V,
    narrowBand (by omega)]
  unfold first;omega

def nimStart (f : Fan) :=
  if 0<f.s ∧ 3*f.x<f.r then f.start+2*f.a else f.start+f.a

theorem nimSharp (f : Fan) : Stretch.Sharp f.G f.nimStart f.H := by
  have := f.geo
  obtain ⟨h,r,k⟩ := f.sharp
  unfold nimStart
  split
  next v =>
    refine ⟨?_,by omega,?_⟩
    · intro n l
      apply Classical.byContradiction
      intro u
      exact ((diff2 (by omega : f.start+f.a≤n)).mp u).2 (h _ (by omega))
    apply (diff2 (by omega)).mpr
    constructor
    · have u := lastHigh v.2 (f.endRow-1)
      rw [start,ite_eq_right (by omega : f.s≠0),onset]
      rwa [show (f.endRow-1)*f.H+f.a+f.r+f.z+2*f.a-1=
        (f.endRow-1)*f.H+3*f.a+(f.r+f.z-1) by omega]
    rw [show f.start+2*f.a-1-2*f.a=f.start-1 by omega]
    exact k
  next v =>
    refine ⟨?_,by omega,?_⟩
    · intro n l
      by_cases b : f.s=0
      · exact flatSync b l
      apply Classical.byContradiction
      intro g
      obtain ⟨i,d,w⟩ := lastBand (by omega) l g
      have y := (diff2 l).mp g
      apply y.1.1
      rw [w]
      exact secondCovered (by omega) d (Nat.le_refl _)
    intro eq
    apply k
    have s := f.pair1 (f.start+f.a-1) (by omega)
    have t := f.pair1 (f.start+f.a-1+f.H) (by omega)
    rw [eq,show f.start+f.a-1+f.H-f.a=f.start-1+f.H by omega] at t
    rw [show f.start+f.a-1-f.a=f.start-1 by omega] at s
    exact propext (t.symm.trans s)

theorem solve (f : Fan) :
    region f.a f.b f.c ∧ Exact f.a f.b f.c f.answerP f.start f.nimStart ∧
    f.answerP=hitGcd f.a f.b f.c f.answerP ∧
    (f.interior → f.answerP=f.H ∧ Road.Once f.a f.b f.c f.answerP f.H) ∧
    (¬f.interior → f.answerP ∣ f.a+f.b ∧ f.answerP ∣ f.a+f.c ∧
      (f.answerP ∣ f.b+f.c ↔ f.s=0) ∧ f.nimStart=f.start+f.a) := by
  obtain ⟨h,Q,e,d,x,y⟩ := f.result
  obtain ⟨t,p,z⟩ := f.nimSharp
  have := f.geo
  have b := ((e.2 _ _ (by omega : 0<f.H)).2).mp t
  have q : Q=f.nimStart := by
    by_cases a : Q<f.nimStart
    · exact False.elim (z (((e.2 (f.nimStart-1) f.H (by omega)).2).mpr
        ⟨b.1,by omega⟩ _ (Nat.le_refl _)))
    omega
  rw [q] at e y
  exact ⟨h,e,d,fun u => ⟨(f.identify u e).1,x u⟩,y⟩

end Wedge.Fan

