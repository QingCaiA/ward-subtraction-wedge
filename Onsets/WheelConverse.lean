import WheelLaw

namespace Wedge.Wheel
variable {f : Wheel} {i j n t : Nat}

def Visit (f : Wheel) (i : Nat) := ∃ j, f.D j i

theorem Visit.reduce (v : f.Visit i) : f.Visit (i%f.W) := by
  have := f.geo
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : i<f.W
    · rwa [Nat.mod_eq_of_lt k]
    obtain ⟨m,h⟩ := v
    have e : i-f.W+f.W=i := Nat.sub_add_cancel (by omega)
    have d := ih (i-f.W) (by omega) ⟨m+1,down (by rwa [e])⟩
    rwa [← Nat.add_mod_right (i-f.W) f.W,e] at d

theorem Visit.first (k : i<f.r) (l : f.r≤i+f.x) : f.Visit i := by
  have := f.geo
  let a := f.P-f.W-(f.r-i)
  have h : f.Visit a := ⟨1,seed (by unfold a;omega) (by unfold a;omega)⟩
  have d := h.reduce
  have y : f.P/f.W*f.W+f.r=f.P := Nat.div_add_mod' _ _
  rwa [← Nat.add_mod_right a f.W,show a+f.W=f.P/f.W*f.W+i by unfold a;omega,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : i<f.W)] at d

theorem Visit.act (l : f.x≤i) (u : i+f.x<f.W) (z : f.Visit i) :
    f.Visit ((i+f.r)%f.W) := by
  have := f.geo
  obtain ⟨j,h⟩ := z
  let r := f.P-f.W+i
  have v : f.Visit r :=
    ⟨j+1,by rw [Dstep];refine ⟨by unfold r;omega,.inr (.inr ⟨by unfold r;omega,?_⟩)⟩
            rwa [show r+f.W-f.P=i by unfold r;omega]⟩
  have d := v.reduce
  rwa [← Nat.add_mod_right r f.W,show r+f.W=i+f.P by unfold r;omega,← Nat.add_mod_mod i f.P f.W] at d

theorem conflict (p : ∀ j, f.Correct j) (l : i+f.x<f.a)
    (v : f.Visit i) (w : f.Visit (i+f.x)) : False := by
  have := f.geo
  obtain ⟨j,h⟩ := v
  obtain ⟨k,d⟩ := w
  let m := j+k
  have z := ((p m).right i (by omega)).mpr (more h (by unfold m;omega))
  have y := ((p (m+1)).mid _ l).mpr ⟨by omega,more d (by unfold m;omega)⟩
  apply f.moveLaw.rot.push _ z
  rwa [Nat.succ_mul,show m*f.H+f.H+f.a+(i+f.x)=m*f.H+f.c+i+f.b by omega] at y

theorem exactDomain (f : Wheel) : (∀ j, f.Correct j) ↔ f.Clear := by
  refine ⟨?_,rowLaw⟩
  intro p
  refine ⟨f.Visit,fun _ => Visit.first,fun _ => Visit.act,?_⟩
  intro i l v w
  have := f.geo
  apply conflict p (by omega : i+f.x<f.a) v
  by_cases y : i+f.x<f.W
  · rwa [Nat.mod_eq_of_lt y] at w
  rw [Nat.mod_eq_sub_mod (by omega : f.W≤i+f.x),
    Nat.mod_eq_of_lt (by omega : i+f.x-f.W<f.W)] at w
  obtain ⟨j,z⟩ := w
  have x := up z (by omega)
  rw [Nat.sub_add_cancel (by omega : f.W≤i+f.x)] at x
  exact ⟨_,x⟩

end Wedge.Wheel
