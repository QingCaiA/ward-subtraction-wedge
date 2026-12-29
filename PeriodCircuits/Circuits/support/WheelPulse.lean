import WheelColor
namespace Wedge.Wheel
variable {f : Wheel} {j i t n N q : Nat}

structure FinalRow (f : Wheel) (j t N q : Nat) : Prop where
  clear : f.Clear
  stop : f.Finish j t
  base : N=(j+1)*f.H
  atQ : q=j*f.H+f.c+t+1

def Pulse (f : Wheel) (j N i : Nat) := i<f.x ∧ f.D (j+1) i ∧ f.G (N+i)=2

theorem Finish.edge (z : f.Finish j t) : t<f.W := by
  have h := z.1
  by_cases l : t<f.W
  · exact l
  have a : f.D (j+1) (t-f.W+f.W) := by rw [Nat.sub_add_cancel (by omega)];exact h.1
  have b := down a
  have k := z.fixed (show j<j+2 by omega) (t-f.W)
  have r := (k.mp b)
  have v := small h.1
  apply False.elim
  have w : f.D j (t-f.W+f.W) := by
    rcases r.2 with d|d|d
    · exact d.2
    · omega
    have := f.geo;omega
  rw [Nat.sub_add_cancel (by omega : f.W≤t)] at w
  exact h.2 w

theorem FinalRow.coord (b : f.FinalRow j t N q) :
    f.H≤N ∧ q+f.a=N+t+1 ∧ t<f.W ∧ q≤N ∧ N=j*f.H+f.H := by
  have := f.geo
  have x := b.base
  rw [Nat.succ_mul] at x
  have := b.stop.edge
  have := b.atQ
  omega

theorem FinalRow.per (b : f.FinalRow j t N q) : Period f.O q f.H :=
  by rw [b.atQ];exact (sharp b.clear b.stop).1

theorem FinalRow.first (b : f.FinalRow j t N q) (l : i<f.a) : ¬f.O (N+i) ↔ f.D (j+1) i := by
  rw [b.base];exact (rowLaw b.clear _).left _ l

theorem FinalRow.second (b : f.FinalRow j t N q) (l : i<f.a) :
    f.O (N+f.a+i) ↔ f.M (j+1) i := by
  rw [b.base];exact (rowLaw b.clear _).mid _ l

theorem FinalRow.rim (b : f.FinalRow j t N q) (l : i<f.W) :
    f.O (N+f.b+i) ↔ f.M (j+1) i := by
  have := f.geo
  rw [b.base, show (j+1)*f.H+f.b+i=(j+1)*f.H+2*f.a+(i+f.x) by omega,
    (rowLaw b.clear _).rim _ (by omega),Rim,Nat.add_sub_cancel]
  grind -ring only

theorem FinalRow.before (b : f.FinalRow j t N q) (h : f.D (j+1) i) (k : t<i) :
    f.G (N+i)=1 := by
  have := f.geo
  have := b.coord
  have x : f.D j i := Classical.byContradiction (fun y => Nat.not_le_of_gt k
    (b.stop.2.1 i ⟨h,y⟩))
  rw [f.pair1 _ (by omega),show N+i-f.a=j*f.H+f.c+i by omega]
  exact ((rowLaw b.clear j).right _ (small x)).mpr x

theorem FinalRow.after (b : f.FinalRow j t N q) (h : f.D (j+1) i) :
    f.G (N+i+f.H)=1 := by
  have := f.geo
  have := b.coord
  rw [f.pair1 _ (by omega),show N+i+f.H-f.a=(j+1)*f.H+f.c+i by rw [Nat.succ_mul];omega]
  exact ((rowLaw b.clear _).right _ (small h)).mpr h

theorem FinalRow.mid (b : f.FinalRow j t N q) (l : i<f.a) :
    f.Bad (N+f.a+i) ↔ f.Pulse j N i := by
  have := f.geo
  have := b.coord
  let n := N+f.a+i
  have k : q+f.a≤n := by unfold n;omega
  have ext (h : f.high n) : i<f.x ∧ f.D (j+1) i := by
    have y := h.2
    rw [show n-f.a=N+i by unfold n;omega,b.first l] at y
    exact ⟨Nat.lt_of_not_ge (fun z => h.1 ((b.second l).mpr ⟨z,y⟩)),y⟩
  by_cases h : f.high n
  · obtain ⟨x,d⟩ := ext h
    have one (m : Nat) (z : m=N ∨ m=N+f.H) : f.G (m+f.a+i-f.b)=1 := by
      rw [f.pair1 _ (by omega)]
      have r : f.D j (i+f.W) := by
        rcases d.2 with y|y|y
        · exact y.2
        · omega
        omega
      rcases z with rfl|rfl
      · rw [show m+f.a+i-f.b-f.a=j*f.H+f.a+(i+f.W) by omega]
        exact ((rowLaw b.clear _).mid _ (by omega)).mpr ⟨by omega,r⟩
      rw [show N+f.H+f.a+i-f.b-f.a=N+f.a+(i+f.W) by omega]
      exact (b.second (by omega)).mpr ⟨by omega,next r⟩
    have h1 := (f.sync b.per k).2.2.mpr h
    change f.Bad n ↔ _
    rw [f.compare3 b.per k h,f.rule3 _ (by unfold n;omega) h,ne_eq,
      f.rule3 _ (by unfold n;omega) h1,show n-f.a=N+i by unfold n;omega,
      show n+f.H-f.a=N+i+f.H by unfold n;omega,b.after d,
      show n+f.H-f.b=N+f.H+f.a+i-f.b by unfold n;omega,one _ (.inr rfl),
      show n-f.b=N+f.a+i-f.b by rfl,one _ (.inl rfl),Pulse]
    grind -ring only
  exact iff_of_false (fun z => h (f.highBad b.per k z)) (fun v =>
    h ⟨fun z => Nat.not_le_of_gt v.1 ((b.second l).mp z).1,by
      rw [show n-f.a=N+i by unfold n;omega,b.first l];exact v.2.1⟩)

end Wedge.Wheel
