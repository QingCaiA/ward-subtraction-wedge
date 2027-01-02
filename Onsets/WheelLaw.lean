import WheelRow
namespace Wedge.Wheel
variable {f : Wheel} {i j : Nat}

theorem lowRim (g : f.Clear) (p : f.Correct j) (b : f.Second (j+1))
    (l : i<f.x) : f.O ((j+1)*f.H+2*f.a+i) := by
  have := f.geo
  rw [f.atRim, b _ (by omega),Nat.succ_mul,
    show j*f.H+f.H+i-f.x=j*f.H+f.c+(f.a+i-f.x) by omega,
    p.right _ (by omega),p.right _ (by omega)]
  refine ⟨fun m => by have := m.1;omega,fun d => by have := g.edge d;omega,?_⟩
  intro d
  have y := up d (by omega)
  have := g.edge y
  omega

theorem upperRim (g : f.Clear) (p : f.Correct j) (a : f.First (j+1))
    (b : f.Second (j+1)) (l : i<f.W) :
    f.O ((j+1)*f.H+2*f.a+(i+f.x)) ↔ f.M (j+1) i := by
  have := f.geo
  rw [f.atRim,b _ (by omega),show (j+1)*f.H+(i+f.x)-f.x=(j+1)*f.H+i by omega,
    a _ (by omega),p.right _ (by omega),show f.a+(i+f.x)-f.W-f.x=f.a+i-f.W by omega]
  constructor
  · rintro ⟨_,d,n⟩
    refine ⟨?_,d⟩
    by_cases h : f.x≤i
    · exact h
    cases j with
    | zero =>
      rw [Dstep] at d
      rcases d.2 with h|h|h
      · exact False.elim h.2
      · omega
      exact False.elim h.2
    | succ j => exact False.elim (n (seed (by omega) (by omega)))
  rintro ⟨x,d⟩
  refine ⟨fun h => g.apart d h.2,d,?_⟩
  intro h
  have y := (wrap h (by omega)).2
  rw [show f.a+i-f.W+f.W-f.P=i-f.x by omega] at y
  exact g.apart y (by rwa [Nat.sub_add_cancel x])

theorem rimNext (g : f.Clear) (p : f.Correct j) (a : f.First (j+1))
    (b : f.Second (j+1)) : f.Third (j+1) := by
  intro i l
  by_cases d : i<f.x
  · exact iff_of_true (lowRim g p b d) (.inl d)
  have h := upperRim g p a b (show i-f.x<f.W by omega)
  rw [Nat.sub_add_cancel (by omega : f.x≤i)] at h
  rw [Rim,h,or_iff_right d,and_iff_right (by omega : f.x≤i)]

theorem backWall (g : f.Clear) (a : f.First j) (b : f.Second j) (u : f.Third j)
    (d : f.D j i) :
    ¬f.O (j*f.H+f.W+i) ∧ ¬f.O (j*f.H+f.a+f.W+f.x+i) := by
  have := f.geo
  have h := small d
  by_cases l : i+f.W<f.a
  · have s := up d l
    have e := g.edge s
    rw [show j*f.H+f.W+i=j*f.H+(i+f.W) by omega,a _ l,
      show j*f.H+f.a+f.W+f.x+i=j*f.H+f.a+(i+f.W+f.x) by omega,b _ e]
    exact ⟨s,fun z => g.apart s z.2⟩
  let t := i+f.W-f.a
  have w : ¬f.M j t := by
    rintro ⟨x,v⟩
    have y := (wrap d (by unfold t at *;omega)).2
    exact g.apart y (by rwa [show i+f.W-f.P+f.x=t by unfold t at *;omega])
  rw [show j*f.H+f.W+i=j*f.H+f.a+t by unfold t;omega,b _ (by unfold t;omega),
    show j*f.H+f.a+f.W+f.x+i=j*f.H+2*f.a+(t+f.x) by unfold t;omega,
    u _ (by unfold t;omega),Rim,Nat.add_sub_cancel]
  grind -ring only

theorem rightNext (g : f.Clear) (a : f.First j) (b : f.Second j) (u : f.Third j) :
    f.Last j := by
  intro i l
  rw [f.atRight,a _ l]
  exact ⟨fun h => h.2.2,fun d => ⟨(backWall g a b u d).2,(backWall g a b u d).1,d⟩⟩

theorem rowLaw (g : f.Clear) (j : Nat) : f.Correct j := by
  induction j with
  | zero => exact f.opening
  | succ j p =>
    have a := leftNext p
    have b := midNext g p a
    have u := rimNext g p a b
    exact ⟨a,b,u,rightNext g a b u⟩

end Wedge.Wheel
