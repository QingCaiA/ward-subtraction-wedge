import WheelStop
namespace Wedge.Wheel
variable {f : Wheel} {j i l t n p q Q : Nat}

/-- An actual pair at spacing x, including in the transient. -/
theorem shortPair (g : f.Clear) (u : f.O n) (v : f.O (n+f.x)) :
    n%f.H<f.a := by
  have := f.geo
  let m := n/f.H
  let r := n%f.H
  have e : m*f.H+r=n := Nat.div_add_mod' _ _
  have hi : r<f.H := Nat.mod_lt _ (by omega)
  change r<f.a
  by_cases h : r<f.a
  · exact h
  exfalso
  have z := rowLaw g m
  by_cases s : r<2*f.a
  · let k := r-f.a
    have d : f.D m k := ((z.mid k (by unfold k;omega)).mp
      (by rwa [show m*f.H+f.a+k=n by unfold k;omega])).2
    exact g.apart d (((z.mid (k+f.x) (g.edge d)).mp
      (by rwa [show m*f.H+f.a+(k+f.x)=n+f.x by unfold k;omega])).2)
  by_cases b : r<f.b
  · have w := (z.rim (r-2*f.a+f.x) (by omega)).mp
      (by rwa [show m*f.H+2*f.a+(r-2*f.a+f.x)=n+f.x by omega])
    unfold Rim M at w
    omega
  by_cases c : r<f.c
  · let k := r-f.b
    have d : f.D m k := by
      have w := (z.rim (k+f.x) (by unfold k;omega)).mp
        (by rwa [show m*f.H+2*f.a+(k+f.x)=n by unfold k;omega])
      rw [Rim,Nat.add_sub_cancel] at w
      exact ((w.resolve_left (by omega)).2).2
    by_cases l : k+f.x<f.W
    · have w := (z.rim (k+f.x+f.x) (by omega)).mp
        (by rwa [show m*f.H+2*f.a+(k+f.x+f.x)=n+f.x by unfold k;omega])
      rw [Rim,Nat.add_sub_cancel] at w
      exact g.apart d ((w.resolve_left (by omega)).2.2)
    exact g.fold d (by unfold k;omega) (by omega) ((z.right _ (by unfold k;omega)).mp
      (by rwa [show m*f.H+f.c+(k+f.x-f.W)=n+f.x by unfold k;omega]))
  have d := (z.right (r-f.c) (by omega)).mp (by rwa [show m*f.H+f.c+(r-f.c)=n by omega])
  exact g.apart d ((z.right _ (g.edge d)).mp
    (by rwa [show m*f.H+f.c+(r-f.c+f.x)=n+f.x by omega]))

def OpenPair (f : Wheel) := ∃ i, i+f.x<f.a ∧ ¬f.D f.a i ∧ ¬f.D f.a (i+f.x)

theorem big (g : f.Clear) (s : f.OpenPair) (e : Exact f.a f.b f.c p q Q) :
    p=f.H := by
  obtain ⟨j,t,l,z⟩ := f.finish
  have := f.geo
  have y : Period f.O q p := ((e.2 q p e.1).1).mpr ⟨Nat.dvd_refl _,by omega⟩
  obtain ⟨i,u,b,d⟩ := s
  let m := f.a+q
  let n := m*f.H+i
  have low : q≤n := by
    have := Nat.le_mul_of_pos_right q (by omega : 0<f.H)
    unfold n m
    rw [Nat.add_mul];omega
  have start (k : Nat) (v : k<f.a) (w : ¬f.D f.a k) : f.O (m*f.H+k) := by
    apply Classical.byContradiction
    intro h
    exact w ((z.fixed l _).mpr ((z.fixed (show j<m by unfold m;omega) _).mp
      (((rowLaw g m).left _ v).mp h)))
  have a1 : f.O n := start i (by omega) b
  have a2 : f.O (n+f.x) := by unfold n;rw [Nat.add_assoc];exact start _ u d
  refine Nat.dvd_antisymm (chosen g z e).1 (Play.shortArc (n:=n) (W:=f.a) (by omega) ?_)
  intro r
  have h := shortPair g (n:=n+r*p) (by rwa [y.mul r n low])
    (by rwa [Nat.add_right_comm,y.mul r (n+f.x) (by omega)])
  omega

theorem smallPair (g : f.Clear) (s : ¬f.OpenPair) (z : f.Finish j t)
    (e : Exact f.a f.b f.c p q Q) : p ∣ f.b+f.c := by
  have := f.geo
  have a := chosen g z e
  have per : Period f.O q f.H := ((e.2 q _ (by omega : 0<f.H)).1).mpr ⟨a.1,by omega⟩
  let N := f.a*f.H+q
  have fp : Period f.O N (f.b+f.c) := by
    apply Period.stepClosed (by omega : 0<f.H) (per.later (by unfold N;omega : q≤N))
    intro n h u
    apply (f.moveLaw.rot.splitPair n u).mpr
    rintro ⟨_,v⟩
    rw [show n+(f.b+f.c)-f.a=n+f.x+f.H by omega,per _ (by unfold N at h;omega)] at v
    have b := shortPair g u v
    let m := n/f.H
    let i := n%f.H
    have lo : f.a≤m := (Nat.le_div_iff_mul_le (by omega : 0<f.H)).mpr (by unfold N at h;omega)
    have eq : m*f.H+i=n := Nat.div_add_mod' _ _
    have k : i<f.a := by unfold i;omega
    have r : i+f.x<f.a := by
      by_cases x : i+f.x<f.a
      · exact x
      have v1 := ((rowLaw g m).mid (i+f.x-f.a) (by omega)).mp
        (by rwa [show m*f.H+f.a+(i+f.x-f.a)=n+f.x by omega])
      have := v1.1
      omega
    have no (y : Nat) (x : y<f.a) (o : f.O (m*f.H+y)) : ¬f.D f.a y :=
      fun v => (((rowLaw g m).left _ x).mpr (more v lo)) o
    exact s ⟨i,r,no _ k (by rwa [eq]),no _ r (by rwa [← Nat.add_assoc,eq])⟩
  exact (((e.2 _ _ (by omega : 0<f.b+f.c)).1).mp fp).1

end Wedge.Wheel
