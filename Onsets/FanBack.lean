import FanFront
namespace Wedge.Fan
variable {f : Fan} {j l i v t : Nat}

theorem wall (a : f.AOK j) (b : f.BOK j) (h : f.cell l i) (e : f.D (j+l) i) :
    ¬f.O (j*f.H+f.W+(l*f.W+i)) := by
  have := f.geo
  rcases h with ⟨hi,p|⟨rfl,p⟩⟩
  · by_cases g : l+1=f.k ∧ f.z≤i
    · have m := Nat.succ_mul l f.W
      rw [show l.succ=f.k by omega] at m
      rw [show j*f.H+f.W+(l*f.W+i)=j*f.H+f.a+(0*f.W+(i-f.z)) by
        rw [Nat.zero_mul];omega,b _ _ (firstCell (by omega))]
      exact avoid e g.2
    have z : f.cell (l+1) i := by unfold cell;omega
    rw [show j*f.H+f.W+(l*f.W+i)=j*f.H+((l+1)*f.W+i) by rw [Nat.succ_mul];omega,a _ _ z]
    exact moreU (by omega : j+l≤j+(l+1)) (.inl e)
  have d := ((before p).2.2.mp e).1
  rw [show j*f.H+f.W+(f.k*f.W+i)=j*f.H+f.a+(0*f.W+(f.W+i-f.z)) by
      rw [Nat.zero_mul];omega,b _ _ (firstCell (by omega))]
  exact endClear p d

theorem sideClear (b : f.BOK j) (y : f.VOK j) (h : f.cell l i) (e : f.D (j+l) i) :
    ¬f.O (j*f.H+f.a+f.W+f.x+(l*f.W+i)) := by
  have := f.geo
  rcases h with ⟨hi,p|⟨rfl,p⟩⟩
  · rw [show j*f.H+f.a+f.W+f.x+(l*f.W+i)=j*f.H+f.a+f.W+(l*f.W+(i+f.x)) by omega,
      foldedB b y (by omega) p]
    exact flank e (by omega)
  have d := ((before p).2.2.mp e).1
  rw [show j*f.H+f.a+f.W+f.x+(f.k*f.W+i)=j*f.H+2*f.a+(f.W+i+f.x-f.z) by omega,
    y _ (by omega)]
  exact wrapFar p d

theorem rightRow (a : f.AOK j) (b : f.BOK j) (y : f.VOK j) : f.DOK j := by
  intro l i h
  rw [f.atRight,a _ _ h]
  refine ⟨?_,fun e => ⟨sideClear b y h e,wall a b h e,.inl e⟩⟩
  rintro ⟨d,_,e|e⟩
  · exact e
  have := f.geo
  have h1 := e.1
  unfold second at h1
  have u : l<f.k := by unfold cell at h;omega
  have v := h.1
  rw [show j*f.H+f.a+f.W+f.x+(l*f.W+i)=j*f.H+f.a+f.W+(l*f.W+(i+f.x)) by omega,
      foldedB b y (by omega) u] at d
  exact False.elim (d (lateFlank e.1 e.2 (by omega)))

theorem rowLaw (f : Fan) (j : Nat) : f.Correct j := by
  induction j with
  | zero => exact f.atZero
  | succ j p =>
    have a := nextA p
    have b := nextB p a
    have y := nextV p a b
    exact ⟨a,b,y,rightRow a b y⟩

theorem atA (f : Fan) (j : Nat) (h : f.cell l i) :
    f.O (j*f.H+(l*f.W+i)) ↔ ¬f.U (j+l) i := by
  rw [← (f.rowLaw j).left _ _ h,Classical.not_not]

theorem atB (f : Fan) (j : Nat) (h : f.cell l i) :
    f.O (j*f.H+f.a+(l*f.W+i)) ↔ f.B (j+l) i :=
  (f.rowLaw j).mid _ _ h

theorem atD (f : Fan) (j : Nat) (h : f.cell l i) :
    f.O (j*f.H+f.c+(l*f.W+i)) ↔ f.D (j+l) i :=
  (f.rowLaw j).right _ _ h

theorem steady (l : f.endRow-1≤j) (hi : i<f.H)
    (edge : f.endRow≤j ∨ f.a+f.r+f.z≤i) :
    f.O ((j+1)*f.H+i)=f.O (j*f.H+i) := by
  have := f.geo
  have ok (m v : Nat) (h : f.cell m v) (s : f.endRow≤j ∨ f.r+f.z≤m*f.W+v) :
      (f.U (j+1+m) v ↔ f.U (j+m) v) ∧ (f.B (j+1+m) v ↔ f.B (j+m) v) := by
    have vv : v<f.W+f.x := by have := h.1;omega
    have x := settled (by omega : f.endRow≤j+1+m) vv
    by_cases u : f.endRow≤j+m
    · have z := settled u vv
      exact ⟨x.1.trans z.1.symm,x.2.1.trans z.2.1.symm⟩
    have e : m=0 := by omega
    rw [e,Nat.zero_mul] at s
    unfold B U D second
    rw [bandMax (by omega : f.T≤j+1+m) vv,bandMax (by omega : f.T≤j+m) vv]
    grind -ring only
  by_cases r : i<f.a
  · obtain ⟨m,v,h,rfl⟩ := locate r
    apply propext
    rw [f.atA _ h,f.atA _ h,(ok m v h (by omega)).1]
  by_cases r1 : i<2*f.a
  · obtain ⟨m,v,h,u⟩ := locate (by omega : i-f.a<f.a)
    apply propext
    rw [show i=f.a+(m*f.W+v) by omega,← Nat.add_assoc,← Nat.add_assoc (j*f.H),f.atB _ h,
      f.atB _ h,(ok m v h (by omega)).2]
  by_cases r2 : i<f.c
  · have u : i-2*f.a<f.W+f.x := by omega
    apply propext
    rw [show i=2*f.a+(i-2*f.a) by omega,← Nat.add_assoc,← Nat.add_assoc (j*f.H),
      (f.rowLaw _).rim _ u,(f.rowLaw _).rim _ u,settledV (by omega : f.endRow-1≤j+1) u,
      settledV l u]
  obtain ⟨m,v,h,u⟩ := locate (by omega : i-f.c<f.a)
  have vv : v<f.W+f.x := by have := h.1;omega
  apply propext
  rw [show i=f.c+(m*f.W+v) by omega,← Nat.add_assoc,← Nat.add_assoc (j*f.H),
    f.atD _ h,f.atD _ h]
  unfold D
  rw [bandMax (by omega : f.T≤j+1+m) vv,bandMax (by omega : f.T≤j+m) vv]
  grind -ring only

theorem exactStart (f : Fan) (ps : 0<f.s) : Stretch.Sharp f.O f.onset f.H := by
  have := f.geo
  unfold onset
  let j := f.endRow-1
  let h := f.a+f.r+f.z
  change Period f.O (j*f.H+f.a+f.r+f.z) f.H ∧ _
  refine ⟨?_,by omega,?_⟩
  · intro n lo
    let m := n/f.H
    let i := n%f.H
    have r : i<f.H := Nat.mod_lt _ (by omega)
    have e : m*f.H+i=n := Nat.div_add_mod' _ _
    have l : j≤m := by
      by_cases k : j≤m
      · exact k
      have g := Nat.mul_le_mul_right f.H (by omega : m+1≤j)
      rw [Nat.succ_mul] at g
      omega
    have u : f.endRow≤m ∨ h≤i := by
      by_cases k : f.endRow≤m
      · exact .inl k
      have y : j=m := by unfold j at *;omega
      rw [y] at lo
      unfold h;omega
    rw [show n+f.H=(m+1)*f.H+i by rw [Nat.succ_mul];omega,← e]
    exact steady l r u
  let v := f.r+f.z-1
  have k : f.cell 0 v := firstCell (by unfold v;omega)
  have neg : ¬f.B (j+0) v := by
    unfold B U D
    rw [narrowBand (by unfold v;omega)]
    unfold first j v
    omega
  have pos : f.B (j+1+0) v := by
    refine ⟨.inr ⟨?_,?_⟩,?_⟩
    · unfold second v;omega
    · unfold j;omega
    unfold trim v;omega
  rw [show (f.endRow-1)*f.H+f.a+f.r+f.z-1+f.H=(j+1)*f.H+f.a+(0*f.W+v) by
        rw [Nat.succ_mul,Nat.zero_mul];unfold j v;omega,
      show (f.endRow-1)*f.H+f.a+f.r+f.z-1=j*f.H+f.a+(0*f.W+v) by
        rw [Nat.zero_mul];unfold j v;omega]
  exact fun e => neg ((f.atB _ k).mp (e ▸ (f.atB _ k).mpr pos))

end Wedge.Fan

