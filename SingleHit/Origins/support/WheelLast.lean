import WheelPulse
namespace Wedge.Wheel
variable {f : Wheel} {j i t n N q p Q : Nat}

theorem FinalRow.onRim (b : f.FinalRow j t N q) (l : i<f.W) :
    f.Bad (N+f.b+i) ↔ f.Pulse j N i := by
  have := f.geo
  have := b.coord
  let n := N+f.b+i
  have k : q+f.a≤n := by unfold n;omega
  by_cases h : f.high n
  · have h1 := (f.sync b.per k).2.2.mpr h
    change f.Bad n ↔ _
    rw [f.compare3 b.per k h,f.rule3 _ (by unfold n;omega) h,ne_eq,
      f.rule3 _ (by unfold n;omega) h1,show n-f.b=N+i by unfold n;omega,
      show n+f.H-f.b=N+i+f.H by unfold n;omega,
      show n+f.H-f.a=n-f.a+f.H by unfold n;omega]
    by_cases d : f.D (j+1) i
    · have x : i<f.x := Nat.lt_of_not_ge (fun z => h.1 ((b.rim l).mpr ⟨z,d⟩))
      have y : f.G (n-f.a)=1 := by
        rw [f.pair1 _ (by unfold n;omega),show n-f.a-f.a=N+(i+f.x) by unfold n;omega]
        exact Classical.byContradiction (fun a => b.clear.apart d ((b.first (b.clear.edge d)).mp a))
      have s := (f.sync b.per (show q+f.a≤n-f.a by unfold n;omega)).2.1.mpr y
      rw [s,y,b.after d,Pulse]
      grind -ring only
    have f1 : f.G (N+i)=0 := Classical.byContradiction fun x => d ((b.first (by omega)).mp x)
    have f2 : f.G (N+i+f.H)=0 := (Iff.of_eq (b.per _ (by omega : q≤N+i))).mpr f1
    have z : f.G (n-f.a)=f.G (n-f.a+f.H) := by
      apply Eq.symm
      apply Classical.byContradiction
      intro bad
      have t1 := (b.mid (i:=i+f.x) (by omega)).mp
        (by rwa [show N+f.a+(i+f.x)=n-f.a by unfold n;omega])
      have := t1.1
      omega
    rw [f1,f2,← z,Pulse]
    grind only
  refine iff_of_false (fun z => h (f.highBad b.per k z)) ?_
  rintro ⟨x,d,_⟩
  apply h
  refine ⟨fun a => Nat.not_le_of_gt x ((b.rim l).mp a).1,?_⟩
  rw [show n-f.a=N+f.a+(i+f.x) by unfold n;omega,b.second (by omega)]
  exact fun v => b.clear.apart d v.2

theorem FinalRow.locate (b : f.FinalRow j t N q) (l : q+f.a≤n) (x : f.Bad n) :
    ∃ i, f.Pulse j N i ∧ (n=N+f.a+i ∨ n=N+f.b+i) := by
  have := f.geo
  have := b.coord
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases big : q+f.b+f.a≤n
    · have y := f.relay b.per (show q+f.b≤n-f.a by omega)
        (show f.Bad (n-f.a+f.a) by rwa [Nat.sub_add_cancel (by omega)])
      obtain ⟨i,⟨u,_⟩,e⟩ := ih (n-f.a) (by omega) (by omega) y.1
      have h : n-f.a=N+f.b+i := by omega
      exfalso
      apply y.2
      rw [show n-f.a+f.a=(j+1)*f.H+f.c+(f.a+i-f.W) by rw [Nat.succ_mul];omega]
      exact ((rowLaw b.clear _).right _ (by omega)).mpr (seed (by omega) (by omega))
    by_cases early : n<N+f.a
    · let i := n-N
      have e : n=N+i := by unfold i;omega
      have d : f.D (j+1) i := (b.first (by omega)).mp (by rw [← e];exact (f.highBad b.per l x).1)
      have z := b.before d (by omega)
      rw [← e] at z
      exact False.elim (x ((f.sync b.per l).2.1.mpr z |>.trans z.symm))
    by_cases mid : n<N+2*f.a
    · have e : n=N+f.a+(n-N-f.a) := by omega
      exact ⟨_,(b.mid (i:=n-N-f.a) (by omega)).mp (by rwa [← e]),.inl e⟩
    by_cases k : n<N+f.b
    · exfalso
      apply (f.highBad b.per l x).1
      rw [show n=(j+1)*f.H+2*f.a+(n-N-2*f.a) by rw [Nat.succ_mul];omega]
      exact ((rowLaw b.clear _).rim _ (by omega)).mpr (.inl (by omega))
    have e : n=N+f.b+(n-N-f.b) := by omega
    exact ⟨_,(b.onRim (i:=n-N-f.b) (by omega)).mp (by rwa [← e]),.inr e⟩

theorem FinalRow.nim (b : f.FinalRow j t N q) (e : Exact f.a f.b f.c p q Q)
    (s : Nat) : Q≤s ↔ q+f.a≤s ∧ ∀ i, f.Pulse j N i → N+f.b+i<s := by
  have := f.geo
  have := b.coord
  have a := sharp b.clear b.stop
  rw [← b.atQ] at a
  have v := ((e.2 _ _ (by omega : 0<f.H)).1).mp a.1
  have k : Q≤s ↔ Period f.G s f.H :=
    (((e.2 s _ (by omega : 0<f.H)).2).trans (and_iff_right v.1)).symm
  rw [k]
  constructor
  · intro per
    refine ⟨?_,fun i h => Nat.lt_of_not_ge (fun u => (b.onRim (by have := h.1;omega : i<f.W)).mpr h
      (per _ u))⟩
    by_cases l : q+f.a≤s
    · exact l
    exfalso
    have h := per (q+f.a-1) (by omega)
    have u := f.pair1 (q+f.a-1) (by omega)
    have c := f.pair1 (q+f.a-1+f.H) (by omega)
    rw [h,u,show q+f.a-1+f.H-f.a=q-1+f.H by omega,show q+f.a-1-f.a=q-1 by omega] at c
    exact a.2.2 (propext c.symm)
  rintro ⟨l,k⟩ n h
  apply Classical.byContradiction
  intro y
  obtain ⟨i,u,d⟩ := b.locate (by omega : q+f.a≤n) y
  have := k i u
  omega

end Wedge.Wheel
