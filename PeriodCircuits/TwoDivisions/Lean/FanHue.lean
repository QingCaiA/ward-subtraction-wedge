import FanColor
namespace Wedge.Fan
variable {f : Fan} {j i l t : Nat}

theorem toneA (a : f.late (j+1)) (h : f.cell l i) (k : f.T≤j+l)
    (n : Nat) (e : n=(j+1)*f.H+(l*f.W+i)) (z : 2*f.a+f.b≤n) : f.rule n := by
  intro q
  have := f.geo
  have x := q.1
  have y := q.2
  rw [e,f.atA _ h,Classical.not_not] at x
  rw [show n-f.a=j*f.H+f.c+(l*f.W+i) by rw [Nat.succ_mul] at e;omega,f.atD _ h] at y
  have d := x.resolve_left (fun v => y (prevD a h v k))
  have g := d.1
  unfold second at g
  have v : l<f.k := by unfold cell at h;omega
  have w := f.rowLaw j
  apply f.tested _ z q
  left
  rw [Nat.succ_mul] at e
  constructor
  · rw [show n-2*f.a=j*f.H+f.a+f.W+(l*f.W+(i+f.x)) by omega,
      foldedB w.mid w.rim (by omega) v]
    exact lateFlank d.1 d.2 (by omega)
  left
  rw [show n-f.b=j*f.H+f.a+f.W+(l*f.W+i) by omega,
    foldedB w.mid w.rim (by omega) v]
  rw [show j+l+1=j+1+l by omega]
  exact ⟨x,by unfold trim;omega⟩

theorem toneB (a : f.late (j+1)) (h : f.cell l i)
    (n : Nat) (e : n=(j+1)*f.H+f.a+(l*f.W+i)) (z : 2*f.a+f.b≤n) : f.rule n := by
  intro q
  have := f.geo
  have x := q.1
  have y := q.2
  rw [e,f.atB _ h] at x
  rw [show n-f.a=(j+1)*f.H+(l*f.W+i) by omega,f.atA _ h,Classical.not_not] at y
  obtain ⟨p,c,d⟩ := lowPair a h y x
  have h1 : f.cell l (i-f.x) := by unfold cell at *;omega
  apply f.tested _ z q
  left
  rw [Nat.succ_mul] at e
  rw [show n-2*f.a=j*f.H+f.c+(l*f.W+i) by omega,
    show n-f.b=j*f.H+f.c+(l*f.W+(i-f.x)) by omega,f.atD _ h,f.atD _ h1]
  exact ⟨c,.inl d⟩

theorem lateBand (a : f.late (j+1)) (h : f.cell l i)
    (u : f.U (j+1+l) i) (z : ¬f.B (j+1+l) (i+f.x))
    (w : f.T≤j+l) : f.D (j+l) i :=
  prevD a h (u.resolve_right (fun d => z (lateFlank d.1 d.2 (Nat.le_refl _)))) w

theorem shoulder (a : f.late (j+1)) (h : f.cell l i)
    (k : f.T≤j+l) (b : ¬f.B (j+1+l) (i+f.x)) :
    f.O ((j+1)*f.H+(l*f.W+i)) ∨ f.O (j*f.H+f.c+(l*f.W+i)) := by
  rw [f.atA _ h,f.atD _ h]
  exact Classical.or_iff_not_imp_left.mpr (fun d => lateBand a h (Classical.byContradiction d) b k)

theorem flatRim (s : f.s=0) (h : f.T≤j) (l : f.W≤t) (b : t<f.W+f.x) :
    f.V j t := by
  have := f.geo
  exact .inr ⟨by omega,.inl ⟨f.h,by omega,by omega,by omega,by omega⟩⟩

theorem smallShoulder (a : f.late (j+1)) (t0 : t<f.a) (y : ¬f.O ((j+1)*f.H+2*f.a+t))
    (b : ¬f.O ((j+1)*f.H+f.a+t)) :
    f.O ((j+1)*f.H+t-f.x) ∨ f.O ((j+1)*f.H+t-f.x-f.a) := by
  have := f.geo
  by_cases z : t<f.x
  · rw [(f.rowLaw _).rim _ (by omega)] at y
    exact .inl (smallTail z y)
  obtain ⟨l,i,h,d⟩ := locate (by omega : t-f.x<f.a)
  have p := h.1
  have e : t=l*f.W+i+f.x := by omega
  by_cases oo : f.U (j+1+l) i
  case neg =>
    left
    rw [show (j+1)*f.H+t-f.x=(j+1)*f.H+(l*f.W+i) by omega,f.atA _ h]
    exact oo
  have u : f.T≤j+l := by
    by_cases k : f.T≤j+l
    · exact k
    unfold late at a
    rw [show l=0 by omega,Nat.zero_mul] at e
    have v : t<f.W+f.x := by omega
    rw [(f.rowLaw _).rim _ v] at y
    by_cases w : f.W≤t
    · exact False.elim (y (flatRim (by omega) a.1 w v))
    have k1 : f.cell 0 t := firstCell (by omega)
    rw [show (j+1)*f.H+f.a+t=(j+1)*f.H+f.a+(0*f.W+t) by rw [Nat.zero_mul,Nat.zero_add],
        f.atB _ k1,Nat.add_zero] at b
    rw [show l=0 by omega,Nat.add_zero] at oo
    exact False.elim (y ((rimFormula (by omega : f.x≤t)).mpr
      ⟨by rwa [show t-f.x=i by omega],b⟩))
  have v : ¬f.B (j+1+l) (i+f.x) := by
    by_cases m : i+f.x<f.W
    · have h1 : f.cell l (i+f.x) := by
        unfold cell at *
        by_cases r : l=f.k
        · rw [r] at e;omega
        omega
      rw [show (j+1)*f.H+f.a+t=(j+1)*f.H+f.a+(l*f.W+(i+f.x)) by omega,f.atB _ h1] at b
      exact b
    exact above (by omega) (by omega)
  rw [show (j+1)*f.H+t-f.x=(j+1)*f.H+(l*f.W+i) by omega,
    show (j+1)*f.H+(l*f.W+i)-f.a=j*f.H+f.c+(l*f.W+i) by rw [Nat.succ_mul];omega]
  exact shoulder a h u v

theorem toneC (a : f.late (j+1)) (t0 : t<f.a)
    (n : Nat) (e : n=(j+1)*f.H+2*f.a+t) (z : 2*f.a+f.b≤n) : f.rule n := by
  intro q
  have := f.geo
  have x := q.1
  have y := q.2
  rw [e] at x
  rw [show n-f.a=(j+1)*f.H+f.a+t by omega] at y
  apply f.tested _ z q
  rw [show n-2*f.a=(j+1)*f.H+t by omega,show n-f.b=(j+1)*f.H+t-f.x by omega,
    show n-f.a-f.b=(j+1)*f.H+t-f.x-f.a by omega]
  by_cases b : f.O ((j+1)*f.H+t)
  · exact .inl ⟨b,smallShoulder a t0 x y⟩
  right
  refine ⟨b,?_⟩
  obtain ⟨l,i,h,rfl⟩ := locate t0
  rw [f.atA _ h,Classical.not_not] at b
  rw [f.atB _ h] at y
  obtain ⟨p,c,d⟩ := lowPair a h b y
  have w : f.cell l (i-f.x) := by unfold cell at *;omega
  rw [Nat.succ_mul j f.H] at e ⊢
  rw [show n-3*f.a=j*f.H+f.c+(l*f.W+i) by omega,
    show j*f.H+f.H+(l*f.W+i)-f.x-f.a=j*f.H+f.c+(l*f.W+(i-f.x)) by omega,
    f.atD _ h,f.atD _ w]
  exact ⟨c,d⟩

end Wedge.Fan

