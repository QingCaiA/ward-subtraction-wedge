import AxisStart

namespace Wedge.Fan
variable (f : Fan) {p q Q : Nat}

theorem phase (n : Nat) (l : f.endRow*f.H≤n)
    (x : f.O n ∧ ¬f.O (n+(f.a+f.b))) : n%f.H<f.W := by
  have := f.geo
  let m := n/f.H
  let i := n%f.H
  have h : i<f.H := Nat.mod_lt _ (by omega)
  have e : m*f.H+i=n := Nat.div_add_mod' _ _
  have u : f.endRow≤m := (Nat.le_div_iff_mul_le (by omega : 0<f.H)).mpr l
  by_cases k : i<f.W
  · exact k
  have a := f.sharp.1 n (Nat.le_trans f.startLe l)
  have b : f.O ((m+1)*f.H+i) := by rw [Nat.succ_mul,show m*f.H+f.H+i=n+f.H by omega,a];exact x.1
  have c := contain (by omega : f.endRow≤m+1) (by omega : f.W≤i) h b
  apply False.elim
  apply x.2
  rwa [Nat.succ_mul,show m*f.H+f.H+i-f.W=n+(f.a+f.b) by omega] at c

theorem commonStart (e : Exact f.a f.b f.c p q Q) : p ∣ f.H ∧ q=f.start := by
  have := f.geo
  obtain ⟨per,hq,last⟩ := f.sharp
  obtain ⟨d,l⟩ := ((e.2 _ _ (by omega : 0<f.H)).1).mp per
  have q0 : q=f.start := by
    by_cases a : q<f.start
    · exact False.elim (last (((e.2 (f.start-1) _ (by omega : 0<f.H)).1).mpr ⟨d,by omega⟩ _ (Nat.le_refl _)))
    omega
  exact ⟨d,q0⟩

theorem periodFromMark (e : Exact f.a f.b f.c p q Q)
    (k : ∀ j, ∃ i, f.O (j*f.H+i) ∧ ¬f.O (j*f.H+i+(f.a+f.b))) : p=f.H := by
  have := f.geo
  refine Nat.dvd_antisymm (f.commonStart e).1 ?_
  have y : Period f.O q p := ((e.2 q p e.1).1).mpr ⟨Nat.dvd_refl _,by omega⟩
  let j := f.endRow+q
  obtain ⟨i0,a,b⟩ := k j
  let t := j*f.H+i0
  have z : f.endRow*f.H≤t ∧ q≤t := by
    have k := Nat.le_mul_of_pos_right q (by omega : 0<f.H)
    unfold t j
    rw [Nat.add_mul]
    omega
  refine Play.shortArc (n:=t) (W:=f.W) (by omega) ?_
  intro i
  apply f.phase _ (by omega)
  rw [Nat.add_right_comm t (i*p), y.mul i t z.2, y.mul i _ (by omega)]
  exact ⟨a,b⟩

def interior (f : Fan) := 2*f.x+f.s<f.r ∨ (3≤f.h ∧ 0<f.s)

theorem identify (u : f.interior) (e : Exact f.a f.b f.c p q Q) :
    p=f.H ∧ q=f.start := by
  refine ⟨f.periodFromMark e ?_,(f.commonStart e).2⟩
  intro j
  rcases u with a|⟨a,b⟩
  · exact ⟨_,f.earlyMark j a⟩
  exact ⟨_,f.marked j a b⟩

theorem answer (f : Fan) (u : f.interior) :
    ∃ Q, Stretch.Classified f.a f.b f.c f.H f.start Q ∧
    Road.Once f.a f.b f.c f.H f.H ∧
    ∀ s d, 0<d →
      (Period (loss f.a f.b f.c) s d ↔ f.H ∣ d ∧ f.start≤s) ∧
      (Period (nim f.a f.b f.c) s d ↔ f.H ∣ d ∧ Q≤s) := by
  have := f.geo
  have z := (finiteClassification f.a f.b f.c f.domain.1).1
  have w := f.identify u z
  rw [w.1,w.2] at z
  have r := Stretch.named f.domain.1 z (.inr (.inl rfl))
  obtain ⟨u,_,v⟩ := r.2.2.2.2
  exact ⟨_,r,.inr (.inl ⟨rfl,Nat.dvd_refl _,mt u.mp (by omega),mt v.mp (by omega)⟩),z.2⟩

end Wedge.Fan

