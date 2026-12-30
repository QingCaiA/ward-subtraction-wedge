import RippleRight
namespace Wedge.Ripple
set_option maxHeartbeats 3500000
variable {f : Ripple} {j l t i m n : Nat}

def grid (t : Nat) := t=5 ∨ (10≤t ∧ 4≤t%6)
def ua (f : Ripple) (l t : Nat) := grid t ∨ t=0 ∨ t=2 ∨ t=3 ∨ t=8 ∨ (t=14 ∧ l+1=f.k)
def mb (l t : Nat) := grid t ∨ (0<l ∧ t=0) ∨ t=2 ∨ t=8

theorem stableA (z : f.last≤j) (h : f.cell l t) :
    f.O (j*f.H+(l*f.W+t)) ↔ ¬f.ua l t := by
  have := f.geo
  rw [← Classical.not_not (a:=f.O _),(f.rows j).Arow _ _ h]
  unfold U ua grid
  rw [high h.1 (by omega)]
  grind -ring (splits := 45) only

theorem stableB (z : f.last≤j) (h : f.cell l t) :
    f.O (j*f.H+f.a+(l*f.W+t)) ↔ mb l t := by
  have := f.geo
  rw [(f.rows j).Brow _ _ h]
  unfold B mb grid
  rw [high h.1 (by omega)]
  grind -ring (splits := 45) only

theorem stableC (z : f.last≤j+1) (h : f.cell l t)
    (w : f.last≤j ∨ f.a+13≤l*f.W+t+f.W) :
    f.O (j*f.H+f.c+(l*f.W+t)) ↔
      (f.ua l t ∧ ¬(t=10 ∧ l+1=f.k)) := by
  have := f.geo
  have ze : t=14 → l+1=f.k → f.last≤j := by
    intro a b
    have := edge b;omega
  rw [(f.rows j).Crow _ _ h]
  unfold C ua grid
  rw [high h.1 (by omega)]
  grind -ring (splits := 45) only

theorem corner (f : Ripple) :
    f.start=(f.last-1)*f.H+f.c+((f.k-1)*f.W+14)+1 ∧
    f.start+f.W=f.last*f.H+13 := by
  have := f.geo
  have h := prev f (l:=f.k) (by omega)
  have k := Nat.succ_mul (f.last-1) f.H
  rw [show (f.last-1).succ=f.last by omega] at k
  unfold start;omega

theorem steady (ht : t<f.H) (z : f.last≤j+1)
    (w : f.last≤j ∨ f.H+13≤t+f.W) :
    f.O ((j+1)*f.H+t) = f.O (j*f.H+t) := by
  have := f.geo
  apply propext
  by_cases a : t<f.a
  · obtain ⟨l,i,b,rfl⟩ := locate a
    rw [stableA z b,stableA (by omega) b]
  by_cases b : t<2*f.a
  · obtain ⟨l,i,h,k⟩ := locate (by omega : t-f.a<f.a)
    rw [show t=f.a+(l*f.W+i) by omega,← Nat.add_assoc,← Nat.add_assoc _ f.a,
      stableB z h,stableB (by omega) h]
  by_cases c : t<f.b
  · rw [show t=2*f.a+(t-2*f.a) by omega,← Nat.add_assoc,← Nat.add_assoc _ (2*f.a),
      (f.rows _).Xrow _ (by omega),(f.rows j).Xrow _ (by omega)]
    unfold X;omega
  by_cases d : t<f.c
  · rw [show t=f.b+(t-f.b) by omega,← Nat.add_assoc,← Nat.add_assoc _ f.b,
      (f.rows _).Drow _ (by omega),(f.rows j).Drow _ (by omega)]
    unfold D
    rw [high (by omega : t-f.b<f.W) (by omega), high (by omega : t-f.b<f.W) (by omega)]
    grind -ring (splits := 30) only
  obtain ⟨l,i,h,k⟩ := locate (by omega : t-f.c<f.a)
  rw [show t=f.c+(l*f.W+i) by omega,← Nat.add_assoc,← Nat.add_assoc _ f.c,
      stableC (by omega) h (.inl z), stableC z h (by omega)]

theorem sharp (f : Ripple) : Period f.O f.start f.H ∧ 0<f.start ∧
    f.O (f.start-1+f.H) ∧ ¬f.O (f.start-1) := by
  have := f.geo
  have h := f.corner
  have k := Nat.succ_mul (f.last-1) f.H
  rw [show (f.last-1).succ=f.last by omega] at k
  refine ⟨?_,by omega,?_⟩
  · intro n g
    let j := n/f.H
    let t := n%f.H
    have eq : j*f.H+t=n := Nat.div_add_mod' _ _
    have b : t<f.H := Nat.mod_lt _ (by omega)
    have v : f.last≤j+1 := by
      have : f.last-1≤j := (Nat.le_div_iff_mul_le (by omega : 0<f.H)).mpr (by omega)
      omega
    have y : f.last≤j ∨ f.H+13≤t+f.W := by
      by_cases x : f.last≤j
      · exact .inl x
      rw [show j=f.last-1 by omega] at eq
      omega
    rw [show n+f.H=(j+1)*f.H+t by rw [Nat.succ_mul];omega,steady b v y,eq]
  have d := penult (by omega : 14<f.W)
  have e : f.start-1=(f.last-1)*f.H+f.c+((f.k-1)*f.W+14) := by omega
  rw [show f.start-1+f.H=f.last*f.H+f.c+((f.k-1)*f.W+14) by omega,e,
    (f.rows f.last).Crow _ _ d,(f.rows (f.last-1)).Crow _ _ d]
  unfold C
  simp only [small (by omega : 14<16)]
  grind -ring (splits := 30) only

theorem onset {p q Q : Nat} (e : Exact f.a f.b f.c p q Q) :
    p ∣ f.H ∧ q=f.start := by
  have := f.geo
  obtain ⟨per,pos,y,n⟩ := f.sharp
  obtain ⟨d,l⟩ := ((e.2 _ _ (by omega : 0<f.H)).1).mp per
  refine ⟨d,?_⟩
  by_cases a : q<f.start
  · have r : Period f.O (f.start-1) f.H := ((e.2 _ _ (by omega : 0<f.H)).1).mpr ⟨d,by omega⟩
    exact False.elim (n (by rwa [r _ (Nat.le_refl _)] at y))
  omega

end Wedge.Ripple

