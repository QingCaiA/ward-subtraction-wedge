import FanShift
namespace Wedge.Fan
variable {f : Fan} {i v m j k t : Nat}

theorem endClear (l : i<f.z) (lo : f.first i) : ¬f.B j (f.W+i-f.z) := by
  have := f.geo
  unfold first at lo
  rintro ⟨(b|b)|b,_⟩
  · have := bandHigh b (by omega);omega
  · unfold first at b;omega
  unfold second at b;omega

theorem prefixBand (u : f.D m i) (l : i<f.W) : i+f.s<f.W := by
  rcases u with b|b
  · exact bandHigh b (by have := f.geo;omega)
  have := f.geo
  unfold first at b
  omega

theorem afterZ (u : f.D m i) : ¬f.D k (f.z+i) := by
  have := f.geo
  rintro (b|b)
  · rcases u with e|e
    · exact bandApart e b (by omega) (by omega)
    unfold first at e
    rw [narrowBand (by omega)] at b
    omega
  unfold first at b
  omega

theorem earlyV (l : i<f.x) (eq : k=j+f.k) :
    f.D k (f.z+i-f.x) ↔ f.x≤i+f.s ∧ f.T+2≤j+1 := by
  have := f.geo
  rw [(before (by omega : f.z+i-f.x<f.z)).2.2]
  unfold first
  omega

theorem earlyV2 (l : i<f.x) :
    f.D (j+(f.k-1)) (f.z+i-f.x) → f.x≤i+f.s ∧ f.T+2≤j+1 := by
  have := f.geo
  rw [(before (by omega : f.z+i-f.x<f.z)).2.2]
  unfold first
  omega

theorem leading (l : i<f.x) : ¬f.B j i := by
  intro b
  have := highU b.1
  omega

theorem guardBand (b : f.band m i) : ¬f.B m (i+f.x) := by
  have := f.geo
  rintro ⟨(a|a)|a,_⟩
  · exact bandApart b a (by omega) (by omega)
  · have := bandLow b
    unfold first at a; omega
  unfold second at a
  rw [narrowBand (by omega)] at b
  omega

theorem rimFormula (l : f.x≤t) : f.V j t ↔ f.U j (t-f.x) ∧ ¬f.B j t := by
  have := f.geo
  unfold V
  rw [or_iff_right (by omega : ¬(t<f.x ∧ _)),and_iff_right l]
  constructor
  · rintro (b|b)
    · refine ⟨.inl (.inl b),?_⟩
      have v := guardBand b
      rwa [Nat.sub_add_cancel l] at v
    refine ⟨.inl (.inr ⟨b.1,by have := b.2;omega⟩),?_⟩
    intro z
    unfold first at b
    apply z.2
    unfold trim
    omega
  rintro ⟨(b|b)|b,d⟩
  · exact .inl b
  · right
    refine ⟨b.1,?_⟩
    by_cases h : f.T+f.k+2≤j
    · exact h
    unfold first at b
    apply False.elim
    apply d
    exact ⟨.inl (.inl ((narrowBand (by omega)).mpr (.inl (by omega)))),fun z => h z.2⟩
  have x := lateFlank b.1 b.2 (Nat.le_refl _)
  rw [Nat.sub_add_cancel l] at x
  contradiction

theorem rimD (l : f.x≤t) (v : f.V j t) : f.D j (t-f.x) :=
  shortD l v

theorem bandMax (l : f.T≤m) (h : i<f.W+f.x) :
    f.band m i ↔ f.band f.T i := by
  refine ⟨?_,higher l⟩
  intro a
  obtain ⟨n,z,b,_,k,t⟩ := bandEnd a h
  exact ⟨n,b,Nat.mul_le_mul_right _ z,k,t⟩

theorem settled (h : f.endRow≤m) (l : i<f.W+f.x) :
    (f.U m i ↔ f.U f.endRow i) ∧ (f.B m i ↔ f.B f.endRow i) ∧
    (f.D m i ↔ f.D f.endRow i) := by
  have := f.geo
  unfold B U D
  rw [bandMax (by omega : f.T≤m) l,bandMax (by omega : f.T≤f.endRow) l]
  grind -ring only

theorem settledV (h : f.endRow-1≤j) (l : t<f.W+f.x) : f.V j t ↔ f.V f.endRow t := by
  have := f.geo
  unfold V
  rw [bandMax (by omega : f.T≤j) (by omega : t-f.x<f.W+f.x),
      bandMax (by omega : f.T≤f.endRow) (by omega : t-f.x<f.W+f.x)]
  grind -ring only

end Wedge.Fan

