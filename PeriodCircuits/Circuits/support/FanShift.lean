import FanData
namespace Wedge.Fan

variable {f : Fan} {i v m j k : Nat}

theorem before (l : i<f.z) :
    (f.U m i ↔ f.first i ∧ f.T+f.k+1≤m) ∧
    (f.B m i ↔ f.first i ∧ f.T+f.k+1≤m) ∧
    (f.D m i ↔ f.first i ∧ f.T+f.k+1≤m) := by
  have := f.geo
  have x : ¬f.band m i := fun b => by have := bandLow b;omega
  have a : ¬f.second i := by unfold second;omega
  have b : ¬f.trim i := by unfold trim;omega
  simp only [B,U,D,x,a,b,false_and,not_false_eq_true,and_true,or_false,false_or]

theorem wrap (l : f.z≤i) : f.V j (i-f.z) ↔ f.B (j+f.k) i := by
  have := f.geo
  unfold V B U D
  by_cases h : i<f.r
  · rw [narrowBand (i:=i) (m:=j+f.k) (by omega : i+f.x<3*f.r)]
    unfold first second trim
    grind -ring only
  rw [bandNext (by omega : f.r≤i),show i-f.z-f.x=i-f.r by omega]
  unfold first second trim
  grind -ring only

theorem wrapEnd (l : i<f.z) :
    f.V j (f.W+i-f.z) ↔ f.first i ∧ f.T+1≤j+1 := by
  have := f.geo
  have E : f.x≤f.W+i-f.z := by omega
  unfold V
  rw [or_iff_right (by omega : ¬(f.W+i-f.z<f.x ∧ _)),and_iff_right E]
  have high : ¬f.first (f.W+i-f.z-f.x) := by unfold first;omega
  rw [or_iff_left (fun z => high z.1)]
  unfold first
  constructor
  · rintro ⟨n,_,u,v,w⟩
    have e : f.h≤n := by
      by_cases p : n<f.h
      · have y := Nat.mul_le_mul_right f.r (show n+1≤f.h by omega)
        rw [Nat.succ_mul] at y;omega
      omega
    have := Nat.mul_le_mul_right f.r e
    have := Nat.mul_le_mul_right f.k e
    omega
  intro a
  exact ⟨f.h,by omega,by omega,by omega,by omega⟩

theorem wrapFar (l : i<f.z) (lo : f.first i) : ¬f.V j (f.W+i+f.x-f.z) := by
  have := f.geo
  unfold first at lo
  unfold V
  rintro (x|⟨_,b|b⟩)
  · omega
  · have := bandHigh b (by omega);omega
  unfold first at b;omega

theorem above (l : f.W≤i) (hi : i<f.W+f.x) : ¬f.B m i := by
  have := f.geo
  rintro ⟨(b|b)|b,_⟩
  · have := bandHigh b hi;omega
  · unfold first at b;omega
  unfold second at b;omega

theorem mainGrow (f : Fan) (m i : Nat) :
    f.U (m+1) i ↔ f.D m i ∨ f.B m i ∨ f.B (m+1) i := by
  have := f.geo
  constructor
  · intro x
    by_cases e : f.trim i ∧ f.T+f.k+2≤m+1
    · left
      unfold trim at e
      exact .inl ((narrowBand (by omega)).mpr (.inl (by omega)))
    exact .inr (.inr ⟨x,e⟩)
  rintro (d|b|b)
  · exact moreU (by omega : m≤m+1) (.inl d)
  · exact moreU (by omega) b.1
  exact b.1

theorem shadow (l : f.x≤i) (u : f.U (m+1) i) :
    f.D m (i-f.x) ↔ f.trim i ∧ f.T+f.k+2≤m+1 := by
  have := f.geo
  by_cases h : i<2*f.r
  · unfold U D at u
    unfold D
    rw [narrowBand (by omega)] at u
    rw [narrowBand (by omega)]
    unfold first second at u
    unfold first trim
    grind -ring only
  have a : f.band (m+1) i := by
    unfold U D first second at u
    grind -ring only
  refine iff_of_false ?_ (by unfold trim;omega)
  rintro (b|b)
  · exact bandApart b a (by omega) (by omega)
  unfold first at b
  omega

theorem moreD (l : m≤j) (x : f.D m i) : f.D j i := by
  rcases x with h|h
  · exact .inl (higher l h)
  exact .inr ⟨h.1,by have := h.2;omega⟩

theorem shortD (l : f.x≤i) (x : f.V j i) : f.D j (i-f.x) := by
  rcases x with h|⟨_,h|h⟩
  · omega
  · exact .inl h
  exact .inr ⟨h.1,by have := h.2;omega⟩

theorem flank (d : f.D m i) (l : m+1≤k) : ¬f.B k (i+f.x) := by
  have := f.geo
  intro b
  by_cases h : i<2*f.r
  · unfold D at d
    unfold B U D at b
    rw [narrowBand (by omega)] at d
    rw [narrowBand (by omega)] at b
    unfold first at d
    unfold first second trim at b
    grind -ring only
  obtain ⟨b,_⟩ := b
  unfold D first at d
  unfold U D first second at b
  have a : f.band m i := by grind -ring only
  have v : f.band k (i+f.x) := by grind -ring only
  exact bandApart a v (by omega) (by omega)

theorem lateFlank (a : f.second i) (l : f.endRow≤m) (t : m≤k) :
    f.B k (i+f.x) := by
  have := f.geo
  unfold second at a
  refine ⟨.inl (.inl ((narrowBand (by omega)).mpr (.inr (by omega)))),?_⟩
  unfold trim;omega

theorem avoid (d : f.D m i) (l : f.z≤i) : ¬f.B k (i-f.z) := by
  have := f.geo
  have v : f.band m i := d.resolve_right (by unfold first;omega)
  rintro ⟨(b|b)|b,_⟩
  · exact bandApart b v (by omega) (by omega)
  · unfold first at b
    rw [narrowBand (by omega)] at v
    omega
  unfold second at b
  obtain ⟨n,_,_,u,w⟩ := v
  by_cases h : n≤2
  · have := Nat.mul_le_mul_right f.r h;omega
  have := Nat.mul_le_mul_right f.r (show 3≤n by omega);omega

end Wedge.Fan

