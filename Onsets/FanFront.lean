import FanRow

namespace Wedge.Fan
variable {f : Fan} {j l i v t : Nat}

theorem foldedB (b : f.BOK j) (y : f.VOK j)
    (u : v<f.W+f.x) (s : l<f.k) :
    f.O (j*f.H+f.a+f.W+(l*f.W+v)) ↔ f.B (j+l+1) v := by
  have := f.geo
  by_cases h : l+1=f.k ∧ f.z≤v
  · rw [show j*f.H+f.a+f.W+(l*f.W+v)=j*f.H+2*f.a+(v-f.z) by
        have m := Nat.succ_mul l f.W
        rw [show l.succ=f.k by omega] at m
        omega,y _ (by omega),wrap h.2,show j+l+1=j+f.k by omega]
  by_cases hi : v<f.W
  · have z : f.cell (l+1) v := by unfold cell;omega
    rw [show j*f.H+f.a+f.W+(l*f.W+v)=j*f.H+f.a+((l+1)*f.W+v) by
        rw [Nat.succ_mul];omega,b _ _ z, Nat.add_assoc]
  have z : f.cell (l+2) (v-f.W) := by unfold cell;omega
  rw [show j*f.H+f.a+f.W+(l*f.W+v)=j*f.H+f.a+((l+2)*f.W+(v-f.W)) by
      rw [Nat.add_mul,Nat.mul_comm 2];omega,b _ _ z]
  exact iff_of_false (leading (by omega)) (above (by omega) u)

theorem fromEnd (y : f.VOK j) (hi : i<f.z) :
    f.O (j*f.H+f.a+f.W+(f.k*f.W+i)) ↔ f.B (j+f.k+1) i := by
  have := f.geo
  rw [show j*f.H+f.a+f.W+(f.k*f.W+i)=j*f.H+2*f.a+(f.W+i-f.z) by omega,
    y _ (by omega),wrapEnd hi,(before hi).2.1]
  grind -ring only

theorem nextA (p : f.Correct j) : f.AOK (j+1) := by
  intro l i h
  have q : f.O (j*f.H+f.a+f.W+(l*f.W+i)) ↔ f.B (j+l+1) i := by
    rcases h with ⟨k,r|⟨rfl,r⟩⟩
    · exact foldedB p.mid p.rim (by omega) r
    exact fromEnd p.rim r
  rw [f.atNext,p.right l i h,q,p.mid l i h,show j+1+l=j+l+1 by omega,
    f.mainGrow (j+l) i]
  grind only

theorem prevRight (p : f.Correct j) (h : f.cell l i) (x : f.x≤i) :
    (f.O (j*f.H+2*f.a+f.W+(l*f.W+i)) ↔ f.D (j+l) (i-f.x)) ∧
    (f.O (j*f.H+2*f.a+(l*f.W+i)) → f.D (j+l) (i-f.x)) := by
  have := f.geo
  have z : f.cell l (i-f.x) := by unfold cell at *;omega
  constructor
  · rw [show j*f.H+2*f.a+f.W+(l*f.W+i)=j*f.H+f.c+(l*f.W+(i-f.x)) by omega]
    exact p.right _ _ z
  cases l with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add,Nat.add_zero,p.rim _ (by unfold cell at h;omega)]
    exact shortD x
  | succ l =>
    have d : f.cell l (i-f.x) := by unfold cell at *;omega
    rw [Nat.succ_mul l f.W,show j*f.H+2*f.a+(l*f.W+f.W+i)=j*f.H+f.c+(l*f.W+(i-f.x)) by omega,
      p.right _ _ d]
    exact moreD (by omega)

theorem nextB (p : f.Correct j) (a : f.AOK (j+1)) : f.BOK (j+1) := by
  intro l i h
  rw [f.atMid,a _ _ h,show j+1+l=j+l+1 by omega]
  by_cases u : f.U (j+l+1) i
  · obtain ⟨e,t⟩ := prevRight p h (highU u)
    rw [e,shadow (highU u) u]
    rw [shadow (highU u) u] at t
    unfold B
    grind only
  exact iff_of_false (fun y => u y.1) (fun y => u y.1)

theorem avoidBack (p : f.Correct j) (l : f.x≤t) (h : t<f.W+f.x) (v : f.V (j+1) t) :
    ¬f.O (j*f.H+f.c+(f.a+t-f.W-f.x)) := by
  have := f.geo
  have a := shortD l v
  have x := Nat.succ_mul (f.k-1) f.W
  rw [show (f.k-1).succ=f.k by omega] at x
  by_cases y : f.z+(t-f.x)<f.W
  · have z : f.cell (f.k-1) (f.z+(t-f.x)) := ⟨y,.inl (by omega)⟩
    rw [show f.a+t-f.W-f.x=(f.k-1)*f.W+(f.z+(t-f.x)) by omega,p.right _ _ z]
    exact afterZ a
  let i := f.z+(t-f.x)-f.W
  have b : i<f.z := by unfold i;omega
  have z : f.cell f.k i := ⟨by omega,.inr ⟨rfl,b⟩⟩
  rw [show f.a+t-f.W-f.x=f.k*f.W+i by unfold i;omega,p.right _ _ z,(before b).2.2]
  have k := prefixBand a (by omega)
  unfold i first
  omega

theorem nextV (p : f.Correct j) (a : f.AOK (j+1)) (b : f.BOK (j+1)) :
    f.VOK (j+1) := by
  intro t h
  have := f.geo
  have e : f.O ((j+1)*f.H+f.a+t) ↔ f.B (j+1) t := by
    by_cases l : t<f.W
    · simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using b _ _ (firstCell l)
    rw [show (j+1)*f.H+f.a+t=(j+1)*f.H+f.a+(1*f.W+(t-f.W)) by rw [Nat.one_mul];omega,
      b _ _ (nextCell (by omega))]
    exact iff_of_false (leading (by omega)) (above (by omega) h)
  rw [f.atRim,e]
  by_cases l : f.x≤t
  · have x := a _ _ (firstCell (f:=f) (i:=t-f.x) (by omega))
    rw [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at x
    rw [show (j+1)*f.H+t-f.x=(j+1)*f.H+(t-f.x) by omega,x]
    exact ⟨fun z => (rimFormula l).mpr ⟨z.2.1,z.1⟩, fun z =>
      ⟨((rimFormula l).mp z).2,((rimFormula l).mp z).1,avoidBack p l h z⟩⟩
  have k := Nat.succ_mul (f.k-1) f.W
  rw [show (f.k-1).succ=f.k by omega] at k
  let i := f.z+t-f.x
  have d : f.cell f.k i := by unfold cell i;omega
  have g : f.cell (f.k-1) i := by unfold cell i;omega
  rw [show (j+1)*f.H+t-f.x=j*f.H+f.c+(f.k*f.W+i) by rw [Nat.succ_mul];unfold i;omega,
    show f.a+t-f.W-f.x=(f.k-1)*f.W+i by unfold i;omega,p.right _ _ d,p.right _ _ g]
  have u := earlyV (f:=f) (j:=j) (i:=t) (by omega) rfl
  have v := earlyV2 (f:=f) (j:=j) (i:=t) (by omega)
  have w : ¬f.B (j+1) t := leading (by omega)
  unfold i V
  grind -ring only

end Wedge.Fan

