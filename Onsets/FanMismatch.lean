import FanHigh
namespace Wedge.Fan
variable {f : Fan} {j n t i l : Nat}

theorem diff2 (b : f.start+f.a≤n) :
    f.G (n+f.H) ≠ f.G n ↔ f.high n ∧ f.O (n-2*f.a+f.H)≠f.O (n-2*f.a) := by
  have := f.geo
  have z := (locateLate b)
  obtain ⟨_,_,_,_,_,_,k⟩ := z
  have t := f.sharp.1 n (by omega)
  have y := f.sharp.1 (n-f.a) (by omega)
  have x : f.G (n+f.H)=0 ↔ f.G n=0 := Iff.of_eq t
  have v : f.G (n+f.H)=1 ↔ f.G n=1 := by
    rw [f.pair1 _ (by omega),f.pair1 _ (by omega),show n+f.H-f.a=n-f.a+f.H by omega,y]
  by_cases h : f.high n
  · have H : f.high (n+f.H) := by
      unfold high
      rw [t,show n+f.H-f.a=n-f.a+f.H by omega,y]
      exact h
    have r := highRule b h
    have s := highRule (by omega : f.start+f.a≤n+f.H) H
    rw [show n+f.H-2*f.a=n-2*f.a+f.H by omega] at s
    have a : f.G n≠0 := h.1
    have d := mt (f.pair1 n (by omega)).mp h.2
    have g : f.G (n+f.H)≤3 := (normalSG _ _ _ _).1
    have f1 : f.G n≤3 := (normalSG _ _ _ _).1
    rw [and_iff_right h,ne_eq,ne_eq,eq_iff_iff]
    grind -ring only
  have g : f.G n=0 ∨ f.G n=1 := by
    rw [f.pair1 _ (by omega)]
    change f.O n ∨ _
    unfold high at h
    grind only
  exact iff_of_false (by omega) (fun z => h z.1)

theorem flatFree (s : f.s=0) (h : f.start+f.a≤n) (q : f.high n) :
    f.T*f.H+2*f.a≤n := by
  have := f.geo
  have l : f.T*f.H+f.W≤n := by
    have e := Nat.succ_mul (f.T-1) f.H
    rw [show (f.T-1).succ=f.T by omega] at e
    rw [start,ite_eq_left s] at h
    omega
  by_cases r : f.T*f.H+2*f.a≤n
  · exact r
  obtain ⟨u,v⟩ := q
  exfalso
  by_cases b : n<f.T*f.H+f.a
  · obtain ⟨m,i,c,d⟩ := locate (by omega : n-f.T*f.H<f.a)
    have mp : 0<m := by
      by_cases z : m=0
      · rw [z,Nat.zero_mul] at d;have := c.1;omega
      omega
    have e := Nat.succ_mul (f.T-1) f.H
    rw [show (f.T-1).succ=f.T by omega] at e
    rw [show n=f.T*f.H+(m*f.W+i) by omega,f.atA _ c,(flat s (by omega : f.T≤f.T+m) c.1).1] at u
    rw [show n-f.a=(f.T-1)*f.H+f.c+(m*f.W+i) by omega,f.atD _ c,
      (flat s (by omega : f.T≤f.T-1+m) c.1).2.2] at v
    exact u v
  obtain ⟨m,i,c,d⟩ := locate (by omega : n-(f.T*f.H+f.a)<f.a)
  rw [show n=f.T*f.H+f.a+(m*f.W+i) by omega,f.atB _ c,
    (flat s (by omega : f.T≤f.T+m) c.1).2.1] at u
  rw [show n-f.a=f.T*f.H+(m*f.W+i) by omega,f.atA _ c,
    (flat s (by omega : f.T≤f.T+m) c.1).1] at v
  exact v u

theorem flatSync (s : f.s=0) (h : f.start+f.a≤n) : f.G (n+f.H)=f.G n := by
  apply Classical.byContradiction
  intro k
  obtain ⟨y,t⟩ := (diff2 h).mp k
  have g := flatFree s h y
  have := f.geo
  let i := n-2*f.a
  have w : f.T≤i/f.H := (Nat.le_div_iff_mul_le (by omega : 0<f.H)).mpr (by unfold i;omega)
  have v := flatSteady s (by omega : f.T-1≤i/f.H)
    (Nat.mod_lt i (by omega : 0<f.H)) (.inl w)
  apply t
  rw [Nat.succ_mul,show i/f.H*f.H+f.H+i%f.H=i+f.H by have := Nat.div_add_mod' i f.H;omega,
    Nat.div_add_mod'] at v
  exact v

theorem lastBand (s : 0<f.s) (h : f.start+f.a≤n) (k : f.G (n+f.H)≠f.G n) :
    ∃ i, f.second i ∧ n=(f.endRow-1)*f.H+3*f.a+i := by
  have := f.geo
  have u := (diff2 h).mp k
  have t : n<f.start+2*f.a := by
    by_cases g : f.start+2*f.a≤n
    · exact False.elim (u.2 (f.sharp.1 _ (by omega)))
    omega
  have y : f.start=(f.endRow-1)*f.H+f.a+f.r+f.z := by rw [start,ite_eq_right (by omega)];rfl
  let j := f.endRow-1
  let v := n-2*f.a-j*f.H
  change f.start=j*f.H+f.a+f.r+f.z at y
  have z : n-2*f.a=j*f.H+v ∧ f.r+f.z≤v ∧ v<f.a+f.r+f.z := by unfold v;omega
  have bad := u.2
  rw [z.1,show j*f.H+v+f.H=(j+1)*f.H+v by rw [Nat.succ_mul];omega] at bad
  by_cases a : v<f.a
  · obtain ⟨l,i,d,r⟩ := locate a
    rw [r,propext (f.atA (j+1) d)] at bad
    have g : f.U (j+1+l) i ↔ f.U (j+l) i := by
      have p : i<f.W+f.x := by have := d.1;omega
      have u : f.endRow≤j+l ∨ ¬f.second i := by
        by_cases m : l=0
        · rw [m,Nat.zero_mul] at r
          right;unfold second;omega
        left;unfold j;omega
      unfold U D j
      rw [bandMax (by omega : f.T≤f.endRow-1+1+l) p,bandMax (by omega : f.T≤f.endRow-1+l) p]
      unfold j at u
      grind -ring only
    apply False.elim
    apply bad
    rw [propext (f.atA j d),propext g]
  let i := v-f.a
  have b : f.cell 0 i := firstCell (by unfold i;omega)
  refine ⟨i,?_,by change n=j*f.H+3*f.a+i;unfold i;omega⟩
  rw [show v=f.a+(0*f.W+i) by rw [Nat.zero_mul];unfold i;omega,
     ← Nat.add_assoc,← Nat.add_assoc (j*f.H)] at bad
  apply Classical.byContradiction
  intro no
  apply bad
  apply propext
  rw [f.atB _ b,f.atB _ b,Nat.add_zero (j+1),Nat.add_zero j]
  have p : i<f.W+f.x := by have := b.1;omega
  unfold B U D j
  rw [bandMax (by omega : f.T≤f.endRow-1+1) p,bandMax (by omega : f.T≤f.endRow-1) p]
  grind -ring only

end Wedge.Fan

