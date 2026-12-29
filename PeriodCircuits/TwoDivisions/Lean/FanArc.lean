import FanBack

namespace Wedge.Fan
variable {f : Fan} {j i l t : Nat}

theorem sameB (a : f.endRow≤j) (b : f.endRow≤t) (l : i<f.W) :
    f.B j i ↔ f.B t i :=
  ((settled a (by omega : i<f.W+f.x)).2.1).trans
    ((settled b (by omega : i<f.W+f.x)).2.1.symm)

theorem inA (lo : f.W≤i) (hi : i<f.a) (y : f.O (j*f.H+i)) :
    f.O (j*f.H+(i-f.W)) := by
  obtain ⟨l,v,h,rfl⟩ := locate hi
  cases l with
  | zero => rw [Nat.zero_mul] at lo;have := h.1;omega
  | succ l =>
    have d : f.cell l v := by unfold cell at *;omega
    rw [f.atA _ h] at y
    rw [Nat.succ_mul,show l*f.W+f.W+v-f.W=l*f.W+v by omega,f.atA _ d]
    exact fun u => y (moreU (by omega) u)

theorem midHead (a : f.endRow≤j) (lo : i<f.W) (b : f.B j i) :
    f.O (j*f.H+(f.a-f.W+i)) := by
  have := f.geo
  have m := Nat.succ_mul (f.k-1) f.W
  rw [show (f.k-1).succ=f.k by omega] at m
  by_cases z : f.z+i<f.W
  · have h : f.cell (f.k-1) (f.z+i) := ⟨z,.inl (by omega)⟩
    rw [show f.a-f.W+i=(f.k-1)*f.W+(f.z+i) by omega,f.atA _ h]
    rintro (u|u)
    · apply avoid u (by omega : f.z≤f.z+i) (k:=j)
      rwa [Nat.add_sub_cancel_left]
    have c := u.1
    unfold second at c
    apply b.2
    unfold trim
    omega
  have h : f.cell f.k (f.z+i-f.W) := ⟨by omega,.inr (by omega)⟩
  rw [show f.a-f.W+i=f.k*f.W+(f.z+i-f.W) by omega,f.atA _ h,(before (by omega : f.z+i-f.W<f.z)).1]
  rintro ⟨s,_⟩
  unfold first at s
  rcases b.1 with u|u
  · have := prefixBand u lo;omega
  unfold second at u;omega

theorem midTrack (a : f.endRow≤j) (hi : i<f.a)
    (y : f.O (j*f.H+f.a+f.W+i)) : f.O (j*f.H+f.a+i) := by
  obtain ⟨l,v,h,rfl⟩ := locate hi
  rw [f.atB _ h]
  have t : f.O (j*f.H+f.a+f.W+(l*f.W+v)) ↔ f.B (j+l+1) v := by
    rcases h with ⟨k,r|⟨rfl,r⟩⟩
    · exact foldedB (f.rowLaw j).mid (f.rowLaw j).rim (by omega) r
    exact fromEnd (f.rowLaw j).rim r
  exact (sameB (by omega : f.endRow≤j+l+1) (by omega : f.endRow≤j+l) h.1).mp (t.mp y)

theorem rimTail (lo : f.W≤t) (hi : t<f.W+f.x)
    (y : f.V j t) : f.V j (t-f.W) := by
  have := f.geo
  have k := prefixBand (shortD (by omega) y) (by omega)
  exact .inl ⟨by omega,.inl (by omega)⟩

theorem fromRight (a : f.endRow≤j) (hi : i<f.a)
    (y : f.O (j*f.H+f.c+i)) : f.O (j*f.H+f.c+i-f.W) := by
  obtain ⟨l,v,h,rfl⟩ := locate hi
  have := f.geo
  rw [f.atD _ h] at y
  cases l with
  | zero =>
    have l := h.1
    rw [Nat.zero_mul,Nat.zero_add,
      show j*f.H+f.c+v-f.W=j*f.H+2*f.a+(f.x+v) by omega,(f.rowLaw j).rim _ (by omega)]
    rw [Nat.add_zero] at y
    right
    rw [Nat.add_sub_cancel_left]
    exact ⟨by omega,y.imp_right (fun k => ⟨k.1,by omega⟩)⟩
  | succ l =>
    have d : f.cell l v := by unfold cell at *;omega
    rw [Nat.succ_mul l f.W,show j*f.H+f.c+(l*f.W+f.W+v)-f.W=j*f.H+f.c+(l*f.W+v) by omega,
      f.atD _ d]
    have p : v<f.W+f.x := by have := h.1;omega
    exact ((settled (by omega : f.endRow≤j+l) p).2.2).mpr
      ((settled (by omega : f.endRow≤j+(l+1)) p).2.2.mp y)

theorem contain (a : f.endRow≤j) (lo : f.W≤i) (hi : i<f.H)
    (y : f.O (j*f.H+i)) : f.O (j*f.H+i-f.W) := by
  have := f.geo
  by_cases b : i<f.a
  · rw [Nat.add_sub_assoc lo];exact inA lo b y
  by_cases b1 : i<f.a+f.W
  · rw [show j*f.H+i=j*f.H+f.a+(0*f.W+(i-f.a)) by rw [Nat.zero_mul];omega,
      f.atB _ (firstCell (by omega)),Nat.add_zero] at y
    rw [show j*f.H+i-f.W=j*f.H+(f.a-f.W+(i-f.a)) by omega]
    exact midHead a (by omega) y
  by_cases b2 : i<2*f.a+f.W
  · let t := i-(f.a+f.W)
    rw [show j*f.H+i=j*f.H+f.a+f.W+t by unfold t;omega] at y
    rw [show j*f.H+i-f.W=j*f.H+f.a+t by unfold t;omega]
    exact midTrack a (by unfold t;omega) y
  by_cases b3 : i<f.c
  · let t := i-2*f.a
    rw [show j*f.H+i=j*f.H+2*f.a+t by unfold t;omega,(f.rowLaw j).rim _ (by unfold t;omega)] at y
    rw [show j*f.H+i-f.W=j*f.H+2*f.a+(t-f.W) by unfold t;omega,
      (f.rowLaw j).rim _ (by unfold t;omega)]
    exact rimTail (by unfold t;omega) (by unfold t;omega) y
  rw [show j*f.H+i=j*f.H+f.c+(i-f.c) by omega] at y ⊢
  exact fromRight a (by omega) y

theorem marked (f : Fan) (j : Nat) (hh : 3≤f.h) (ps : 0<f.s) :
    f.O (j*f.H+(2*f.r+f.x)) ∧ ¬f.O (j*f.H+(2*f.r+f.x)+(f.a+f.b)) := by
  have := f.geo
  have := Nat.mul_le_mul_right f.r hh
  let v := 2*f.r+f.x
  have b : v<f.W := by unfold v;omega
  have h : ¬f.band (j+0) v := by rw [narrowBand (by unfold v;omega)];unfold v;omega
  have e : ¬f.band (j+(f.k-1)) (f.z+v) := by
    rintro ⟨n,_,_,lo,hi⟩
    by_cases k : n≤3
    · have := Nat.mul_le_mul_right f.r k;unfold v at *;omega
    have := Nat.mul_le_mul_right f.r (show 4≤n by omega)
    unfold v at *;omega
  have l := Nat.succ_mul (f.k-1) f.W
  rw [show (f.k-1).succ=f.k by omega] at l
  constructor
  · have q := f.atA j (firstCell b)
    rw [Nat.zero_mul,Nat.zero_add] at q
    apply q.mpr
    rintro ((t|t)|t)
    · exact h t
    · unfold first v at t;omega
    unfold second v at t;omega
  have q : f.cell (f.k-1) (f.z+v) := by unfold cell v;omega
  rw [show j*f.H+(2*f.r+f.x)+(f.a+f.b)=j*f.H+f.c+((f.k-1)*f.W+(f.z+v)) by unfold v;omega,
    f.atD _ q]
  rintro (t|t)
  · exact e t
  unfold first at t
  omega

theorem earlyMark (f : Fan) (j : Nat) (d : 2*f.x+f.s<f.r) :
    f.O (j*f.H+f.x) ∧ ¬f.O (j*f.H+f.x+(f.a+f.b)) := by
  have := f.geo
  constructor
  · have a := f.atA j (firstCell (i:=f.x) (by omega))
    rw [Nat.zero_mul,Nat.zero_add,(before (by omega : f.x<f.z)).1] at a
    rw [a];unfold first;omega
  have l := Nat.succ_mul (f.k-1) f.W
  rw [show (f.k-1).succ=f.k by omega] at l
  have b : f.cell (f.k-1) f.r := by unfold cell;omega
  rw [show j*f.H+f.x+(f.a+f.b)=j*f.H+f.c+((f.k-1)*f.W+f.r) by omega,
    f.atD _ b,D,narrowBand (by omega)]
  unfold first;omega

end Wedge.Fan

