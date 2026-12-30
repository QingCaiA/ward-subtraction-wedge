import RippleStable
namespace Wedge

/-- A nontrivial orbit has a copy between one third and one half of the whole circle. -/
theorem middleCopy {p S : Nat} (_pp : 0<p) (pos : 0<S) (hit : p ∣ S) (ne : p≠S) :
    ∃ d, p ∣ d ∧ S≤3*d ∧ 2*d≤S := by
  obtain ⟨m,rfl⟩ := hit
  have u : 2≤m := by
    by_cases a : m=0
    · rw [a,Nat.mul_zero] at pos;omega
    by_cases a : m=1
    · rw [a,Nat.mul_one] at ne;omega
    omega
  refine ⟨p*(m/2),Nat.dvd_mul_right _ _,?_,?_⟩
  · rw [Nat.mul_left_comm 3];exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_left_comm 2];exact Nat.mul_le_mul_left _ (by omega)

theorem jointPhase {o : Nat → Prop} {p S q n d u w : Nat} (per : Period o q p)
    (l : q≤n) (a : Single.Red o u w n) (b : Single.Red o u w (n+d))
    (pp : 0<p) (pos : 0<S) (hit : p ∣ S) (ne : p≠S) :
    ∃ t, p ∣ t ∧ S≤3*t ∧ 2*t≤S ∧ Single.Red o u w (n+t) ∧ Single.Red o u w (n+d+t) := by
  obtain ⟨t,e,h,y⟩ := middleCopy pp pos hit ne
  obtain ⟨k,e1⟩ := e
  have r : Period o q t := by rw [e1,Nat.mul_comm];exact per.mul k
  refine ⟨t,⟨k,e1⟩,h,y,?_,?_⟩
  · unfold Single.Red
    rw [r _ l,Nat.add_right_comm,r _ (by omega)];exact a
  unfold Single.Red
  rw [r _ (by omega),Nat.add_right_comm _ t,r _ (by omega)];exact b

end Wedge
namespace Wedge.Ripple
set_option maxHeartbeats 3500000
variable {f : Ripple} {j l t i m n : Nat}

open Single

theorem seedRed (z : f.last≤j) (a : i=4 ∨ i=7) :
    Red f.O f.a f.b (j*f.H+i) := by
  have := f.geo
  have := prev f (l:=f.k) (by omega)
  have b : f.O (j*f.H+(0*f.W+i)) ↔ ¬f.ua 0 i := stableA z (first (by omega))
  rw [Nat.zero_mul,Nat.zero_add] at b
  unfold Red
  rw [b,show j*f.H+i+(f.a+f.b)=j*f.H+f.c+((f.k-1)*f.W+(i+2)) by omega,
    stableC (by omega) (penult (by omega)) (.inl z)]
  unfold ua grid
  omega

theorem oneBlock (z : f.last≤j) (a : 8<t) (b : t<f.W)
    (h : f.O (j*f.H+f.a+t)) : f.O (j*f.H+(f.a+t-f.W)) := by
  have := f.geo
  have := prev f (l:=f.k) (by omega)
  have v := stableB z (first b)
  rw [Nat.zero_mul,Nat.zero_add] at v
  have u := v.mp h
  unfold mb grid at u
  by_cases d : t+2<f.W
  · rw [show f.a+t-f.W=(f.k-1)*f.W+(t+2) by omega,stableA z (penult d)]
    unfold ua grid
    omega
  rw [show f.a+t-f.W=f.k*f.W+(t+2-f.W) by omega,stableA z (by unfold cell;omega)]
  unfold ua grid;omega

theorem onlyRise (z : f.last≤j) (a : f.a+8<i) (b : i<2*f.a)
    (h : Red f.O f.a f.b (j*f.H+i)) : i=f.a+f.W := by
  have := f.geo
  have y := h.1
  have n : ¬f.O (j*f.H+(i-f.W)) := by
    intro g
    apply h.2
    rw [show j*f.H+i+(f.a+f.b)=(j+1)*f.H+(i-f.W) by rw [Nat.succ_mul];omega,
      steady (by omega) (by omega) (.inl z)]
    exact g
  by_cases x : i<f.a+f.W
  · exfalso
    have k := oneBlock z (t:=i-f.a) (by omega) (by omega) (by rwa [show j*f.H+f.a+(i-f.a)=j*f.H+i by omega])
    apply n
    rwa [show f.a+(i-f.a)-f.W=i-f.W by omega] at k
  obtain ⟨l,t,c,e⟩ := locate (by omega : i-f.a<f.a)
  have l0 : 0<l := by
    by_cases k : l=0
    · rw [k,Nat.zero_mul] at e;have := c.1;omega
    omega
  have := prev f l0
  have b1 : f.cell (l-1) t := by unfold cell at *;omega
  rw [show j*f.H+i=j*f.H+f.a+(l*f.W+t) by omega,stableB z c] at y
  rw [show j*f.H+(i-f.W)=j*f.H+f.a+((l-1)*f.W+t) by omega,stableB z b1] at n
  unfold mb grid at y n
  have u : l=1 ∧ t=0 := by omega
  rw [u.1,Nat.one_mul] at e
  omega

theorem primitive {p q Q : Nat} (e : Exact f.a f.b f.c p q Q) : p=f.H := by
  have := f.geo
  obtain ⟨d,y⟩ := onset e
  have l : q≤f.last*f.H+4 := by have := f.corner;omega
  have per : Period f.O q p := ((e.2 _ _ e.1).1).mpr ⟨Nat.dvd_refl _,Nat.le_refl _⟩
  apply Classical.byContradiction
  intro ne
  have z := Nat.le_refl f.last
  have s : Red f.O f.a f.b (f.last*f.H+4+3) := seedRed z (.inr rfl)
  obtain ⟨t,_,b,c,u,v⟩ := jointPhase per l (seedRed z (.inl rfl)) s e.1 (by omega : 0<f.H) d ne
  rw [Nat.add_assoc] at u
  rw [show f.last*f.H+4+3+t=f.last*f.H+(7+t) by omega] at v
  have := onlyRise z (by omega : f.a+8<4+t) (by omega) u
  have := onlyRise z (by omega : f.a+8<7+t) (by omega) v
  omega

end Wedge.Ripple

