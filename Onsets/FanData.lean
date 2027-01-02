import JointCopies

namespace Wedge

/-- Two independent quotients, W=h*r+s and b-a=k*W+r. -/
structure Fan where
  x : Nat
  r : Nat
  s : Nat
  h : Nat
  k : Nat
  px : 0<x
  sx : s≤x
  sep : 2*x+s≤r
  hh : 2≤h
  kk : 2≤k

namespace Fan
variable (f : Fan)

def z := f.r-f.x
def W := f.h*f.r+f.s
def a := f.k*f.W+f.z
def b := 2*f.a+f.x
def c := f.b+f.W
def H := f.a+f.c
def T := f.h*f.k
def endRow := f.T+2*f.k+2
def onset := (f.endRow-1)*f.H+f.a+f.r+f.z
def O := loss f.a f.b f.c

theorem geo :
    0<f.x ∧ f.s≤f.x ∧ 2*f.x+f.s≤f.r ∧ 2≤f.h ∧ 2≤f.k ∧
    f.z+f.x=f.r ∧ f.W=f.h*f.r+f.s ∧ 2*f.r+f.s≤f.W ∧
    f.a=f.k*f.W+f.z ∧ 2*f.W+f.z≤f.a ∧ f.b=2*f.a+f.x ∧
    f.c=f.b+f.W ∧ f.H=f.a+f.c ∧ f.T=f.h*f.k ∧ 2*f.k≤f.T ∧
    f.endRow=f.T+2*f.k+2 := by
  have x := f.px
  have y := f.sep
  have r := Nat.mul_le_mul_right f.r f.hh
  have k := Nat.mul_le_mul_right f.k f.hh
  have w := Nat.mul_le_mul_right f.W f.kk
  refine ⟨x,f.sx,y,f.hh,f.kk,?_,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl,?_,rfl⟩
  · unfold z;omega
  · unfold W;omega
  · unfold a;omega
  unfold T; omega

theorem domain : region f.a f.b f.c ∧ (f.b-f.a)/f.W=f.k ∧ (f.b-f.a)%f.W=f.r := by
  have := f.geo
  have e : f.b-f.a=f.r+f.k*f.W := by omega
  have r : (f.b-f.a)%f.W=f.r := by rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have k : (f.b-f.a)/f.W=f.k := by
    rw [e,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  refine ⟨?_,k,r⟩
  unfold region
  rw [show f.c-f.b=f.W by omega]
  omega

def band (m i : Nat) := ∃ n : Nat, 0<n ∧ n*f.k≤m ∧ i<n*f.r ∧ n*f.r≤i+f.x
def first (i : Nat) := i<f.z ∧ f.z≤i+f.s
def second (i : Nat) := i<f.r+f.z ∧ f.r+f.z≤i+f.s
def trim (i : Nat) := i<f.r ∧ f.r≤i+f.s

def D (m i : Nat) := f.band m i ∨ (f.first i ∧ f.T+f.k+1≤m)
def U (m i : Nat) := f.D m i ∨ (f.second i ∧ f.endRow≤m)
def B (m i : Nat) := f.U m i ∧ ¬(f.trim i ∧ f.T+f.k+2≤m)
def V (j t : Nat) :=
  (t<f.x ∧ (t+f.s<f.x ∨ j<f.T+2)) ∨
  (f.x≤t ∧ (f.band j (t-f.x) ∨ (f.first (t-f.x) ∧ f.T+f.k+2≤j)))

variable {f : Fan} {i v n m j : Nat}

theorem bandLow (b : f.band m i) : f.k≤m ∧ f.z≤i := by
  have := f.geo
  obtain ⟨n,l,a,_,r⟩ := b
  have := Nat.le_mul_of_pos_left f.r l
  have := Nat.le_mul_of_pos_left f.k l
  omega

theorem bandEnd (b : f.band m i) (l : i<f.W+f.x) :
    ∃ n, n≤f.h ∧ 0<n ∧ n*f.k≤m ∧ i<n*f.r ∧ n*f.r≤i+f.x := by
  obtain ⟨n,a,t,u,v⟩ := b
  refine ⟨n,?_,a,t,u,v⟩
  have := f.geo
  by_cases r : n≤f.h
  · exact r
  have q := Nat.mul_le_mul_right f.r (show f.h+1≤n by omega)
  rw [Nat.succ_mul] at q
  omega

theorem bandHigh (b : f.band m i) (l : i<f.W+f.x) : i+f.s<f.W := by
  obtain ⟨n,a,_,_,r,_⟩ := bandEnd b l
  have := Nat.mul_le_mul_right f.r a
  have := f.geo
  omega

theorem narrowBand (l : i+f.x<3*f.r) : f.band m i ↔
    (f.z≤i ∧ i<f.r ∧ f.k≤m) ∨ (f.r+f.z≤i ∧ i<2*f.r ∧ 2*f.k≤m) := by
  have := f.geo
  constructor
  · rintro ⟨n,a,t,u,v⟩
    by_cases g : n<3
    · rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
      · rw [Nat.one_mul] at t u v
        omega
      omega
    have := Nat.mul_le_mul_right f.r (show 3≤n by omega)
    omega
  rintro (h|h)
  · exact ⟨1,by omega,by rw [Nat.one_mul];omega,by rw [Nat.one_mul];omega,by rw [Nat.one_mul];omega⟩
  exact ⟨2,by omega,by omega,by omega,by omega⟩

theorem bandApart (x : f.band m i) (y : f.band j v)
    (l : i+f.x≤v) (u : v+f.x≤i+f.r) : False := by
  obtain ⟨n,_,_,a,b⟩ := x
  obtain ⟨k,_,_,c,d⟩ := y
  have t : n<k := Nat.lt_of_mul_lt_mul_right (by omega : n*f.r<k*f.r)
  have h := Nat.mul_le_mul_right f.r (show n+1≤k by omega)
  rw [Nat.succ_mul] at h
  omega

theorem bandNext (l : f.r≤i) : f.band (j+f.k) i ↔ f.band j (i-f.r) := by
  have := f.geo
  constructor
  · rintro ⟨n,b,t,a,r⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_mul] at t a r
      refine ⟨n,?_,by omega,by omega,by omega⟩
      by_cases u : n=0
      · rw [u,Nat.zero_mul] at a;omega
      omega
  rintro ⟨n,b,t,a,r⟩
  refine ⟨n+1,by omega,?_,?_,?_⟩ <;> rw [Nat.succ_mul] <;> omega

theorem higher (l : m≤j) (x : f.band m i) : f.band j i := by
  obtain ⟨n,p,k,a,b⟩ := x
  exact ⟨n,p,by omega,a,b⟩

theorem highU (x : f.U m i) : f.x≤i := by
  have := f.geo
  unfold U D first second at x
  rcases x with (h|h)|h
  · have := bandLow h;omega
  · omega
  omega

theorem moreU (l : m≤j) (x : f.U m i) : f.U j i := by
  unfold U D at *
  rcases x with (h|h)|h
  · exact .inl (.inl (higher l h))
  · exact .inl (.inr ⟨h.1,by have := h.2;omega⟩)
  exact .inr ⟨h.1,by have := h.2;omega⟩

end Fan
end Wedge

