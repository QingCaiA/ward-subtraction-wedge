import FanRow

namespace Wedge

structure Ripple where
  h : Nat
  k : Nat
  hh : 2 ≤ h
  kk : 2 ≤ k

namespace Ripple
set_option maxHeartbeats 3500000
variable (f : Ripple)
def W := 6*f.h+5
def a := f.k*f.W+2
def b := 2*f.a+4
def c := f.b+f.W
def H := f.a+f.c
def T := f.h*f.k
def N := f.T+f.k
def last := f.N+6
def start := f.last*f.H-(f.W-13)
def O := loss f.a f.b f.c

theorem geo :
    2≤f.h ∧ 2≤f.k ∧ f.W=6*f.h+5 ∧ 17≤f.W ∧
    f.a=f.k*f.W+2 ∧ 2*f.W+2≤f.a ∧ f.b=2*f.a+4 ∧
    f.c=f.b+f.W ∧ f.H=f.a+f.c ∧ f.T=f.h*f.k ∧ 2*f.k≤f.T ∧
    f.N=f.T+f.k ∧ f.last=f.N+6 := by
  have := Nat.mul_le_mul_right f.W f.kk
  have := f.hh
  exact ⟨f.hh,f.kk,rfl,by unfold W;omega,rfl,by unfold a;omega,rfl,rfl,rfl,rfl,
    Nat.mul_le_mul_right f.k f.hh,rfl,rfl⟩

theorem domain : region f.a f.b f.c ∧ (f.b-f.a)/f.W=f.k ∧ (f.b-f.a)%f.W=6 := by
  have := f.geo
  have e : f.b-f.a=6+f.k*f.W := by omega
  have r : (f.b-f.a)%f.W=6 := by rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have k : (f.b-f.a)/f.W=f.k := by
    rw [e,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  refine ⟨?_,k,r⟩
  unfold region
  rw [show f.c-f.b=f.W by omega]
  omega

def cell (l t : Nat) := t<f.W ∧ (l<f.k ∨ (l=f.k ∧ t<2))

/-- Bits not changed by the collision at offsets 0,2,3,4,8,10,14. -/
def regular (m t : Nat) :=
  (t=5 ∧ f.k≤m) ∨ (10≤t ∧ 4≤t%6 ∧ (t/6+1)*f.k≤m)

/-- U is the complement on the first segment. The others are loss bits. -/
def U (j l t : Nat) :=
  f.regular (j+l) t ∨
  (t=0 ∧ f.N+1≤j+l) ∨ (2≤t ∧ t≤3 ∧ f.k≤j+l) ∨
  (t=4 ∧ f.k≤j+l ∧ j+l<f.N+3) ∨
  (t=8 ∧ f.N+4≤j+l) ∨ (t=14 ∧ l+1=f.k ∧ f.last≤j)

def B (j l t : Nat) :=
  f.regular (j+l) t ∨
  (t=0 ∧ 0<l ∧ f.N+1≤j+l) ∨
  (t=2 ∧ f.k≤j+l ∧ (0<l ∨ f.T+3≤j)) ∨
  (t=3 ∧ 0<l ∧ f.k≤j+l ∧ j+l<f.N+2) ∨
  (t=4 ∧ f.k≤j+l ∧ j+l<f.N+2) ∨
  (t=8 ∧ f.N+4≤j+l)

def X (j t : Nat) := t=0 ∨ t=3 ∨ j<f.T+2

def D (j t : Nat) :=
  (f.regular j t ∧ (t+1<f.W ∨ f.N+1≤j)) ∨
  (t=2 ∧ f.T+4≤j) ∨ (t=4 ∧ f.k≤j ∧ j<f.N+3) ∨
  (t=8 ∧ f.N+5≤j)

def C (j l t : Nat) :=
  (f.regular (j+l) t ∧ ¬(t=10 ∧ l+1=f.k ∧ f.N+4≤j)) ∨
  (t=0 ∧ f.N+1≤j+l) ∨ (2≤t ∧ t≤3 ∧ f.k≤j+l) ∨
  (t=4 ∧ f.k≤j+l ∧ j+l<f.N+2) ∨
  (t=8 ∧ f.N+4≤j+l) ∨ (t=14 ∧ l+1=f.k ∧ f.last≤j)

def AOK (j : Nat) := ∀ l t, f.cell l t →
  (¬f.O (j*f.H+(l*f.W+t)) ↔ f.U j l t)
def BOK (j : Nat) := ∀ l t, f.cell l t →
  (f.O (j*f.H+f.a+(l*f.W+t)) ↔ f.B j l t)
def XOK (j : Nat) := ∀ t, t<4 → (f.O (j*f.H+2*f.a+t) ↔ f.X j t)
def DOK (j : Nat) := ∀ t, t<f.W → (f.O (j*f.H+f.b+t) ↔ f.D j t)
def COK (j : Nat) := ∀ l t, f.cell l t →
  (f.O (j*f.H+f.c+(l*f.W+t)) ↔ f.C j l t)

structure Correct (j : Nat) : Prop where
  Arow : f.AOK j
  Brow : f.BOK j
  Xrow : f.XOK j
  Drow : f.DOK j
  Crow : f.COK j

theorem moveLaw : MoveLaw f.O f.a f.b f.c :=
  law (by have := f.geo;omega) (by have := f.geo;omega) (by have := f.geo;omega)

variable {f : Ripple} {j l t i m : Nat}

theorem extent (h : f.cell l t) : l*f.W+t<f.a := by
  have := f.geo
  rcases h with ⟨_,r|⟨rfl,_⟩⟩
  · have x := Nat.mul_le_mul_right f.W (show l+1≤f.k by omega)
    rw [Nat.succ_mul] at x
    omega
  omega

theorem locate (lo : i<f.a) : ∃ l t, f.cell l t ∧ i=l*f.W+t := by
  have := f.geo
  have p : 0<f.W := by omega
  have c := Nat.mod_lt i p
  have e := Nat.div_add_mod' i f.W
  have d : i/f.W<f.k+1 := (Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.succ_mul];omega)
  refine ⟨i/f.W,i%f.W,⟨c,?_⟩,e.symm⟩
  by_cases s : i/f.W=f.k
  · rw [s] at e;omega
  omega

theorem edge (h : l+1=f.k) : l*f.W+f.W+2=f.a := by
  rw [← Nat.succ_mul,show l.succ=f.k from h];rfl

theorem first (h : t<f.W) : f.cell 0 t := ⟨h,.inl (by have := f.kk;omega)⟩
theorem penult (h : t<f.W) : f.cell (f.k-1) t := ⟨h,.inl (by have := f.kk;omega)⟩

theorem low (z : f.regular m t) : f.k≤m ∧ 5≤t := by
  have := Nat.le_mul_of_pos_left f.k (by omega : 0<t/6+1)
  unfold regular at z;omega

theorem high (z : t<f.W) (h : f.N≤m) :
    f.regular m t ↔ t=5 ∨ (10≤t ∧ 4≤t%6) := by
  have := f.geo
  have a := Nat.mul_le_mul_right f.k (by omega : t/6+1≤f.h+1)
  rw [Nat.succ_mul f.h] at a
  unfold regular;omega

theorem rim (lt : t<f.W) (e : f.W≤t+5) :
    f.regular m t ↔ t+1=f.W ∧ f.N≤m := by
  have := f.geo
  unfold regular
  rw [show t/6=f.h by omega,Nat.succ_mul]
  omega

theorem small (h : t<16) : f.regular m t ↔
    (t=5 ∧ f.k≤m) ∨ ((t=10 ∨ t=11) ∧ 2*f.k≤m) := by
  unfold regular
  by_cases a : t=10 ∨ t=11
  · rw [show t/6=1 by omega];omega
  omega

theorem zero (f : Ripple) : f.Correct 0 := by
  have := f.geo
  have z (i : Nat) (h : i<f.H) : f.O i ↔ i<f.a ∨ (2*f.a≤i ∧ i<f.b) := by
    rw [Ledger.firstLoss f.moveLaw (by omega) (by omega) (by omega) (by omega) i (by omega)]
    omega
  have neg (l t : Nat) (h : f.cell l t) : ¬f.regular (0+l) t := by
    intro e;have := low e;unfold cell at h;omega
  constructor
  · intro l t h
    have := extent h
    have := neg _ _ h
    rw [Nat.zero_mul,Nat.zero_add,z _ (by omega)]
    unfold cell at h;unfold U;simp only [neg _ _ h, false_or];omega
  · intro l t h
    have := extent h
    have := neg _ _ h
    rw [Nat.zero_mul,Nat.zero_add,z _ (by omega)]
    unfold cell at h;unfold B;simp only [neg _ _ h, false_or];omega
  · intro t h
    rw [Nat.zero_mul,Nat.zero_add,z _ (by omega)];unfold X;omega
  · intro t h
    have nr : ¬f.regular 0 t := fun e => by have := low e;omega
    rw [Nat.zero_mul,Nat.zero_add,z _ (by omega)];unfold D;simp only [nr, false_and, false_or];omega
  intro l t h
  have := extent h
  have := neg _ _ h
  rw [Nat.zero_mul,Nat.zero_add,z _ (by omega)]
  unfold cell at h;unfold C;simp only [neg _ _ h, false_or, false_and];omega

end Ripple
end Wedge

