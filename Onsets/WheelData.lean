import WardHalf
namespace Wedge

structure Wheel where
  a : Nat
  b : Nat
  c : Nat
  reg : region a b c

namespace Wheel
variable (f : Wheel)

def W := f.c-f.b
def x := f.b-2*f.a
def H := f.a+f.c
def P := f.b-f.a
def r := f.P%f.W
def O := loss f.a f.b f.c

theorem geo : 0<f.x ∧ 2*f.x<f.W ∧ 2*f.W<f.a ∧ f.b=2*f.a+f.x ∧
    f.c=f.b+f.W ∧ f.H=f.a+f.c ∧ f.P=f.a+f.x ∧ f.x<f.r ∧ f.r<f.W := by
  have h := f.reg
  unfold region at h
  have g := Nat.mod_lt (f.b-f.a) (show 0<f.c-f.b by omega)
  have u := Nat.mul_le_mul_right (f.c-f.b) h.2.2.2.1
  have v := Nat.div_add_mod' (f.b-f.a) (f.c-f.b)
  unfold r P H W x
  omega

/-- On the W residues, start at [r-x,r), advance by r only in [x,W-x). -/
structure Guard (C : Nat → Prop) : Prop where
  seed : ∀ i, i<f.r → f.r≤i+f.x → C i
  step : ∀ i, f.x≤i → i+f.x<f.W → C i → C ((i+f.r)%f.W)
  apart : ∀ i, i<f.W → C i → ¬C ((i+f.x)%f.W)

def Clear := ∃ C, f.Guard C

/-- The register at time j. Each coordinate has at most one predecessor. -/
def D : Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False)
    (fun _ prev i => i<f.a ∧
      ((i+f.W<f.a ∧ prev (i+f.W)) ∨
       (f.a≤i+f.W ∧ i+f.W<f.P) ∨
       (f.P+f.x≤i+f.W ∧ prev (i+f.W-f.P))))

theorem Dstart (i : Nat) : f.D 0 i ↔ False := Iff.rfl

theorem Dstep (j i : Nat) : f.D (j+1) i ↔ i<f.a ∧
    ((i+f.W<f.a ∧ f.D j (i+f.W)) ∨
     (f.a≤i+f.W ∧ i+f.W<f.P) ∨
     (f.P+f.x≤i+f.W ∧ f.D j (i+f.W-f.P))) := Iff.rfl

def M (j i : Nat) := f.x≤i ∧ f.D j i
def Rim (j i : Nat) := i<f.x ∨ (f.x≤i ∧ f.M j (i-f.x))

variable {f : Wheel} {C : Nat → Prop} {i j n t : Nat}

theorem small (z : f.D j i) : i<f.a := by
  cases j with
  | zero => exact False.elim z
  | succ j => exact z.1

theorem next (z : f.D j i) : f.D (j+1) i := by
  induction j generalizing i with
  | zero => exact False.elim z
  | succ j ih =>
    obtain ⟨h,⟨g,b⟩|u|⟨k,d⟩⟩ := z
    · exact ⟨h,.inl ⟨g,ih b⟩⟩
    · exact ⟨h,.inr (.inl u)⟩
    exact ⟨h,.inr (.inr ⟨k,ih d⟩)⟩

theorem more (z : f.D j i) (h : j≤n) : f.D n i := by
  induction h with
  | refl => exact z
  | step _ ih => exact next ih

theorem seed (a : f.a≤i+f.W) (b : i+f.W<f.P) : f.D (j+1) i :=
  ⟨by have := f.geo;omega,.inr (.inl ⟨a,b⟩)⟩

theorem down (z : f.D j (i+f.W)) : f.D (j+1) i :=
  ⟨by have := small z;omega,.inl ⟨small z,z⟩⟩

theorem up (z : f.D j i) (a : i+f.W<f.a) : f.D j (i+f.W) := by
  have := f.geo
  cases j with
  | zero => exact False.elim z
  | succ j =>
    rcases z.2 with h|h|h
    · exact next h.2
    · omega
    omega

theorem wrap (z : f.D j i) (a : f.P≤i+f.W) :
    f.x≤i+f.W-f.P ∧ f.D j (i+f.W-f.P) := by
  have := f.geo
  cases j with
  | zero => exact False.elim z
  | succ j =>
    rcases z.2 with h|h|h
    · omega
    · omega
    exact ⟨by omega,next h.2⟩

theorem Guard.cover (g : f.Guard C) (z : f.D j i) : C (i%f.W) := by
  have := f.geo
  induction j generalizing i with
  | zero => exact False.elim z
  | succ j ih =>
    obtain ⟨u,⟨_,p⟩|h|⟨b,d⟩⟩ := z
    · simpa only [Nat.add_mod_right] using ih p
    · have k : f.P=f.P/f.W*f.W+f.r := (Nat.div_add_mod' _ _).symm
      have y : i+f.W=(f.P/f.W)*f.W+(f.r-(f.P-(i+f.W))) := by omega
      rw [← Nat.add_mod_right i f.W,y,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
      exact g.seed _ (by omega) (by omega)
    let t := i+f.W-f.P
    have v : t+f.x<f.W ∧ f.x≤t := by unfold t;omega
    have e : t+f.P=i+f.W := by unfold t;omega
    have w : C (t%f.W) := ih d
    rw [Nat.mod_eq_of_lt (by omega : t<f.W)] at w
    have h := g.step t v.2 v.1 w
    rwa [r, Nat.add_mod_mod,e,Nat.add_mod_right] at h

theorem Clear.apart (g : f.Clear) (u : f.D j i) (v : f.D n (i+f.x)) : False := by
  obtain ⟨_,h⟩ := g
  have z := h.apart _ (Nat.mod_lt _ (by have := f.geo;omega)) (h.cover u)
  rw [Nat.mod_add_mod] at z
  exact z (h.cover v)

theorem Clear.edge (g : f.Clear) (u : f.D j i) : i+f.x<f.a := by
  have := f.geo
  have := small u
  by_cases h : i+f.x<f.a
  · exact h
  have k : f.D j (i-f.W+f.W) := by rwa [Nat.sub_add_cancel (by omega : f.W≤i)]
  exact False.elim (g.apart (down k) (seed (j:=0) (by omega) (by omega)))

theorem Clear.fold (g : f.Clear) (u : f.D j i) (hi : i<f.W)
    (z : f.W≤i+f.x) (v : f.D n (i+f.x-f.W)) : False := by
  obtain ⟨_,h⟩ := g
  have k := h.apart i hi (by simpa only [Nat.mod_eq_of_lt hi] using h.cover u)
  rw [Nat.mod_eq_sub_mod z] at k
  exact k (h.cover v)

end Wheel
end Wedge
