import WheelData
namespace Wedge.Wheel
variable (f : Wheel)

def First (j : Nat) := ∀ i, i<f.a → (¬f.O (j*f.H+i) ↔ f.D j i)
def Second (j : Nat) := ∀ i, i<f.a → (f.O (j*f.H+f.a+i) ↔ f.M j i)
def Third (j : Nat) := ∀ i, i<f.W+f.x → (f.O (j*f.H+2*f.a+i) ↔ f.Rim j i)
def Last (j : Nat) := ∀ i, i<f.a → (f.O (j*f.H+f.c+i) ↔ f.D j i)

structure Correct (j : Nat) : Prop where
  left : f.First j
  mid : f.Second j
  rim : f.Third j
  right : f.Last j

theorem moveLaw : MoveLaw f.O f.a f.b f.c :=
  law (by have := f.geo;omega) (by have := f.geo;omega) (by have := f.geo;omega)

theorem atNext (j i : Nat) :
    f.O ((j+1)*f.H+i) ↔ ¬f.O (j*f.H+f.c+i) ∧
      ¬f.O (j*f.H+f.a+f.W+i) ∧ ¬f.O (j*f.H+f.a+i) := by
  have := f.geo
  rw [← Classical.not_not (a:=f.O _),f.moveLaw,Nat.succ_mul,
    show j*f.H+f.H+i-f.a=j*f.H+f.c+i by omega,
    show j*f.H+f.H+i-f.b=j*f.H+f.a+f.W+i by omega,
    show j*f.H+f.H+i-f.c=j*f.H+f.a+i by omega]
  grind -ring only

theorem atMid (j i : Nat) :
    f.O ((j+1)*f.H+f.a+i) ↔ ¬f.O ((j+1)*f.H+i) ∧
      ¬f.O (j*f.H+2*f.a+f.W+i) ∧ ¬f.O (j*f.H+2*f.a+i) := by
  have := f.geo
  rw [← Classical.not_not (a:=f.O _),f.moveLaw,Nat.succ_mul,
    show j*f.H+f.H+f.a+i-f.a=j*f.H+f.H+i by omega,
    show j*f.H+f.H+f.a+i-f.b=j*f.H+2*f.a+f.W+i by omega,
    show j*f.H+f.H+f.a+i-f.c=j*f.H+2*f.a+i by omega]
  grind -ring only

theorem atRim (j i : Nat) :
    f.O ((j+1)*f.H+2*f.a+i) ↔ ¬f.O ((j+1)*f.H+f.a+i) ∧
      ¬f.O ((j+1)*f.H+i-f.x) ∧ ¬f.O (j*f.H+f.c+(f.a+i-f.W-f.x)) := by
  have := f.geo
  rw [← Classical.not_not (a:=f.O _),f.moveLaw,Nat.succ_mul,
    show j*f.H+f.H+2*f.a+i-f.a=j*f.H+f.H+f.a+i by omega,
    show j*f.H+f.H+2*f.a+i-f.b=j*f.H+f.H+i-f.x by omega,
    show j*f.H+f.H+2*f.a+i-f.c=j*f.H+f.c+(f.a+i-f.W-f.x) by omega]
  grind -ring only

theorem atRight (j i : Nat) :
    f.O (j*f.H+f.c+i) ↔ ¬f.O (j*f.H+f.a+f.W+f.x+i) ∧
      ¬f.O (j*f.H+f.W+i) ∧ ¬f.O (j*f.H+i) := by
  have := f.geo
  rw [← Classical.not_not (a:=f.O _),f.moveLaw,
    show j*f.H+f.c+i-f.a=j*f.H+f.a+f.W+f.x+i by omega,
    show j*f.H+f.c+i-f.b=j*f.H+f.W+i by omega,
    show j*f.H+f.c+i-f.c=j*f.H+i by omega]
  grind -ring only

theorem opening : f.Correct 0 := by
  have := f.geo
  have h (i : Nat) (l : i<f.H) : f.O i ↔ i<f.a ∨ (2*f.a≤i ∧ i<f.b) := by
    rw [Ledger.firstLoss f.moveLaw (by omega) (by omega) (by omega) (by omega) i (by omega)]
    omega
  constructor <;> intro i l <;>
    rw [Nat.zero_mul,Nat.zero_add,h _ (by omega)] <;> simp only [M,Rim,Dstart] <;> grind -ring only

variable {f : Wheel} {i j : Nat}

theorem shifted (p : f.Correct j) (l : i<f.a) :
    f.O (j*f.H+f.a+f.W+i) ↔ f.D (j+1) i := by
  have := f.geo
  by_cases u : i+f.W<f.a
  · rw [show j*f.H+f.a+f.W+i=j*f.H+f.a+(i+f.W) by omega,p.mid _ u,Dstep,M]
    grind -ring only
  rw [show j*f.H+f.a+f.W+i=j*f.H+2*f.a+(i+f.W-f.a) by omega,p.rim _ (by omega),Dstep,Rim,M,
    show i+f.W-f.a-f.x=i+f.W-f.P by omega]
  grind -ring only

theorem leftNext (p : f.Correct j) : f.First (j+1) := by
  intro i l
  have k : f.D j i → f.D (j+1) i := next
  rw [f.atNext,p.right _ l,shifted p l,p.mid _ l,M]
  grind only

theorem midNext (g : f.Clear) (p : f.Correct j) (z : f.First (j+1)) : f.Second (j+1) := by
  intro i l
  have := f.geo
  rw [f.atMid,z _ l,M,and_comm]
  by_cases v : i<f.x
  · have k := (p.rim i (by omega)).mpr (.inl v)
    grind -ring only
  by_cases y : f.D (j+1) i
  · have no (n : Nat) : ¬f.D n (i-f.x) := fun b =>
      g.apart b (show f.D (j+1) (i-f.x+f.x) by rwa [Nat.sub_add_cancel (by omega)])
    have ban : ¬f.O (j*f.H+2*f.a+i) := by
      by_cases h : i<f.W+f.x
      · rw [p.rim _ h,Rim,M]
        have := no j
        grind only
      rw [show j*f.H+2*f.a+i=j*f.H+f.c+(i-f.x-f.W) by omega,p.right _ (by omega)]
      intro b
      have d := up b (by omega)
      rw [Nat.sub_add_cancel (by omega : f.W≤i-f.x)] at d
      exact no _ d
    rw [show j*f.H+2*f.a+f.W+i=j*f.H+f.c+(i-f.x) by omega,p.right _ (by omega)]
    have := no j
    grind -ring only
  grind only

end Wedge.Wheel
