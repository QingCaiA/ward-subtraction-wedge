import FanRim

namespace Wedge.Fan
variable (f : Fan)

def cell (l i : Nat) := i<f.W ∧ (l<f.k ∨ (l=f.k ∧ i<f.z))
def AOK (j : Nat) := ∀ l i, f.cell l i →
  (¬f.O (j*f.H+(l*f.W+i)) ↔ f.U (j+l) i)
def BOK (j : Nat) := ∀ l i, f.cell l i →
  (f.O (j*f.H+f.a+(l*f.W+i)) ↔ f.B (j+l) i)
def VOK (j : Nat) := ∀ t, t<f.W+f.x → (f.O (j*f.H+2*f.a+t) ↔ f.V j t)
def DOK (j : Nat) := ∀ l i, f.cell l i →
  (f.O (j*f.H+f.c+(l*f.W+i)) ↔ f.D (j+l) i)

structure Correct (j : Nat) : Prop where
  left : f.AOK j
  mid : f.BOK j
  rim : f.VOK j
  right : f.DOK j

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

variable {f : Fan} {j l i t : Nat}

theorem cellShort (h : f.cell l i) : l*f.W+i<f.a := by
  have := f.geo
  rcases h with ⟨u,v|⟨rfl,v⟩⟩
  · have x := Nat.mul_le_mul_right f.W (show l+1≤f.k by omega)
    rw [Nat.succ_mul] at x
    omega
  omega

theorem locate (lo : t<f.a) : ∃ l i, f.cell l i ∧ t=l*f.W+i := by
  have := f.geo
  have p : 0<f.W := by omega
  have c := Nat.mod_lt t p
  have e := Nat.div_add_mod' t f.W
  have d : t/f.W<f.k+1 := (Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.succ_mul];omega)
  refine ⟨t/f.W,t%f.W,⟨c,?_⟩,e.symm⟩
  by_cases s : t/f.W=f.k
  · rw [s] at e;omega
  omega

theorem firstCell (h : i<f.W) : f.cell 0 i := ⟨h,.inl (by have := f.kk;omega)⟩
theorem nextCell (h : i<f.W) : f.cell 1 i := ⟨h,.inl f.kk⟩

theorem atZero (f : Fan) : f.Correct 0 := by
  have := f.geo
  have loss0 (t : Nat) (l : t<f.H) : f.O t ↔ t<f.a ∨ (2*f.a≤t ∧ t<f.b) := by
    rw [Ledger.firstLoss f.moveLaw (by omega) (by omega) (by omega) (by omega) t (by omega)]
    omega
  have neg (l i : Nat) (h : f.cell l i) : ¬f.U (0+l) i := by
    unfold cell at h
    rintro ((b|b)|b)
    · have := bandLow b;omega
    · omega
    omega
  constructor
  · intro l i h
    have := cellShort h
    rw [Nat.zero_mul,Nat.zero_add,loss0 _ (by omega)]
    exact iff_of_false (by omega) (neg l i h)
  · intro l i h
    have := cellShort h
    rw [Nat.zero_mul,Nat.zero_add,loss0 _ (by omega)]
    exact iff_of_false (by omega) (fun p => neg l i h p.1)
  · intro t hi
    rw [Nat.zero_mul,Nat.zero_add,loss0 _ (by omega)]
    have k : ¬f.band 0 (t-f.x) := fun h => by have := bandLow h;omega
    unfold V
    grind -ring only
  intro l i h
  have := cellShort h
  rw [Nat.zero_mul,Nat.zero_add,loss0 _ (by omega)]
  exact iff_of_false (by omega) (fun p => neg l i h (.inl p))

end Wedge.Fan

