import Support
namespace Wedge

def leap {α : Type} (T : α → α) (k : Nat) : α → α :=
  Nat.rec T (fun _ f => fun v => f (f v)) k

def unionBlock {α : Type} (T : α → α) (label : α → Nat) (k : Nat) : α → Nat → Prop :=
  Nat.rec (fun x y => label x = y)
    (fun i U => fun x y => U x y ∨ U (leap T i x) y) k

theorem leap_spec {α : Type} (T : α → α) (path : Nat → α)
    (h : ∀ n, T (path n) = path (n+1)) (k n : Nat) :
    leap T k (path n) = path (n+2^k) := by
  induction k generalizing n with
  | zero => exact h _
  | succ k ih =>
    change leap T k (leap T k (path n)) = _
    rw [ih,ih,Nat.pow_succ,show n+2^k+2^k=n+2^k*2 by omega]

theorem block_spec {α : Type} (T : α → α) (path : Nat → α)
    (h : ∀ n, T (path n) = path (n+1)) (label : α → Nat) (k n : Nat) :
    unionBlock T label k (path n) = visits (fun i => label (path (n+i))) (2^k) := by
  induction k generalizing n with
  | zero =>
    funext y
    apply propext
    change label (path n) = y ↔ ∃ i, i < 1 ∧ label (path (n+i)) = y
    refine ⟨fun e => ⟨0,by omega,e⟩,?_⟩
    rintro ⟨i,u,v⟩
    rwa [show i=0 by omega] at v
  | succ k ih =>
    funext y
    change (unionBlock T label k (path n) y ∨ unionBlock T label k (leap T k (path n)) y) = _
    rw [leap_spec T path h,ih,ih,Nat.pow_succ]
    apply propext
    simp only [visits]
    constructor
    · rintro (⟨i,u,v⟩|⟨i,u,v⟩)
      · exact ⟨i,by omega,v⟩
      · exact ⟨2^k+i,by omega,by rwa [← Nat.add_assoc]⟩
    · rintro ⟨i,u,v⟩
      by_cases j : i < 2^k
      · exact .inl ⟨i,j,v⟩
      exact .inr ⟨i-2^k,by omega,by rwa [show n+2^k+(i-2^k)=n+i by omega]⟩

noncomputable def mass {α : Type} (T : α → α) (label : α → Nat) (k : Nat) (x : α) :=
  weight (2^k) (unionBlock T label k x)

theorem masses {α : Type} (T : α → α) (path : Nat → α)
    (h : ∀ n, T (path n) = path (n+1)) (label : α → Nat)
    {p q k : Nat} (g : Signature (fun i => label (path i)) q p)
    (pos : 0 < p) (bound : ∀ i, label (path i) < 2^k) :
    mass T label k (path 0) = q+p ∧ mass T label k (leap T k (path 0)) = p := by
  unfold mass
  rw [leap_spec T path h,Nat.zero_add,block_spec T path h,block_spec T path h]
  simp only [Nat.zero_add]
  exact ⟨weight_formula g pos bound,lateWeight g pos bound⟩

namespace Play
variable (w : Play)

abbrev Board := Fin w.c → Fin 4

def readCell (x : w.Board) (i : Nat) : Nat :=
  if hi : i < w.c then (x ⟨i,hi⟩).val else 0

def nextCell (x : w.Board) :=
  missing (w.readCell x (w.c-w.a)) (w.readCell x (w.c-w.b)) (w.readCell x 0)

def advance (x : w.Board) : w.Board := fun i =>
  if h : i.val+1 < w.c then x ⟨i.val+1,h⟩ else
    ⟨w.nextCell x, Nat.lt_succ_of_le (missing_spec _ _ _).2⟩

def seed : w.Board := fun i =>
  if i.val < w.a then 0 else if i.val < 2*w.a then 1 else if i.val < w.b then 0 else 2

noncomputable def path (n : Nat) : w.Board :=
  fun i => ⟨w.S (n+i.val),Nat.lt_succ_of_le (w.val _)⟩

theorem pathRead (n i : Nat) (h : i < w.c) :
    w.readCell (w.path n) i = w.S (n+i) := by
  simp [readCell,path,h]

theorem orbitStep (n : Nat) : w.advance (w.path n) = w.path (n+1) := by
  have := w.ha
  have := w.hb
  have := w.hc
  funext i
  apply Fin.ext
  unfold advance
  split
  · change w.S (n+(i.val+1)) = w.S (n+1+i.val)
    rw [show n+(i.val+1)=n+1+i.val by omega]
  · change w.nextCell (w.path n) = w.S (n+1+i.val)
    rw [show n+1+i.val=n+w.c by omega]
    unfold nextCell
    rw [w.pathRead _ _ (by omega),w.pathRead _ _ (by omega),w.pathRead _ _ (by omega)]
    unfold S
    conv => rhs;rw [nim]
    rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel,Nat.add_zero,show n+w.c-w.a=n+(w.c-w.a) by omega,
      show n+w.c-w.b=n+(w.c-w.b) by omega]

theorem fromSeed (s : w.Zone) : w.seed = w.path 0 := by
  have := w.ha
  have := w.hb
  have := w.hc
  unfold Zone Narrow at s
  have early (n : Nat) (h : n < w.a) : w.S n = 0 := by
    unfold S
    rw [nim,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  have second (n : Nat) (h : w.a ≤ n) (k : n < 2*w.a) : w.S n = 1 := by
    have e := w.one (n-w.a)
    rw [Nat.sub_add_cancel h] at e
    exact e.mpr (early _ (by omega))
  funext i
  apply Fin.ext
  have h := i.isLt
  change (w.seed i).val = w.S (0+i.val)
  rw [Nat.zero_add]
  unfold seed
  split
  · exact (early _ (by omega)).symm
  split
  · exact (second _ (by omega) (by omega)).symm
  have e := second (i.val-w.a) (by omega) (by omega)
  unfold S at e ⊢
  split
  · rw [nim,ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),e]
    rfl
  · have z := early (i.val-w.b) (by omega)
    unfold S at z
    rw [nim,ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right (by omega),e,z]
    rfl
end Play
end Wedge
