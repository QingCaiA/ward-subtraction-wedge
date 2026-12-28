import DelayBound
namespace Wedge.Single
open Lift.Merge

def Red (o : Nat → Prop) (u w n : Nat) := o n ∧ ¬o (n+(u+w))
def Blue (o : Nat → Prop) (u w n : Nat) := o (n+u) ∧ ¬o (n+w)

structure Only (o : Nat → Prop) (p q u v w : Nat) : Prop where
  stage : Stage o p q
  tri : Triangle o q u v w
  pu : 0<u
  pv : 0<v
  pw : 0<w
  hit : p ∣ u+v
  miss1 : ¬p ∣ u+w
  miss2 : ¬p ∣ v+w

variable {o : Nat → Prop} {q p u v w t n m L : Nat}

theorem Only.per (h : Only o p q u v w) : Period o q (u+v) :=
  (h.stage.2 _ _ (by have := h.pu;omega)).mpr ⟨h.hit,Nat.le_refl _⟩

theorem Only.swap (h : Only o p q u v w) : Only o p q v u w :=
  ⟨h.stage,h.tri.swap,h.pv,h.pu,h.pw,by rw [Nat.add_comm];exact h.hit,h.miss2,h.miss1⟩

theorem Only.noColumn (h : Only o p q u v w) (l : q≤t) (c : Column o t (v+w)) : False := by
  have off := h.tri.columnClear h.stage.1 h.stage.per h.pu h.pv h.pw l c
  apply h.miss2
  apply ((h.stage.2 q (v+w) (by have := h.pv;omega)).mp _).1
  apply Period.stepClosed h.stage.1 h.stage.per
  intro i k z
  exact (h.tri.along z).mpr (fun y => off i k ⟨z,y⟩)

theorem Red.gap (h : Only o p q u v w) (k : q≤t) (z : Red o u w t) : ¬o (t+u+u) := by
  intro y
  have x : Link o v w u t := by
    refine ⟨z.1,Classical.byContradiction (fun g => z.2 ?_)⟩
    rw [Nat.add_comm u w]
    exact (h.tri.rot.along z.1).mpr g
  have l := h.tri.rot.repeatTurn k x (by rwa [show t+2*u=t+u+u by omega])
  exact h.noColumn k (fun i => (l i).1)

theorem Blue.gap (h : Only o p q u v w) (k : q≤t) (z : Blue o u w t) : ¬o (t+v) := by
  have r : Red o v w (t+u) := by
    refine ⟨z.1,?_⟩
    rw [show t+u+(v+w)=t+w+(u+v) by omega,h.per _ (by omega)]
    exact z.2
  have g := r.gap h.swap (by omega)
  rwa [show t+u+v+v=t+v+(u+v) by omega,h.per _ (by omega)] at g

theorem Only.both (h : Only o p q u v w) (N : Nat) (k : q≤N) :
    (∃ n, N≤n ∧ Red o u w n) ∧ (∃ n, N≤n ∧ Blue o u w n) := by
  have aux {i j : Nat} (z : Only o p q i j w) (m : Nat) (l : q≤m) :
      ∃ n, m≤n ∧ Red o i w n := by
    apply Classical.byContradiction
    intro no
    apply z.miss1
    apply ((z.stage.2 m (i+w) (by have := z.pu;omega)).mp _).1
    apply Period.stepClosed z.stage.1 (z.stage.per.later l)
    intro n a b
    exact Classical.byContradiction (fun g => no ⟨n,a,b,g⟩)
  refine ⟨aux h _ k,?_⟩
  obtain ⟨i,l,z⟩ := aux h.swap (N+u) (by omega)
  refine ⟨i-u,by omega,by rw [Nat.sub_add_cancel (by omega)];exact z.1,?_⟩
  have g := z.2
  rwa [show i+(v+w)=i-u+w+(u+v) by omega,h.per _ (by omega)] at g

theorem meeting (h : Only o p q u v w) (k : q+L≤n) :
    (Trap (apartAt o L) u v w n ∧ o n ↔ Red o u w n ∧ Blue o u w (n-L)) ∧
    (Trap (apartAt o L) u v w n ∧ ¬o n ↔ Blue o u w n ∧ Red o u w (n-L)) := by
  have diff (i : Nat) (l : L≤i) : apartAt o L i ↔ o i ≠ o (i-L) := by
    rw [apartAt,and_iff_right l]
  have sides (i : Nat) (l : q≤i) : (o i → ¬o (i+u) ∧ ¬o (i+v) ∧ ¬o (i+w)) ∧
      (o (i+u) → ¬o (i+u+u) ∧ ¬o (i+u+w)) ∧
      (o i → ¬o (i+u+w) → ¬o (i+u+u)) ∧
      (o (i+u) → ¬o (i+w) → ¬o (i+v)) :=
    ⟨fun y => ⟨h.tri.law.push _ y,h.tri.law.rot.push _ y,h.tri.law.rot.rot.push _ y⟩,
      fun y => ⟨h.tri.law.push _ y,h.tri.law.rot.rot.push _ y⟩,
      fun y z => Red.gap h l ⟨y,by rwa [← Nat.add_assoc]⟩,fun y z => Blue.gap h l ⟨y,z⟩⟩
  have := sides n (by omega)
  have := sides (n-L) (by omega)
  unfold Trap Red Blue
  rw [diff _ (by omega),diff _ (by omega),diff _ (by omega),diff _ (by omega),
    diff _ (by omega),diff _ (by omega),
    show n+u-L=n-L+u by omega,show n+v-L=n-L+v by omega,show n+w-L=n-L+w by omega,
    show n+u+u-L=n-L+u+u by omega,show n+u+w-L=n-L+u+w by omega,
    ← Nat.add_assoc n u w,← Nat.add_assoc (n-L) u w]
  grind (splits := 40) only

end Wedge.Single
