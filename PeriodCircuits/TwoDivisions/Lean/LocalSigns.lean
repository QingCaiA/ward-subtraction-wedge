import Riser
namespace Wedge.Stretch
open Lift Lift.Merge

def Arrow (o : Nat → Prop) (u v w n : Nat) :=
  jump o n ∧ o n ∧ jump o (n+u) ∧ ¬jump o (n+v) ∧ ¬jump o (n+w)

def Solo (o : Nat → Prop) (p u v w n : Nat) :=
  Arrow o u v w n ∧ ∀ i, 0<i → i<p → ¬Arrow o u v w (n+i)

namespace Seed
variable (s : Seed) {i n u v w : Nat}

def edge (i : Nat) := decide ((s.val i=0) ≠ (0<i ∧ s.val (i-1)=0))
def lockTest (u v w n : Nat) := decide
  (s.q<n ∧ n+u+u<s.stop ∧ n+v<s.stop ∧ n+u+w<s.stop ∧
   s.edge n=true ∧ s.edge (n+u)=true ∧ s.edge (n+v)≠true ∧ s.edge (n+w)≠true ∧
   s.edge (n+u+u)≠true ∧ s.edge (n+u+w)≠true)

def arrowTest (u v w n : Nat) := decide
  (s.edge n=true ∧ s.val n=0 ∧ s.edge (n+u)=true ∧ s.edge (n+v)≠true ∧ s.edge (n+w)≠true)

def soloTest (u v w n : Nat) := decide
  (s.q<n ∧ n+s.p+u<s.stop ∧ n+s.p+v<s.stop ∧ n+s.p+w<s.stop ∧
   s.arrowTest u v w n=true ∧ ∀ i : Fin s.p, 0<i.val → s.arrowTest u v w (n+i.val)≠true)

theorem edgeSpec (b : s.Base) (l : i<s.stop) :
    s.edge i=true ↔ jump (loss s.a s.b s.c) i := by
  simp only [edge,decide_eq_true_eq,b.code i l,b.code (i-1) (by omega),jump,loss,old]

theorem lockSpec (b : s.Base) (l : s.lockTest u v w n=true) :
    s.q<n ∧ ClosedPair (loss s.a s.b s.c) u v w n := by
  unfold lockTest at l
  rw [decide_eq_true_eq] at l
  obtain ⟨a,c,d,e,t⟩ := l
  refine ⟨a,?_⟩
  unfold ClosedPair Trap
  simp only [← s.edgeSpec b (by omega : n<s.stop),← s.edgeSpec b (by omega : n+u<s.stop),
    ← s.edgeSpec b d,← s.edgeSpec b (by omega : n+w<s.stop),← s.edgeSpec b c,← s.edgeSpec b e]
  exact t

theorem arrowSpec (b : s.Base) (c : n+u<s.stop) (d : n+v<s.stop) (e : n+w<s.stop) :
    s.arrowTest u v w n=true ↔ Arrow (loss s.a s.b s.c) u v w n := by
  simp only [arrowTest,decide_eq_true_eq,Ne,Arrow,s.edgeSpec b (by omega : n<s.stop),
    s.edgeSpec b c,s.edgeSpec b d,s.edgeSpec b e,b.code n (by omega),loss]

theorem soloSpec (b : s.Base) (l : s.soloTest u v w n=true) :
    s.q<n ∧ Solo (loss s.a s.b s.c) s.p u v w n := by
  unfold soloTest at l
  rw [decide_eq_true_eq] at l
  obtain ⟨a,c,d,e,t,j⟩ := l
  refine ⟨a,(s.arrowSpec b (by omega) (by omega) (by omega)).mp t,?_⟩
  exact fun i p q k => j ⟨i,q⟩ p ((s.arrowSpec b (by omega) (by omega) (by omega)).mpr k)

end Seed

variable {s : Seed} {f : Nat → Nat} {a b c p u v w U V W n : Nat}

def Along (s : Seed) (f : Nat → Nat) (u v w U V W : Nat) :=
  Fits (nim s.a s.b s.c) f u U ∧ Fits (nim s.a s.b s.c) f v V ∧ Fits (nim s.a s.b s.c) f w W

theorem carryLock (h : ScaleMap f) (bl : Blocks (loss s.a s.b s.c) (loss a b c) f)
    (k : Along s f u v w U V W) (e : ClosedPair (loss s.a s.b s.c) u v w n) :
    ClosedPair (loss a b c) U V W (f n) := by
  obtain ⟨i,j,l⟩ := k
  unfold ClosedPair Trap
  rw [← lossFit i n e.1,← lossFit j n e.1,← lossFit l n e.1,← lossFit i (n+u) e.2.1,
    ← lossFit l (n+u) e.2.1]
  simp only [bl.atChange h]
  exact e

theorem carryArrow (h : ScaleMap f) (bl : Blocks (loss s.a s.b s.c) (loss a b c) f)
    (k : Along s f u v w U V W) (j : jump (loss s.a s.b s.c) n) :
    Arrow (loss a b c) U V W (f n) ↔ Arrow (loss s.a s.b s.c) u v w n := by
  obtain ⟨i,y,l⟩ := k
  unfold Arrow
  rw [← lossFit i n j,← lossFit y n j,← lossFit l n j]
  simp only [bl.atChange h,bl.atBase h]

end Wedge.Stretch
