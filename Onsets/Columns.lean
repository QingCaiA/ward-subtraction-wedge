import Intervals
namespace Wedge

def Link (o : Nat → Prop) (d e f t : Nat) := o t ∧ o (t+(e+f-d))
def Column (o : Nat → Prop) (t D : Nat) := ∀ i, o (t+i*D)

structure Triangle (o : Nat → Prop) (q d e f : Nat) : Prop where
  law : MoveLaw o d e f
  td : d ≤ e+f
  te : e ≤ d+f
  tf : f ≤ d+e
  back : ∀ t, q ≤ t → ¬Hole o t d e f
  apart : ∀ t, q ≤ t → o t → ¬o (t+(d+e+f))

namespace Triangle
variable {o : Nat → Prop} {q d e f : Nat} (h : Triangle o q d e f)
include h

theorem rot : Triangle o q e f d := by
  refine ⟨h.law.rot,by have := h.te;omega,by have := h.tf;omega,h.td,?_,?_⟩
  · rintro t l ⟨a,b,c,k⟩
    exact h.back t l ⟨a,k,b,c⟩
  · intro t l u
    rw [show e+f+d=d+e+f by omega]
    exact h.apart _ l u

theorem swap : Triangle o q e d f := by
  refine ⟨h.law.swap,h.te,h.td,by have := h.tf;omega,?_,?_⟩
  · rintro t l ⟨a,b,c,k⟩
    exact h.back t l ⟨a,c,b,k⟩
  · intro t l u
    rw [show e+d+f=d+e+f by omega]
    exact h.apart _ l u

theorem along {t : Nat} (a : o t) : o (t+(e+f)) ↔ ¬o (t+(e+f-d)) := by
  have := h.td
  rw [h.law.rot.splitPair t a,show t+(e+f)-d=t+(e+f-d) by omega,and_iff_right (by omega : d ≤ t+(e+f))]

theorem square {t : Nat} (l : q ≤ t) (a : o t) (b : o (t+(e+f-d)))
    (c : o (t+(d+f-e))) : o (t+2*f) := by
  have := h.td
  have := h.te
  have z := h.law.rot.rot.push _ a
  apply Classical.byContradiction
  intro k
  apply h.back (t+f) (by omega)
  refine ⟨z,?_,?_,?_⟩
  · have v := h.law.rot.push _ c
    rwa [show t+f+d=t+(d+f-e)+e by omega]
  · have v := h.law.push _ b
    rwa [show t+f+e=t+(e+f-d)+d by omega]
  · rwa [show t+f+f=t+2*f by omega]

theorem turn {t : Nat} (l : q ≤ t) (a : o t) (b : o (t+(e+f-d))) (c : o (t+2*f)) :
    o (t+(d+e)) ∧ o (t+(d+e)+(e+f-d)) ∧ o (t+(d+e)+2*f) := by
  have := h.td
  have := h.te
  have := h.tf
  have N := h.apart _ l a
  have noMid : ¬o (t+(e+f-d)+(d+e-f)) := by
    intro u
    have v := h.rot.square (t:=t+(e+f-d)) (by omega) b
      (by rwa [show t+(e+f-d)+(f+d-e)=t+2*f by omega])
      (by rwa [show t+(e+f-d)+(e+d-f)=t+(e+f-d)+(d+e-f) by omega])
    exact N (by rwa [show t+(d+e+f)=t+(e+f-d)+2*d by omega])
  have noStart : ¬o (t+(d+e-f)) := by
    intro u
    have v := h.rot.rot.square l a u (by rwa [show t+(f+e-d)=t+(e+f-d) by omega])
    apply noMid
    rwa [show t+(e+f-d)+(d+e-f)=t+2*e by omega]
  refine ⟨(h.rot.rot.along a).mpr noStart,?_,?_⟩
  · rw [show t+(d+e)+(e+f-d)=t+(e+f-d)+(d+e) by omega]
    exact (h.rot.rot.along b).mpr noMid
  · rw [show t+(d+e)+2*f=t+2*f+(d+e) by omega]
    exact (h.rot.rot.along c).mpr (by rwa [show t+2*f+(d+e-f)=t+(d+e+f) by omega])

theorem repeatTurn {t : Nat} (l : q ≤ t) (x : Link o d e f t) (c : o (t+2*f)) :
    Column (Link o d e f) t (d+e) := by
  have R (i : Nat) : Link o d e f (t+i*(d+e)) ∧ o (t+i*(d+e)+2*f) := by
    induction i with
    | zero => simp only [Nat.zero_mul,Nat.add_zero];exact ⟨x,c⟩
    | succ i ih =>
      obtain ⟨A,B,C⟩ := h.turn (by omega) ih.1.1 ih.1.2 ih.2
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact ⟨⟨A,B⟩,C⟩
  exact fun i => (R i).1

theorem lines {t : Nat} (l : q ≤ t) (x : Link o d e f t) :
    Column (Link o d e f) t (d+f) ∨
      ∃ j, Column (Link o d e f) (t+j*(d+f)) (d+e) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no i
  have := h.td
  have := h.te
  induction i with
  | zero => simpa using x
  | succ i ih =>
    let s := t+i*(d+f)
    have a : o s := ih.1
    have b : o (s+(e+f-d)) := ih.2
    have u : ¬o (s+2*f) := fun c => no ⟨i,h.repeatTurn (by omega) ih c⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine ⟨(h.swap.along a).mpr (fun c => u (h.square (by unfold s;omega) a b c)),?_⟩
    rw [show t+i*(d+f)+(d+f)+(e+f-d)=s+(e+f-d)+(d+f) by unfold s;omega]
    apply (h.swap.along b).mpr
    rwa [show s+(e+f-d)+(d+f-e)=s+2*f by omega]

end Triangle

namespace Play
variable (w : Play)

theorem triangle {p q : Nat} (s : w.Zone) (hp : 0 < p) (per : Period w.O q p) :
    Triangle w.O q w.a w.b w.c := by
  have := w.ha
  have := w.hb
  have := w.hc
  have g := s
  unfold Zone Narrow at g
  refine ⟨w.lawO,by omega,by omega,by omega,w.future hp per,?_⟩
  intro t l a b
  apply (w.noCrash s hp per t l).1
  have x := (not_congr (w.lawO.splitPair t a)).mp (by
    intro y
    exact w.lawO.rot.rot.push _ y (by rwa [show t+(w.a+w.b)+w.c=t+(w.a+w.b+w.c) by omega]))
  have y := (not_congr (w.lawO.rot.rot.swap.splitPair t a)).mp (by
    intro y
    exact w.lawO.rot.push _ y (by rwa [show t+(w.a+w.c)+w.b=t+(w.a+w.b+w.c) by omega]))
  have xt := Classical.byContradiction x
  have yt := Classical.byContradiction y
  have k (i : Nat) (z : w.O i) : w.Z i := by unfold Z;rw [w.tag];exact z
  refine ⟨k _ a,?_,?_⟩
  · rw [show (t:Int)+w.a+w.b-w.c=↑(t+(w.a+w.b)-w.c) by omega]
    exact k _ xt.2
  · rw [show (t:Int)+w.a+w.c-w.b=↑(t+(w.a+w.c)-w.b) by omega]
    exact k _ yt.2

end Play
end Wedge

