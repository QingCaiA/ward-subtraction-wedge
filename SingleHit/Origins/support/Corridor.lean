import Traffic
namespace Wedge
structure Corridor (o : Nat → Prop) (q U d e f : Nat) : Prop where
  law : MoveLaw o d e f
  td : d ≤ e+f
  te : e ≤ d+f
  tf : f ≤ d+e
  back : ∀ t, q ≤ t → t < U → ¬Hole o t d e f
  apart : ∀ t, q ≤ t → t+(d+e+f) < U → o t → ¬o (t+(d+e+f))

namespace Corridor
variable {o : Nat → Prop} {q U d e f : Nat} (h : Corridor o q U d e f)
include h

theorem rot : Corridor o q U e f d := by
  refine ⟨h.law.rot,by have := h.te;omega,by have := h.tf;omega,h.td,?_,?_⟩
  · rintro t l j ⟨a,b,c,k⟩
    exact h.back t l j ⟨a,k,b,c⟩
  · intro t l j u
    rw [show e+f+d=d+e+f by omega]
    exact h.apart _ l (by omega) u

theorem swap : Corridor o q U e d f := by
  refine ⟨h.law.swap,h.te,h.td,by have := h.tf;omega,?_,?_⟩
  · rintro t l j ⟨a,b,c,k⟩
    exact h.back t l j ⟨a,c,b,k⟩
  · intro t l j u
    rw [show e+d+f=d+e+f by omega]
    exact h.apart _ l (by omega) u

theorem along {t : Nat} (a : o t) : o (t+(e+f)) ↔ ¬o (t+(e+f-d)) := by
  have := h.td
  rw [h.law.rot.splitPair t a,show t+(e+f)-d=t+(e+f-d) by omega,and_iff_right (by omega : d ≤ t+(e+f))]

theorem square {t : Nat} (l : q ≤ t) (z0 : t+f < U) (a : o t) (b : o (t+(e+f-d)))
    (c : o (t+(d+f-e))) : o (t+2*f) := by
  have := h.td
  have := h.te
  have z := h.law.rot.rot.push _ a
  apply Classical.byContradiction
  intro k
  apply h.back (t+f) (by omega) z0
  refine ⟨z,?_,?_,?_⟩
  · have v := h.law.rot.push _ c
    rwa [show t+f+d=t+(d+f-e)+e by omega]
  · have v := h.law.push _ b
    rwa [show t+f+e=t+(e+f-d)+d by omega]
  · rwa [show t+f+f=t+2*f by omega]

theorem turn {t : Nat} (l : q ≤ t) (z0 : t+(d+e+f) < U) (a : o t) (b : o (t+(e+f-d))) (c : o (t+2*f)) :
    o (t+(d+e)) ∧ o (t+(d+e)+(e+f-d)) ∧ o (t+(d+e)+2*f) := by
  have := h.td
  have := h.te
  have := h.tf
  have N := h.apart _ l z0 a
  have noMid : ¬o (t+(e+f-d)+(d+e-f)) := by
    intro u
    have v := h.rot.square (t:=t+(e+f-d)) (by omega) (by omega) b
      (by rwa [show t+(e+f-d)+(f+d-e)=t+2*f by omega])
      (by rwa [show t+(e+f-d)+(e+d-f)=t+(e+f-d)+(d+e-f) by omega])
    exact N (by rwa [show t+(d+e+f)=t+(e+f-d)+2*d by omega])
  have noStart : ¬o (t+(d+e-f)) := by
    intro u
    have v := h.rot.rot.square l (by omega) a u (by rwa [show t+(f+e-d)=t+(e+f-d) by omega])
    apply noMid
    rwa [show t+(e+f-d)+(d+e-f)=t+2*e by omega]
  refine ⟨(h.rot.rot.along a).mpr noStart,?_,?_⟩
  · rw [show t+(d+e)+(e+f-d)=t+(e+f-d)+(d+e) by omega]
    exact (h.rot.rot.along b).mpr noMid
  · rw [show t+(d+e)+2*f=t+2*f+(d+e) by omega]
    exact (h.rot.rot.along c).mpr (by rwa [show t+2*f+(d+e-f)=t+(d+e+f) by omega])

theorem finiteTurn {t K C : Nat} (l : q ≤ t) (cap : t+K*C+C < U)
    (sum : C=d+e+f) (x : Link o d e f t) (c : o (t+2*f)) :
    Run (Link o d e f) t (d+e) (K+1) := by
  have R (i : Nat) (hi : i ≤ K) : Link o d e f (t+i*(d+e)) ∧ o (t+i*(d+e)+2*f) := by
    induction i with
    | zero => simp only [Nat.zero_mul,Nat.add_zero];exact ⟨x,c⟩
    | succ i ih =>
      have r := ih (by omega)
      have sz := Nat.mul_le_mul (show i ≤ K by omega) (show d+e ≤ C by omega)
      obtain ⟨A,B,Z⟩ := h.turn (by omega) (by omega) r.1.1 r.1.2 r.2
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact ⟨⟨A,B⟩,Z⟩
  exact fun i hi => (R i (by omega)).1

theorem finiteLines {t K C : Nat} (l : q ≤ t) (cap : t+K*C+K*C+C < U)
    (sum : C=d+e+f) (x : Link o d e f t) :
    ∃ n L, t ≤ n ∧ n ≤ t+K*C ∧ (L=d+e ∨ L=d+f) ∧
      Run (Link o d e f) n L (K+1) := by
  by_cases u : ∃ i, i ≤ K ∧ Link o d e f (t+i*(d+f)) ∧ o (t+i*(d+f)+2*f)
  · obtain ⟨i,hi,z,c⟩ := u
    have sz := Nat.mul_le_mul hi (show d+f ≤ C by omega)
    exact ⟨t+i*(d+f),d+e,by omega,by omega,.inl rfl,h.finiteTurn (by omega) (by omega) sum z c⟩
  refine ⟨t,d+f,by omega,by omega,.inr rfl,?_⟩
  have := h.td
  have := h.te
  intro i
  induction i with
  | zero => intro;simpa using x
  | succ i ih =>
    intro hi
    have g := ih (by omega)
    let s := t+i*(d+f)
    have a : o s := g.1
    have b : o (s+(e+f-d)) := g.2
    have sz := Nat.mul_le_mul (show i ≤ K by omega) (show d+f ≤ C by omega)
    have bad : ¬o (s+2*f) := fun c => u ⟨i,by omega,g,c⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine ⟨(h.swap.along a).mpr (fun c => bad (h.square (by unfold s;omega)
      (by unfold s;omega) a b c)),?_⟩
    rw [show t+i*(d+f)+(d+f)+(e+f-d)=s+(e+f-d)+(d+f) by unfold s;omega]
    apply (h.swap.along b).mpr
    rwa [show s+(e+f-d)+(d+f-e)=s+2*f by omega]

end Corridor

namespace Play
variable (w : Play)

theorem corridor {q U : Nat} (s : w.Zone) (H : ∀ t, q ≤ t → t < U → ¬w.J t) :
    Corridor w.O q U w.a w.b w.c := by
  have := w.ha
  have := w.hb
  have := w.hc
  have g := s
  unfold Zone Narrow at g
  refine ⟨w.lawO,by omega,by omega,by omega,H,?_⟩
  intro t l j a b
  apply H (t+w.a) (by omega) (by omega)
  apply w.crashHole s _ t (by omega) (.inl ⟨rfl,rfl,rfl⟩)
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


