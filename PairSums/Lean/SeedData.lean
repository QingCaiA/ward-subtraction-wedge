import StretchExact
namespace Wedge.Stretch
open Masks Lift

structure Seed where
  a : Nat
  b : Nat
  c : Nat
  p : Nat
  q : Nat
  Q : Nat
  x : Nat
  y : Nat
  z : Nat

namespace Seed
variable (s : Seed)

def stop := s.Q+s.p+2*s.c+2
def val (n : Nat) : Nat :=
  if s.x.testBit n then 0 else if s.y.testBit n then 1 else if s.z.testBit n then 2 else 3

def valid : Bool := decide (
  0<s.a ∧ s.a<s.b ∧ s.b<s.c ∧ 0<s.p ∧ 0<s.q ∧ s.q≤s.Q ∧
  test s.a s.b s.c s.stop s.x s.y s.z = true ∧
  win s.x s.q s.c = win s.x (s.q+s.p) s.c ∧
  win s.x s.Q s.c = win s.x (s.Q+s.p) s.c ∧
  win s.y s.Q s.c = win s.y (s.Q+s.p) s.c ∧
  win s.z s.Q s.c = win s.z (s.Q+s.p) s.c ∧
  s.x.testBit (s.q-1+s.p) ≠ s.x.testBit (s.q-1) ∧ s.val (s.Q-1+s.p) ≠ s.val (s.Q-1))

structure Base : Prop where
  pa : 0<s.a
  pb : s.a<s.b
  pc : s.b<s.c
  pos : 0<s.p
  time : s.q≤s.Q
  out : Sharp (loss s.a s.b s.c) s.q s.p
  sg : Sharp (nim s.a s.b s.c) s.Q s.p
  code : ∀ n, n<s.stop → s.val n=nim s.a s.b s.c n

theorem certify (h : s.valid=true) : s.Base := by
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨pa,pb,pc,hp,hq,t,tested,l,o,u,v,cut,finish⟩ := h
  have bits := certified _ _ _ _ _ _ _ pa pb pc tested
  have E (n : Nat) (d : n<s.stop) : s.val n=nim s.a s.b s.c n := by
    obtain ⟨e1,e2,e3⟩ := bits n d
    have := (normalSG s.a s.b s.c n).1
    unfold val
    by_cases c0 : nim s.a s.b s.c n=0
    · rw [ite_eq_left (e1.mpr c0),c0]
    rw [ite_eq_right (mt e1.mp c0)]
    by_cases c1 : nim s.a s.b s.c n=1
    · rw [ite_eq_left (e2.mpr c1),c1]
    rw [ite_eq_right (mt e2.mp c1)]
    by_cases c2 : nim s.a s.b s.c n=2
    · rw [ite_eq_left (e3.mpr c2),c2]
    rw [ite_eq_right (mt e3.mp c2)]
    omega
  refine ⟨pa,pb,pc,hp,t,⟨?_,hq,?_⟩,⟨?_,by omega,?_⟩,E⟩
  · apply loss_extend pa pb pc
    intro n i j
    unfold loss
    rw [← propext (bits _ (by unfold stop;omega)).1,
      ← propext (bits n (by unfold stop;omega)).1,same l n i j]
  · unfold loss
    rw [← propext (bits _ (by unfold stop;omega)).1,← propext (bits _ (by unfold stop;omega)).1]
    grind only
  · apply (full_shift _ _ _ _ _ pa pb pc).mp
    intro n i j
    rw [← E _ (by unfold stop;omega),← E n (by unfold stop;omega)]
    unfold val
    rw [same o n i j,same u n i j,same v n i j]
  rwa [← E _ (by unfold stop;omega),← E _ (by unfold stop;omega)]

end Seed
end Wedge.Stretch
