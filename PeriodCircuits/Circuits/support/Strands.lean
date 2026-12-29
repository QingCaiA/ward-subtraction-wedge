import Tiling
import WalkMargin

namespace Wedge.Strands
open Single Walk Ledger Tiling
variable {o : Nat → Prop} {p q u v w i N : Nat} {f z : Nat → Nat}
noncomputable def red (o : Nat → Prop) (u w i : Nat) : Int := bit (Red o u w i)
noncomputable def blue (o : Nat → Prop) (u w i : Nat) : Int := bit (Blue o u w i)
noncomputable def occ (o : Nat → Prop) (w i : Nat) : Int := bit (o (i+w))

theorem gradient (s : Only o p q u v w) (l : q≤i) :
    red o u w i - red o u w (i+v) = (bit (o i):Int) - bit (o (i+(u+w))) := by
  have a := s.tri.law.right i (s.tri.back _ l)
  have b := s.tri.law.push (i+w)
  rw [show i+w+u=i+(u+w) by omega] at b
  have c := s.tri.law.rot.rot.push (i+u)
  rw [Nat.add_assoc] at c
  have d := s.tri.swap.along (t:=i+v)
  have := s.tri.te
  rw [show i+v+(u+w)=i+w+(u+v) by omega,s.per _ (by omega),
    show i+v+(u+w-v)=i+(u+w) by omega] at d
  unfold red Red bit
  rw [show i+v+(u+w)=i+w+(u+v) by omega,s.per _ (by omega)]
  grind -ring only

theorem swapColor (s : Only o p q u v w) (l : q≤i) :
    blue o u w i = red o v w (i+u) := by
  unfold red blue Red Blue
  rw [show i+u+(v+w)=i+w+(u+v) by omega,s.per _ (by omega)]

theorem splitRow (s : Only o p q u v w) (l : q≤i) :
    red o u w i + blue o u w i + occ o w i + occ o w (i+u) = 1 := by
  have d := tile s.tri s.per l
  have a := s.tri.swap.law.rot.splitPair i
  have b := s.tri.law.rot.splitPair (i+u)
  rw [show i+u+(v+w)=i+w+(u+v) by omega,s.per _ (by omega)] at b
  unfold F cross bit at d
  rw [show i+u+(v+w)=i+w+(u+v) by omega] at d
  unfold red blue Red Blue occ bit
  rw [Nat.add_assoc i u w]
  grind -ring only

theorem deltaE (s : Only o p q u v w) (l : q≤i) :
    red o u w (i+u+(v+w)) - red o u w (i+(v+w)) =
    occ o w i - occ o w (i+(u+w)) := by
  have h := gradient s (show q≤i+w by omega)
  unfold red Red at h ⊢
  unfold occ
  rw [show i+u+(v+w)=i+w+(u+v) by omega,s.per _ (by omega),
    show i+w+(u+v)+(u+w)=i+w+(u+w)+(u+v) by omega,s.per _ (by omega),
    show i+(v+w)=i+w+v by omega,show i+(u+w)+w=i+w+(u+w) by omega]
  exact h

theorem deltaF (s : Only o p q u v w) (l : q≤i) :
    blue o u w (i+(v+w)) - blue o u w (i+u+(v+w)) =
    occ o w i - occ o w (i+(v+w)) := by
  rw [swapColor s (by omega),swapColor s (by omega),
      show i+u+(v+w)+u=i+(v+w)+u+u by omega,gradient s.swap (by omega)]
  unfold occ
  rw [show i+(v+w)+u=i+w+(u+v) by omega,s.per _ (by omega),
      show i+w+(u+v)+(v+w)=i+(v+w)+w+(u+v) by omega,s.per _ (by omega)]

/-- Transport is bijective on the marked phases. -/
theorem conserve (s : Only o p q u v w) (l : q≤i) :
    red o u w (i+(v+w)) + blue o u w (i+(u+w)) = red o u w i + blue o u w i := by
  have x := deltaE s l
  have y := deltaE s (show q≤i+u by omega)
  have a := splitRow s l
  have b := splitRow s (show q≤i+(u+w) by omega)
  rw [show i+u+(u+w)=i+(u+w)+u by omega,
    show i+u+u+(v+w)=i+(u+w)+(u+v) by omega] at y
  have e : red o u w (i+(u+w)+(u+v)) = red o u w (i+(u+w)) := by
    unfold red Red
    rw [s.per _ (by omega),Nat.add_right_comm (i+(u+w)) (u+v),s.per _ (by omega)]
  rw [e] at y
  omega

noncomputable def fee (o : Nat → Prop) (u v w i b : Nat) : Int :=
  if b=0 then red o u w (i+(v+w)) else -blue o u w (i+(v+w))

noncomputable def walkSum (F : Nat → Int) (n : Nat) : Int :=
  Nat.rec 0 (fun i x => x + F i) n

theorem walkAdd (F : Nat → Int) (n : Nat) : walkSum F (n+1)=walkSum F n+F n := rfl

noncomputable def cost (o : Nat → Prop) (u v w : Nat) (f z : Nat → Nat) (n t : Nat) :=
  walkSum (fun j => fee o u v w (f j + t) (z (j+1))) n

theorem zero (s : Only o p q u v w) (h : Loop o p q u v w N f z) (n : Nat) :
    cost o u v w f z n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := conserve s (h.late n)
    have b := splitRow s (h.late n)
    have d := h.color (n+1)
    rw [h.step] at d
    unfold cost at *
    rw [walkAdd,ih,Nat.add_zero,fee]
    have m := fun (r : Red o u w (f n+(v+w))) (k : Blue o u w (f n+(v+w))) => unique s r k
    unfold red blue occ bit at *
    grind (splits := 30) -ring only

theorem translate (s : Only o p q u v w) (h : Loop o p q u v w N f z)
    (n t : Nat) :
    cost o u v w f z n (t+u) - cost o u v w f z n t =
      occ o w (f 0 + t) - occ o w (f n + t) ∧
    cost o u v w f z n (t+(u+w)) - cost o u v w f z n t =
      red o u w (f n + t + (v+w)) - red o u w (f 0 + t + (v+w)) := by
  induction n with
  | zero => simp [cost,walkSum];exact ⟨rfl,rfl⟩
  | succ n ih =>
    have l : q≤f n+t := Nat.le_trans (h.late n) (by omega)
    unfold cost at *
    simp only [fee] at ih
    simp only [walkAdd,fee,← Nat.add_assoc (f n) t,h.step]
    by_cases k : z (n+1)=0
    · simp only [k,ite_true,show f n+(u+w)+t=f n+t+(u+w) by omega]
      have := deltaE s l
      omega
    simp only [k,ite_false,show f n+(v+w)+t=f n+t+(v+w) by omega]
    have := deltaF s l
    have a := conserve s (show q≤f n+t+(v+w) by omega)
    rw [show f n+t+(v+w)+(u+w)=f n+t+(u+w)+(v+w) by omega] at a
    omega
end Wedge.Strands
