import WalkCycle
namespace Wedge.Walk
open Single Ledger
variable {o : Nat → Prop} {p q u v w N i l k : Nat} {f z : Nat → Nat}

theorem Loop.bit (h : Loop o p q u v w N f z) (i : Nat) : z i≤1 := by
  rcases h.color i with y|y <;> omega

theorem Loop.distance (h : Loop o p q u v w N f z) (i l : Nat) :
    f (i+l)=f i+span (u+w) (v+w) l (total z (i+1) l) := by
  induction l with
  | zero => simp only [Nat.add_zero,span];change _=f i+(0*_+(0-0)*_);simp
  | succ l ih =>
    have y := totalBound h.bit (i+1) l
    rw [← Nat.add_assoc i l 1,h.step,ih,add,Nat.add_right_comm i 1 l]
    unfold span
    rcases h.color (i+l+1) with a|a
    · rw [a.1,ite_eq_left rfl,Nat.add_zero (total z (i+1) l),show l+1-total z (i+1) l=l-total z (i+1) l+1 by omega,Nat.succ_mul]
      omega
    rw [a.1,ite_eq_right (by decide : (1:Nat)≠0),Nat.add_sub_add_right,Nat.succ_mul]
    omega

theorem Loop.sum (h : Loop o p q u v w N f z) :
    p ∣ span (u+w) (v+w) N (total z 0 N) := by
  have r := h.phase 0
  have y := rotate h.per 1
  rw [Nat.zero_add] at y
  rw [h.distance,Nat.zero_add,y] at r
  have b := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq r)
  rwa [Nat.add_sub_cancel_left] at b

theorem Loop.nonconstant (h : Loop o p q u v w N f z) (s : Only o p q u v w) :
    0<total z 0 N ∧ total z 0 N<N := by
  have e := h.pos
  have a := totalBound h.bit 0 N
  constructor
  · by_cases b : total z 0 N=0
    · have y (j : Nat) : z j=0 := zeroAfter h.per e b _ (by omega)
      exfalso
      apply s.swap.noColumn (show q≤f 0+u by have := h.late 0;omega)
      intro i
      have k : f i=f 0+i*(u+w) := by
        induction i with
        | zero => simp
        | succ i ih => rw [h.step,y,ite_eq_left rfl,ih,Nat.succ_mul,Nat.add_assoc]
      have q1 := ((h.color i).resolve_right (by rw [y];omega)).2.1
      rwa [Nat.add_right_comm,← k]
    omega
  by_cases d : total z 0 N=N
  · have y (j : Nat) : z j=1 := by
      have v := rotate h.per j
      rw [Nat.zero_add,d] at v
      have r := slide z j (N-1)
      have t := totalBound h.bit j (N-1)
      have a1 := totalBound h.bit (j+1) (N-1)
      have d1 : total z j (N-1)+z (j+(N-1))=N := by rw [← add,Nat.sub_add_cancel e,v]
      have b1 := h.bit j
      omega
    exfalso
    apply s.noColumn (h.late 0)
    intro i
    have k : f i=f 0+i*(v+w) := by
      induction i with
      | zero => simp
      | succ i ih => rw [h.step,y,ite_eq_right (by decide : (1:Nat)≠0),ih,Nat.succ_mul,Nat.add_assoc]
    rw [← k]
    exact ((h.color i).resolve_left (by rw [y];omega)).2.1
  omega

end Wedge.Walk
