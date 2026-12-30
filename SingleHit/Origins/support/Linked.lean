import Inclination
import WalkTest

namespace Wedge.Strands
open Single Walk Ledger Tiling PrefixCost Road Stretch
variable {o : Nat → Prop} {p q u v w d n j k a b c Q : Nat}

def Joint (o : Nat → Prop) (u v w d L n : Nat) :=
  let s := I o (u+v) w n
  let e := I o (u+w) v n
  let f := I o (v+w) u n
  ∃ (z r t : Nat) (X Y W : Int),
    0<r ∧ 0<t ∧ 2*z+r+t=d ∧
    (d:Int)*X=((u:Int)+v)*z ∧
    (d:Int)*Y+(v:Int)*r=((u:Int)+w)*z ∧
    (d:Int)*W+(u:Int)*t=((v:Int)+w)*z ∧
    s+e-f≤X+Y-W ∧ s+f-e≤X+W-Y ∧ e+f-s≤Y+W-X ∧
    ∀ i h, i≤r+t → (r+t)*h<i*r → i*r<(r+t)*(h+1) →
      Margin d L (span (u+w) (v+w) i h) ∧ Margin d L (span (u+w) (v+w) i (h+1))

theorem transfer {N R m z i t : Nat} (pn : 0<N) (_pk : 0<k)
    (e : N*R=z*m) (h : (k*m)*t < i*(k*R)) : N*t<i*z := by
  rw [Nat.mul_assoc, Nat.mul_left_comm i k] at h
  have b := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left h) pn
  rw [← Nat.mul_assoc,Nat.mul_comm N m,Nat.mul_assoc,Nat.mul_left_comm N i,
    e,Nat.mul_comm z m,Nat.mul_left_comm i m] at b
  exact Nat.lt_of_mul_lt_mul_left b

theorem converse {N R m z i t : Nat} (pn : 0<N)
    (e : N*R=z*m) (h : i*(k*R)<(k*m)*t) : i*z<N*t := by
  rw [Nat.mul_assoc, Nat.mul_left_comm i k] at h
  have b := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left h) pn
  rw [← Nat.mul_assoc N m,Nat.mul_comm N m,Nat.mul_assoc m N,
    Nat.mul_left_comm N i,e,Nat.mul_comm z m,Nat.mul_left_comm i m] at b
  exact Nat.lt_of_mul_lt_mul_left b

theorem combined {g : Play} {m : Nat} (sc : SoloCase g p q u v w m)
    (pos : 0<d) (dv : p ∣ d) (leq : j≤m) (n : Nat) :
    Joint g.O u v w d (j*scale g.a g.b g.c) n := by
  have s := sc.only.stage
  have a := sc.only.tri
  have pu := sc.only.pu
  have pv := sc.only.pv
  have hit := sc.only.hit
  have le := sc.only.miss1
  have ri := sc.only.miss2
  have b := PrefixCost.bound s a n
  have c := PrefixCost.bound s a.swap n
  have h := PrefixCost.bound s a.rot.rot n
  unfold J at b c h
  rw [Nat.add_comm v u] at c
  rw [Nat.add_comm w u,Nat.add_comm w v] at h
  have e1 := average s a.rot.rot
  have e2 := average s a.swap
  have e3 := average s a
  have y := (noMarks s a.rot.rot pu).mpr hit
  rw [y,Int.natCast_zero,Int.mul_zero,Int.add_zero] at e1
  have r : 0<M g.O p q (u+w) v := Nat.pos_of_ne_zero (mt (noMarks s a.swap pu).mp le)
  have t : 0<M g.O p q (v+w) u := Nat.pos_of_ne_zero (mt (noMarks s a pv).mp ri)
  obtain ⟨k,eq⟩ := dv
  have kp : 0<k := by
    by_cases m : k=0
    · rw [m,Nat.mul_zero] at eq;omega
    omega
  rw [Nat.mul_comm] at eq
  refine ⟨k*Z g.O p q,k*M g.O p q (u+w) v,k*M g.O p q (v+w) u,
    I g.O (u+v) w q,I g.O (u+w) v q,I g.O (v+w) u q,Nat.mul_pos kp r,Nat.mul_pos kp t,
    ?_,?_,?_,?_,b,c,h,?_⟩
  · rw [eq, Nat.mul_left_comm 2,← Nat.left_distrib,← Nat.left_distrib,Tiling.mass s a hit (by omega)]
  · rw [eq,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,e1,Int.mul_left_comm (↑k:Int)]
  · rw [eq,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm (↑v:Int),
      ← Int.mul_add,e2,Int.mul_left_comm (↑k:Int)]
  rw [eq,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm (↑u:Int),
    ← Int.mul_add,e3,Int.mul_left_comm (↑k:Int)]

  intro i h _ lo hi
  obtain ⟨N,f,z,loop⟩ := loopExists sc.only
  have ratio := commonSlope sc.only loop
  rw [← Nat.left_distrib] at lo hi
  obtain ⟨x,y⟩ := window sc loop (transfer loop.pos kp ratio lo) (converse loop.pos ratio hi)
  have dl : p ∣ d := by rw [eq]; exact Nat.dvd_mul_left p k
  exact ⟨marginUp x (Nat.mul_le_mul_right _ leq) dl pos,
    marginUp y (Nat.mul_le_mul_right _ leq) dl pos⟩

theorem forced (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w)
    (eq : u+v=j*d) (dv : p ∣ d) (n : Nat) :
    Joint (loss a b c) u v w d (j*scale a b c) n := by
  have pu : 0<u+v := by
    obtain ⟨_,_,ha,hb,hc,_⟩ := Ledger.setup h e
    unfold Arrangement at arr
    omega
  obtain ⟨k,hk⟩ := dv
  have kp : 0<k := by
    by_cases l : k=0
    · rw [hk,l,Nat.mul_zero,Nat.mul_zero] at eq;omega
    omega
  have r : u+v=j*k*p := by rw [eq,hk,Nat.mul_comm p,Nat.mul_assoc]
  obtain ⟨g,rfl,rfl,rfl,sc⟩ := toSolo h e arr hit x y r
  exact combined sc (by rw [hk];exact Nat.mul_pos e.1 kp) ⟨_,hk⟩ (Nat.le_mul_of_pos_right _ kp) n

theorem ordinary (h : region a b c) (e : Exact a b c p q Q)
    (dv : p ∣ d) (n : Nat) :
    let o := loss a b c
    let l := j*scale a b c
    (a+b=j*d → p ∣ a+b → ¬p ∣ a+c → ¬p ∣ b+c → Joint o a b c d l n) ∧
    (a+c=j*d → p ∣ a+c → ¬p ∣ a+b → ¬p ∣ b+c → Joint o a c b d l n) ∧
    (b+c=j*d → p ∣ b+c → ¬p ∣ a+b → ¬p ∣ a+c → Joint o b c a d l n) := by
  exact ⟨fun k x y z => forced h e (.inl ⟨rfl,rfl,rfl⟩) x y z k dv n,
    fun k x y z => forced h e (.inr (.inl ⟨rfl,rfl,rfl⟩)) x y (by rwa [Nat.add_comm]) k dv n,
    fun k x y z => forced h e (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))) x
      (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) k dv n⟩

theorem excludeHalf (h : region a b c) (e : Exact a b c p q Q)
    (u1 : p ∣ a+c) (u2 : ¬p ∣ a+b) (u3 : ¬p ∣ b+c) (eq : a+c=2*d)
    (no : ¬Joint (loss a b c) a c b d (2*scale a b c) n) (t : Nat) :
    ¬Period (loss a b c) t d ∧ ¬Period (nim a b c) t d := by
  have l : 0<d := by have := h.1;have := h.2.1;omega
  have bad : ¬p ∣ d := fun i => no ((ordinary (j:=2) h e i n).2.1 eq u1 u2 u3)
  exact ⟨fun y => bad (((e.2 t d l).1.mp y).1),fun y => bad (((e.2 t d l).2.mp y).1)⟩

end Wedge.Strands
