import OriginsBound
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

theorem balance (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (e : Turns u v w d r t K) (fact : u+v=j*d) :
    J o u v w q+(j:Int)*r=u ∧ J o v u w q+(j:Int)*t=v ∧
    J o w u v q+K=w ∧ ∃ Z1, 2*Z1+r+t=d := by
  obtain ⟨k,kp,d1,r1,t1⟩ := c
  have pos : 0<(p:Int) := by have := s.stage.1;omega
  have mass := Tiling.mass s.stage s.tri s.hit (by have := s.pu;omega)
  have mint : (p:Int)=2*Z o p q+M o p q (u+w) v+M o p q (v+w) u := by omega
  have pp : (p:Int)*j*k=(u:Int)+v := by
    have f1 : p*j*k=u+v := by rw [fact,d1,Nat.mul_comm p j,Nat.mul_assoc,Nat.mul_comm p]
    rw [← Int.natCast_mul,← Int.natCast_mul,← Int.natCast_add,f1]
  have a := average s.stage s.tri.swap
  have b := average s.stage s.tri
  have h := average s.stage s.tri.rot.rot
  rw [(noMarks s.stage s.tri.rot.rot s.pu).mpr s.hit,Int.natCast_zero,Int.mul_zero,Int.add_zero] at h
  have E : (M o p q (v+w) u:Int)*(u+w)+(M o p q (u+w) v:Int)*(v+w)=(p:Int)*K := by
    have g : M o p q (v+w) u*(u+w)+M o p q (u+w) v*(v+w)=p*K := by
      unfold Turns at e
      rw [t1,r1,d1,Nat.mul_assoc,Nat.mul_assoc k (M _ _ _ _ _),← Nat.left_distrib,Nat.mul_assoc k p] at e
      exact Nat.eq_of_mul_eq_mul_left kp e
    rw [← Int.natCast_add,← Int.natCast_add,← Int.natCast_mul,← Int.natCast_mul,← Int.natCast_add,
      ← Int.natCast_mul,g]
  unfold J
  rw [Nat.add_comm v u,Nat.add_comm w u,Nat.add_comm w v]
  have pu := congrArg (fun n : Int => (u:Int)*n) mint
  have pv := congrArg (fun n : Int => (v:Int)*n) mint
  have pw := congrArg (fun n : Int => (w:Int)*n) mint
  have pr := congrArg (fun n : Int => n*(M o p q (u+w) v:Int)) pp
  have pt := congrArg (fun n : Int => n*(M o p q (v+w) u:Int)) pp
  simp only [Int.mul_add,Int.add_mul,Int.mul_left_comm (u:Int) 2,Int.mul_left_comm (v:Int) 2,
    Int.mul_left_comm (w:Int) 2,Int.mul_comm (M o p q (v+w) u:Int),
    Int.mul_comm (M o p q (u+w) v:Int)] at pu pv pw pr pt a b h E
  refine ⟨?_,?_,?_,k*Z o p q,?_⟩
  · apply Int.eq_of_mul_eq_mul_left (by omega : (p:Int)≠0)
    rw [r1,Int.natCast_mul,Int.mul_add,Int.mul_sub,Int.mul_add,← Int.mul_assoc _ (j:Int),
      ← Int.mul_assoc,Int.mul_comm (p:Int) (u:Int)]
    omega
  · apply Int.eq_of_mul_eq_mul_left (by omega : (p:Int)≠0)
    rw [t1,Int.natCast_mul,Int.mul_add,Int.mul_sub,Int.mul_add,← Int.mul_assoc _ (j:Int),
      ← Int.mul_assoc,Int.mul_comm (p:Int) (v:Int)]
    omega
  · apply Int.eq_of_mul_eq_mul_left (by omega : (p:Int)≠0)
    rw [Int.mul_add,Int.mul_sub,Int.mul_add,Int.mul_comm (p:Int) (w:Int)]
    omega
  rw [d1,r1,t1,Nat.mul_left_comm 2,← Nat.left_distrib,← Nat.left_distrib,mass]

theorem parity (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (e : Turns u v w d r t K) (fact : u+v=j*d) :
    (j*r+w)%2=(u+K)%2 := by
  obtain ⟨x,_,y,_⟩ := balance s c e fact
  unfold J at x y
  rw [Nat.add_comm w u,Nat.add_comm w v] at y
  rw [← Int.natCast_mul] at x
  omega

theorem upper (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (e : Turns u v w d r t K) (fact : u+v=j*d) (n : Nat) :
    J o u v w n+(j:Int)*r≤u ∧ J o v u w n+(j:Int)*t≤v ∧ J o w u v n+K≤w := by
  obtain ⟨x,y,z,_⟩ := balance s c e fact
  have := PrefixCost.bound s.stage s.tri n
  have := PrefixCost.bound s.stage s.tri.swap n
  have := PrefixCost.bound s.stage s.tri.rot.rot n
  omega

end Wedge.Circuit
