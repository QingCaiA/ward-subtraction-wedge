import FourTurns
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

open Lift Stretch
variable {S : Nat}

def Consistent (a b c u v w d j : Nat) (minimal : Prop := False) :=
  ∃ (r t K z : Nat) (X Y Z : Int),
    0<r ∧ 0<t ∧ Turns u v w d r t K ∧ 2*z+r+t=d ∧
    (d:Int)*X=((u:Int)+v)*z ∧
    (d:Int)*Y+(v:Int)*r=((u:Int)+w)*z ∧
    (d:Int)*Z+(u:Int)*t=((v:Int)+w)*z ∧
    (∀ n, let o := loss a b c
          J o u v w n≤X+Y-Z ∧ J o v u w n≤X+Z-Y ∧ J o w u v n≤Y+Z-X) ∧
    2*(count r t K*j)≤Half.allowance a b c (u+v) ∧
    (AllOdd u v w → 2 ∣ r ∧ 2 ∣ t ∧ 2 ∣ K ∧ 2 ∣ count r t K) ∧
    (∀ i h, i≤r+t → (r+t)*h<i*r → i*r<(r+t)*(h+1) →
      Margin d (count r t K*j) (span (u+w) (v+w) i h) ∧
      Margin d (count r t K*j) (span (u+w) (v+w) i (h+1))) ∧
    (minimal → ∀ i h, i≤r+t → 0<h → i*r=(r+t)*h → ¬d ∣ span (u+w) (v+w) i h →
      Margin d (min a (2*j)) (span (u+w) (v+w) i h) ∧
      Margin d (j*scale a b c) (span (u+w) (v+w) i (h-1)) ∧
      Margin d (j*scale a b c) (span (u+w) (v+w) i (h+1)))

theorem together {minimal : Prop} (h : region a b c) (ex : Exact a b c p q Q)
    (ord : Ordered a b c u v w) (hit : p ∣ u+v) (x : ¬p ∣ u+w) (y : ¬p ∣ v+w)
    (eq : u+v=j*d) (dv : p ∣ d) (jp : 1<j) (ge : minimal → d=p) :
    Consistent a b c u v w d j minimal := by
  let P := encode a b c h
  have z : P.a=a ∧ P.b=b ∧ P.c=c := recovered _ _ _ h
  have arr : Arrangement a b c u v w := by unfold Ordered at ord;unfold Arrangement;omega
  obtain ⟨_,_,ha,hb,hc,bd⟩ := Ledger.setup h ex
  have fact : 0<u+v := by unfold Ordered at ord;omega
  have dp : 0<d := by
    by_cases d0 : d=0
    · rw [d0,Nat.mul_zero] at eq;omega
    omega
  obtain ⟨k,e1⟩ := dv
  rw [Nat.mul_comm] at e1
  have kp : 0<k := by
    by_cases k0 : k=0
    · rw [k0,Nat.zero_mul] at e1;omega
    omega
  have st := asCase h ex arr hit x y (m:=j*k) (by rw [eq,e1,Nat.mul_assoc])
  have a1 := st.only
  let r := k*M P.play.O p q (u+w) v
  let t := k*M P.play.O p q (v+w) u
  have c1 : Census P.play.O p q u v w d r t := ⟨k,kp,e1,rfl,rfl⟩
  obtain ⟨K,e⟩ := c1.turns a1
  obtain ⟨r1,t1,_⟩ := c1.pos a1
  obtain ⟨⟨f,f1⟩,⟨g,g1⟩⟩ := tips a1 c1 e eq P.base
  have ne : p≠u+v := by
    have := Nat.le_of_dvd dp (show p ∣ d from ⟨_,by rwa [Nat.mul_comm]⟩)
    have := Nat.mul_lt_mul_of_pos_right jp dp
    omega
  have b1 := budget P a1 (by rwa [z.1,z.2.1,z.2.2]) (Q:=Q) (by rwa [z.1,z.2.1,z.2.2]) ne f1 g1
  rw [z.1,z.2.1,z.2.2] at b1
  have o : P.play.O=loss a b c := by change loss P.a P.b P.c=_;rw [z.1,z.2.1,z.2.2]
  have stg := a1.stage
  have tr := a1.tri
  have a2 := average stg tr.rot.rot
  rw [(noMarks stg tr.rot.rot a1.pu).mpr hit,Int.natCast_zero,Int.mul_zero,Int.add_zero] at a2
  have a3 := average stg tr.swap
  have a4 := average stg tr
  refine ⟨r,t,K,k*Z P.play.O p q,I P.play.O (u+v) w q,I P.play.O (u+w) v q,I P.play.O (v+w) u q,
    r1,t1,e,?_,?_,?_,?_,?_,b1,twoCycles a1 c1 e eq,?_,?_⟩
  · unfold r t
    rw [e1,Nat.mul_left_comm 2,← Nat.left_distrib,← Nat.left_distrib,Tiling.mass stg tr hit fact]
  · rw [e1,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,a2,Int.mul_left_comm (↑k:Int)]
  · unfold r
    rw [e1,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm (↑v:Int),
      ← Int.mul_add,a3,Int.mul_left_comm (↑k:Int)]
  · unfold t
    rw [e1,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm (↑u:Int),
      ← Int.mul_add,a4,Int.mul_left_comm (↑k:Int)]
  · intro n
    have u1 := PrefixCost.bound stg tr n
    have u2 := PrefixCost.bound stg tr.swap n
    have u3 := PrefixCost.bound stg tr.rot.rot n
    dsimp only
    rw [← o]
    unfold J at *
    rw [Nat.add_comm v u] at u2
    rw [Nat.add_comm w u,Nat.add_comm w v] at u3
    rw [Nat.add_comm v u,Nat.add_comm w u,Nat.add_comm w v]
    exact ⟨u1,u2,u3⟩
  case refine_7 =>
    intro f i h0 _ ph mean miss
    have dt := ge f
    have k1 : k=1 := Nat.eq_of_mul_eq_mul_right ex.1 (by rw [Nat.one_mul,← e1,dt])
    rw [dt] at miss ⊢
    have res := integerMargins st c1 ph mean miss
    change Margin p (min P.a (2*(j*k))) _ ∧ Margin p (j*k*scale P.a P.b P.c) _ ∧
      Margin p (j*k*scale P.a P.b P.c) _ at res
    rwa [show j*k=j by rw [k1,Nat.mul_one],z.1,z.2.1,z.2.2] at res
  intro i x _ lo hi
  have u1 := margins st c1 e eq lo hi
  have sz : count r t K*j≤P.play.a := by
    change count r t K*j≤P.a
    rw [z.1]
    unfold Half.allowance Half.supply narrowRoom room at b1
    dsimp only at b1
    have := Nat.mod_lt (b-a) (by omega : 0<c-b)
    clear lo hi
    split at b1 <;> omega
  dsimp only at u1
  exact (show min (encode a b c h).play.a (count r t K*j)=count r t K*j from Nat.min_eq_right sz) ▸ u1

theorem uniform (h : region a b c) (ex : Exact a b c p q Q)
    (ord : Ordered a b c u v w) (hit : p ∣ u+v) (x : ¬p ∣ u+w) (y : ¬p ∣ v+w)
    (eq : u+v=j*d) (dv : p ∣ d) (jp : 1<j) : Consistent a b c u v w d j :=
  together h ex ord hit x y eq dv jp False.elim

def Retain (a b c S j d : Nat) := Roll.Candidate a b c S d j ∧
    (S=a+b → Consistent a b c a b c d j) ∧
    (S=a+c → Consistent a b c a c b d j) ∧
    (S=b+c → Consistent a b c b c a d j)

def Done (a b c S : Nat) := ∀ j, ¬Retain a b c S j (S/j)

theorem restrict (h : region a b c) (ex : Exact a b c p q Q)
    (v : Once a b c p S) (eq : S=m*p) (part : j ∣ m) (atom : PrimeIndex j) :
    Retain a b c S j (S/j) := by
  obtain ⟨g,e1⟩ := part
  have u : S/j=g*p := by
    rw [eq,e1,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by have := atom.1;omega)]
  have e2 : S=j*(S/j) := by rw [u,eq,e1,Nat.mul_assoc]
  have dv : p ∣ S/j := by rw [u];exact Nat.dvd_mul_left _ _
  refine ⟨Roll.obstruction h ex v eq ⟨g,e1⟩ atom,?_⟩
  have := h.1
  have := h.2.1
  rcases v with ⟨rfl,x,y,z⟩|⟨rfl,x,y,z⟩|⟨rfl,x,y,z⟩
  · exact ⟨fun _ => uniform h ex (.inl ⟨rfl,rfl,rfl⟩) x y z e2 dv atom.1,by intro;omega,by intro;omega⟩
  · exact ⟨by intro;omega,fun _ => uniform h ex (.inr (.inl ⟨rfl,rfl,rfl⟩)) x y
      (by rwa [Nat.add_comm]) e2 dv atom.1,by intro;omega⟩
  exact ⟨by intro;omega,by intro;omega,fun _ => uniform h ex (.inr (.inr ⟨rfl,rfl,rfl⟩)) x
    (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) e2 dv atom.1⟩

theorem single (h : region a b c) (ex : Exact a b c p q Q)
    (v : Once a b c p S) (f : Done a b c S) : p=S := by
  obtain ⟨m,e⟩ := v.div
  rw [Nat.mul_comm] at e
  by_cases k : 1<m
  · obtain ⟨j,z,t⟩ := primePart k
    exact False.elim (f j (restrict h ex v e t z))
  have jp : 0<m := by
    by_cases y : m=0
    · rw [y,Nat.zero_mul] at e
      have := h.1;have := h.2.1;unfold Once at v;omega
    omega
  rw [show m=1 by omega,Nat.one_mul] at e
  exact e.symm

theorem noHalf (h : region a b c) (ex : Exact a b c p q Q)
    (v : Once a b c p S) (eq : S=2*d) (t : ¬Retain a b c S 2 d) :
    ∀ i, ¬Period (loss a b c) i d ∧ ¬Period (nim a b c) i d := by
  have dp : 0<d := by have := h.1;have := h.2.1;unfold Once at v;omega
  have no : ¬p ∣ d := by
    rintro ⟨k,rfl⟩
    have e1 : S=2*k*p := by rw [eq,Nat.mul_comm p,Nat.mul_assoc]
    have g := restrict h ex v e1 (Nat.dvd_mul_right 2 k)
      (show PrimeIndex 2 from ⟨by decide,fun i x l => by have := Nat.le_of_dvd (by decide : 0<2) l;omega⟩)
    rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<2)] at g
    exact t (eq.symm ▸ g)
  exact fun i => ⟨fun y => no (((ex.2 _ _ dp).1.mp y).1),fun y => no (((ex.2 _ _ dp).2.mp y).1)⟩

end Wedge.Circuit
