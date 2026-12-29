import OddMoves
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

open Stretch
theorem familiesBound (P : Param) (s : Only P.play.O p q u v w)
    (mid : (u=P.b ∧ v=P.a ∧ w=P.c) ∨ (u=P.b ∧ v=P.c ∧ w=P.a))
    (x : Family P.play.O u v w q P.base h f) : h≤P.gateSize := by
  classical
  have sel (i : Nat) (l : i<h) :
      ∃ j, j<P.gateSize ∧ Route P.play.O u v w (P.launch+j) (f i) := by
    have y := (x.1 i l).2.2.1
    rcases mid with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact P.gateOrigin _ (x.1 i l).1 y
    obtain ⟨j,k,g⟩ := P.gateOrigin _ (x.1 i l).1 (linkSwap.mp y)
    exact ⟨j,k,g.swap⟩
  let g (i : Nat) := if l : i<h then Classical.choose (sel i l) else 0
  have ok (i : Nat) (l : i<h) :
      g i<P.gateSize ∧ Route P.play.O u v w (P.launch+g i) (f i) := by
    unfold g
    rw [dite_eq_left l];exact Classical.choose_spec (sel i l)
  apply cap h _ g (fun i l => (ok i l).1)
  intro i j li lj eq
  have r := (ok i li).2
  rw [eq] at r
  exact x.2 _ _ li lj (sameTip s.tri.law s.per (x.1 _ li).2 (x.1 _ lj).2 r (ok j lj).2)

def Ordered (a b c u v w : Nat) :=
  (u=a ∧ v=b ∧ w=c) ∨ (u=a ∧ v=c ∧ w=b) ∨ (u=b ∧ v=c ∧ w=a)

theorem budget (P : Param) (s : Only P.play.O p q u v w)
    (ord : Ordered P.a P.b P.c u v w)
    (ex : Exact P.a P.b P.c p q Q) (ne : p≠u+v)
    (x : Family P.play.O u v w q P.base h f) (y : Family P.play.O v u w q P.base h z) :
    2*h≤Half.allowance P.a P.b P.c (u+v) := by
  have := P.geometry
  have hw : P.c-P.b=P.W := by omega
  have nr : narrowRoom P.a P.b P.c=P.gateSize := by
    unfold narrowRoom room
    dsimp only
    rw [P.input.2.2,hw,show P.b-2*P.a=P.x by omega,P.gates.2]
  unfold Half.allowance
  rcases ord with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [ite_eq_right (by omega : P.a+P.b≠P.a+P.c),nr]
    exact Nat.mul_le_mul_left _ (familiesBound P s.swap (.inl ⟨rfl,rfl,rfl⟩) y)
  · rw [ite_eq_left rfl]
    have a := P.twoFamilies ex ne s.per x y
    unfold Half.supply
    dsimp only
    rw [P.input.2.2,hw,show P.b-2*P.a=P.x by omega]
    exact a
  rw [ite_eq_right (by omega : P.b+P.c≠P.a+P.c),nr]
  exact Nat.mul_le_mul_left _ (familiesBound P s (.inr ⟨rfl,rfl,rfl⟩) x)

def Test (a b c u v w d j n : Nat) :=
  ∃ r t K : Nat, 0<r ∧ 0<t ∧ Turns u v w d r t K ∧ (∃ Z1, 2*Z1+r+t=d) ∧
    (j*r+w)%2=(u+K)%2 ∧
    (J (loss a b c) u v w n+(j:Int)*r≤u ∧ J (loss a b c) v u w n+(j:Int)*t≤v ∧
      J (loss a b c) w u v n+K≤w) ∧
    2*(count r t K*j)≤Half.allowance a b c (u+v) ∧
    (AllOdd u v w → 2 ∣ r ∧ 2 ∣ t ∧ 2 ∣ K ∧ 2 ∣ count r t K) ∧
    ∀ i h, (r+t)*h<i*r → i*r<(r+t)*(h+1) →
      Margin d (count r t K*j) (span (u+w) (v+w) i h) ∧
      Margin d (count r t K*j) (span (u+w) (v+w) i (h+1))

theorem forced (h : region a b c) (ex : Exact a b c p q Q)
    (ord : Ordered a b c u v w) (hit : p ∣ u+v) (x : ¬p ∣ u+w) (y : ¬p ∣ v+w)
    (eq : u+v=j*d) (dv : p ∣ d) (jp : 1<j) (n : Nat) : Test a b c u v w d j n := by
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
  have l := upper a1 c1 e eq n
  rw [o] at l
  refine ⟨r,t,K,r1,t1,e,(balance a1 c1 e eq).2.2.2,parity a1 c1 e eq,l,b1,twoCycles a1 c1 e eq,?_⟩
  intro i x lo hi
  have u1 := margins st c1 e eq lo hi
  have sz : count r t K*j≤P.play.a := by
    change count r t K*j≤P.a
    rw [z.1]
    unfold Half.allowance Half.supply narrowRoom room at b1
    dsimp only at b1
    have := Nat.mod_lt (b-a) (by omega : 0<c-b)
    clear lo hi l
    split at b1 <;> omega
  dsimp only at u1
  exact (show min (encode a b c h).play.a (count r t K*j)=count r t K*j from Nat.min_eq_right sz) ▸ u1

end Wedge.Circuit
