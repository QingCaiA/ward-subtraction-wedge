import IntegerMean
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

/-- K counts the total number of turns around the d-circle. -/
def Turns (u v w d r t K : Nat) := t*(u+w)+r*(v+w)=d*K
def count (r t K : Nat) := Nat.gcd (Nat.gcd r t) K

theorem Census.turns (c : Census o p q u v w d r t) (s : Only o p q u v w) :
    ∃ K, Turns u v w d r t K := by
  obtain ⟨k,_,rfl,rfl,rfl⟩ := c
  have a := average s.stage s.tri.swap
  have b := average s.stage s.tri
  have d1 := average s.stage s.tri.rot.rot
  rw [(noMarks s.stage s.tri.rot.rot s.pu).mpr s.hit,Int.natCast_zero,Int.mul_zero,Int.add_zero] at d1
  have x := congrArg (fun n : Nat => (n:Int)) (Tiling.mass (o:=o) s.stage s.tri s.hit
    (by have := s.pu;omega))
  rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul,show (↑(2:Nat):Int)=2 from rfl] at x
  have x3 := congrArg (fun n : Int => (w:Int)*n) x
  let L := (w:Int)+I o (u+v) w q-I o (u+w) v q-I o (v+w) u q
  have eq : (M o p q (v+w) u:Int)*(u+w)+(M o p q (u+w) v:Int)*(v+w)=(p:Int)*L := by
    unfold L
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.mul_comm (↑p:Int) (↑w:Int),
      Int.mul_comm (↑(M o p q (v+w) u):Int),Int.mul_comm (↑(M o p q (u+w) v):Int),
      Int.mul_left_comm (↑w:Int) 2] at *
    omega
  have div : p ∣ M o p q (v+w) u*(u+w)+M o p q (u+w) v*(v+w) := by
    apply Int.ofNat_dvd.mp
    refine ⟨L,?_⟩
    simp only [Int.natCast_add,Int.natCast_mul]
    exact eq
  obtain ⟨K,h⟩ := div
  exact ⟨K,by unfold Turns;rw [Nat.mul_assoc,Nat.mul_assoc k _ (v+w),← Nat.left_distrib,
    h,Nat.mul_assoc]⟩

theorem splitCount (e : Turns u v w d r t K) (hp : 0<r) :
    ∃ R T L, let C := count r t K;
              0<C ∧ r=C*R ∧ t=C*T ∧ K=C*L ∧ Turns u v w d R T L ∧ count R T L=1 := by
  let C := count r t K
  have cp : 0<C := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hp)
  obtain ⟨R,x⟩ := show C ∣ r from Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  obtain ⟨T,y⟩ := show C ∣ t from Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨L,z⟩ := show C ∣ K from Nat.gcd_dvd_right _ _
  refine ⟨R,T,L,cp,x,y,z,?_,?_⟩
  · unfold Turns at *
    rw [x,y,z,Nat.mul_assoc,Nat.mul_assoc C R,← Nat.left_distrib,Nat.mul_left_comm d] at e
    exact Nat.eq_of_mul_eq_mul_left cp e
  apply Nat.eq_of_mul_eq_mul_left cp
  unfold count
  rw [Nat.mul_one,← Nat.gcd_mul_left,← Nat.gcd_mul_left,← x,← y,← z]
  rfl

theorem ratioProd (e : Turns u v w d r t K) (pos : 0<d)
    (eq : l*r=(r+t)*h) (x : d ∣ span (u+w) (v+w) l h) :
    (r+t) ∣ l*K := by
  obtain ⟨g,y⟩ := x
  refine ⟨g,?_⟩
  have et : l*t=(r+t)*(l-h) := by
    rw [Nat.mul_sub,Nat.mul_comm _ l,Nat.left_distrib,eq,Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left pos
  unfold Turns at e
  rw [Nat.mul_left_comm d l,← e,Nat.left_distrib] 
  rw [← Nat.mul_assoc,← Nat.mul_assoc l r,eq,et,Nat.mul_assoc,Nat.mul_assoc (r+t) h,
    ← Nat.left_distrib,Nat.add_comm ((l-h)*_),← span,y,Nat.mul_left_comm]

theorem primitiveLower (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (a : Trail o q u v w f) (b : Loop o p q u v w N f z)
    (e : Turns u v w d r t K) (i l : Nat) (eq : f (i+l)%d=f i%d) :
    r+t ∣ l*count r t K := by
  obtain ⟨h1,h2⟩ := returnMean s c a b eq
  have h3 := ratioProd e (c.pos s).2.2 h1 h2
  have h4 : r+t ∣ l*r := ⟨_,h1⟩
  have h5 : r+t ∣ l*t := by
    have := Nat.dvd_sub (Nat.dvd_mul_left (r+t) l) h4
    rwa [Nat.left_distrib,Nat.add_sub_cancel_left] at this
  unfold count
  rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_gcd h4 h5) h3

/-- The same least return time for the phase of every dot. -/
theorem clock (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (a : Trail o q u v w f) (b : Loop o p q u v w N f z)
    (e : Turns u v w d r t K) (x : r=h*i) (y : t=h*j) (_z1 : K=h*k)
    (e1 : Turns u v w d i j k) (ck : h=count r t K) :
    (∀ m, f (m+(i+j))%d=f m%d) ∧ Period z 0 (i+j) ∧ total z 0 (i+j)=i ∧
    ∀ m l, f (m+l)%d=f m%d → i+j ∣ l := by
  have m1 : (i+j)*r=(r+t)*i := by
    rw [x,y,← Nat.left_distrib,Nat.mul_left_comm,Nat.mul_assoc]
  have cl : d ∣ span (u+w) (v+w) (i+j) i := by
    unfold span
    rw [Nat.add_sub_cancel_left,Nat.add_comm]
    exact ⟨_,e1⟩
  obtain ⟨g,b1,y1⟩ := integerReturn s c a b m1 cl
  refine ⟨g,b1,y1,?_⟩
  intro m l hit
  have dh := primitiveLower s c a b e _ _ hit
  have hp : 0<h := by
    have := (c.pos s).1
    by_cases k : h=0
    · rw [k,Nat.zero_mul] at x;omega
    omega
  rw [← ck,x,y,← Nat.left_distrib,Nat.mul_comm l] at dh
  exact (Nat.mul_dvd_mul_iff_left hp).mp dh
end Wedge.Circuit
