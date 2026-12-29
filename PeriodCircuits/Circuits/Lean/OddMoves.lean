import Tally
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

open Lift
def AllOdd (u v w : Nat) := u%2=1 ∧ v%2=1 ∧ w%2=1

theorem allEven (s : Only o p q u v w) (odd : AllOdd u v w) : 2 ∣ p := by
  let g := scale u v w
  have u0 : g ∣ u := Nat.gcd_dvd_left _ _
  have ng : ¬2 ∣ g := fun d => by have := Nat.dvd_trans d u0;have := odd.1;omega
  have e : 2 ∣ Necklace.D u v w := Nat.dvd_gcd (by unfold AllOdd at odd;omega)
    (by unfold AllOdd at odd;omega)
  have gd : g ∣ Necklace.D u v w := by
    unfold g
    rw [← Necklace.common]
    exact Nat.gcd_dvd_left _ _
  have n2 : (Necklace.D u v w/g)%2=0 := by
    have m := Nat.div_mul_cancel gd
    have z := Nat.mul_mod (Necklace.D u v w/g) g 2
    rw [m,show g%2=1 by omega,Nat.mul_one,Nat.mod_mod] at z
    omega
  have a : 2 ∣ p/g := Nat.dvd_of_mod_eq_zero (parityTest s.stage s.tri s.pu s.pv s.pw _ rfl n2)
  have h : g ∣ p := Necklace.blockPeriod s.stage s.tri s.pu s.pv s.pw
  exact Nat.dvd_trans a ⟨g,(Nat.div_mul_cancel h).symm⟩

theorem evenMarks (s : Only o p q u v w) (odd : AllOdd u v w) :
    2 ∣ M o p q (u+w) v := by
  have t := average s.stage s.tri.swap
  have e : (2:Int) ∣ (p:Int) := Int.ofNat_dvd.mpr (allEven s odd)
  have d : (2:Int) ∣ (↑u:Int)+↑w := by unfold AllOdd at odd;omega
  have a : (2:Int) ∣ ((u:Int)+w)*Z o p q - (p:Int)*I o (u+w) v q :=
    Int.dvd_sub (Int.dvd_mul_of_dvd_left d) (Int.dvd_mul_of_dvd_left e)
  rw [← t,Int.add_comm,Int.add_sub_cancel] at a
  have y : 2 ∣ v*M o p q (u+w) v := Int.ofNat_dvd.mp (by rw [Int.natCast_mul];exact a)
  have z := Nat.mul_mod v (M o p q (u+w) v) 2
  rw [odd.2.1,Nat.one_mul,Nat.mod_mod] at z
  omega

theorem twoCycles (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (e : Turns u v w d r t K) (eq : u+v=j*d) (odd : AllOdd u v w) :
    2 ∣ r ∧ 2 ∣ t ∧ 2 ∣ K ∧ 2 ∣ count r t K := by
  have h := parity s c e eq
  obtain ⟨k,_,_,y,z⟩ := c
  have a : 2 ∣ r := by rw [y];exact Nat.dvd_mul_left_of_dvd (evenMarks s odd) _
  have b : 2 ∣ t := by rw [z];exact Nat.dvd_mul_left_of_dvd (evenMarks s.swap ⟨odd.2.1,odd.1,odd.2.2⟩) _
  have f := Nat.dvd_mul_left_of_dvd a j
  have g : 2 ∣ K := by unfold AllOdd at odd;omega
  exact ⟨a,b,g,Nat.dvd_gcd (Nat.dvd_gcd a b) g⟩
end Wedge.Circuit
