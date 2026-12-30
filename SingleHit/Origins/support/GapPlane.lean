import AllBranches
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

set_option maxHeartbeats 1000000

/-- The two integer equations for a near return of displacement -2. -/
theorem plane {k W R T L S : Int}
    (hs : S=(3*k+4)*W-12)
    (bal : W*T=((k+1)*W-2)*R-S*L) :
    let B := T-(k+1)*R+(3*k+4)*L
    W*B=12*L-2*R ∧ S*B=(6*k+4)*R-12*T := by
  intro B
  have d : W*B=12*L-2*R := by unfold B;grind
  refine ⟨d,?_⟩
  rw [hs,Int.sub_mul,Int.mul_assoc,d]
  unfold B
  grind

theorem direction {k W R T L S : Int}
    (hk : 2≤k) (hw : 8≤W) (ew : W%2=0)
    (hs : S=(3*k+4)*W-12) (hp : 0<S)
    (pr : 0<R) (pt : 0<T) (r0 : R≤W+3)
    (re : R%2=0) (te : T%2=0) (le : L%2=0)
    (bal : W*T=((k+1)*W-2)*R-S*L) :
    k*R<2*T ∧ (k+1)*R≠T := by
  let B := T-(k+1)*R+(3*k+4)*L
  have ev : B%2=0 := by
    have x : ((k+1)*R)%2=0 := by rw [Int.mul_emod,re];simp
    have y : ((3*k+4)*L)%2=0 := by rw [Int.mul_emod,le];simp
    unfold B;omega
  obtain ⟨y,z⟩ := plane hs bal
  change W*B=_ at y
  change S*B=_ at z
  have up : B≤0 := by
    apply Int.le_of_not_gt
    intro pos
    have hi := Int.mul_le_mul_of_nonneg_left r0 (show 0≤6*k+4 by omega)
    have mid := Int.mul_le_mul_of_nonneg_left (show 3≤W by omega) (show 0≤k by omega)
    have u1 : (6*k+4)*(W+3)<4*S := by grind
    have x : B<4 := by
      apply Int.lt_of_mul_lt_mul_left _ (by omega : 0≤S)
      rw [z,Int.mul_comm S 4];omega
    have s : B=2 := by omega
    rw [s,Int.mul_comm W 2] at y
    rw [s,Int.mul_comm S 2] at z
    have rr : R≤W := by omega
    have := Int.mul_le_mul_of_nonneg_left rr (show 0≤6*k+4 by omega)
    have g : (6*k+4)*W=2*S-4*W+24 := by grind
    omega
  have lr : (k+1)*R≠T := by
    intro e
    have eq : S*L= -2*R := by grind
    have ll := Int.mul_le_mul_of_nonneg_left hw (show 0≤k by omega)
    have h0 : 2*R<S := by grind
    by_cases a : 0≤L
    · have := Int.mul_nonneg (show 0≤S by omega) a;omega
    have := Int.mul_le_mul_of_nonneg_left (show L≤ -1 by omega) (show 0≤S by omega)
    rw [Int.mul_neg,Int.mul_one] at this
    omega
  have b := Int.mul_le_mul_of_nonneg_left up (show 0≤S by omega)
  rw [Int.mul_zero,z] at b
  have lin : (6*k+4)*R=6*(k*R)+4*R := by grind
  exact ⟨by omega,lr⟩

theorem nearTwo {x y : Nat} (dp : 0<d) (q : d ∣ x+2) (b : Margin d y x) : y≤2 := by
  have a := Nat.mod_lt x dp
  have k := Nat.dvd_sub q (Nat.dvd_mul_left d (x/d))
  have : x+2-x/d*d=x%d+2 := by have := Nat.div_add_mod' x d;omega
  rw [this] at k
  have := Nat.le_of_dvd (show 0<x%d+2 by omega) k
  unfold Margin at b
  omega

theorem shortWindow {W : Nat} (dp : 0<d) (jp : 1<j)
    (pr : 0<r) (even : 2 ∣ count r t K)
    (a1 : a=(k+1)*W-5) (size : 5≤(k+1)*W)
    (b1 : b=2*a+3) (c1 : c=b+W) (eq : a+c=j*d)
    (lt : k*(j*r)<2*(j*t)) (ne : (k+1)*(j*r)≠j*t)
    (win : ∀ i h, (r+t)*h<i*r → i*r<(r+t)*(h+1) →
      Margin d (count r t K*j) (span (a+b) (c+b) i h) ∧
      Margin d (count r t K*j) (span (a+b) (c+b) i (h+1))) : False := by
  have g : k*r<2*t := by
    rw [Nat.mul_left_comm k j,Nat.mul_left_comm 2 j] at lt
    exact Nat.lt_of_mul_lt_mul_left lt
  have y : (k+1)*r≠t := by intro e;apply ne;rw [Nat.mul_left_comm _ j,e]
  let i := k+2
  have m : i*r=k*r+2*r := by unfold i;grind
  rw [Nat.succ_mul] at y
  have mb : Margin d (count r t K*j) (span (a+b) (c+b) i 1) := by
    by_cases l : i*r<r+t
    · exact (win i 0 (by omega) (by omega)).2
    exact (win i 1 (by omega) (by omega)).1
  have dv : d ∣ span (a+b) (c+b) i 1 + 2 := by
    refine ⟨i*j,?_⟩
    unfold span
    rw [Nat.one_mul,show i-1=k+1 by unfold i;omega,Nat.mul_comm d,Nat.mul_assoc,← eq]
    have x : (k+1)*W=a+5 := by omega
    unfold i
    grind
  have bc := nearTwo dp dv mb
  have pos : 0<count r t K := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ pr)
  have := Nat.mul_le_mul_right j (Nat.le_of_dvd pos even)
  omega
end Wedge.Circuit
