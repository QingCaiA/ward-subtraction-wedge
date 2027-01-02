import WardWheel
import PrefixCost
namespace Wedge.Joined
open Road Lift Stretch
set_option maxHeartbeats 2300000
variable {a b c p q Q k j d S : Nat}

def AllPrefixes (a b c S d : Nat) :=
  let o := loss a b c
  ∀ n, (S=a+b → PrefixCost.Test o a b c d n) ∧
       (S=a+c → PrefixCost.Test o a c b d n) ∧
       (S=b+c → PrefixCost.Test o b c a d n)

theorem combine (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) (dv : j∣S/p) (atom : PrimeIndex j) :
    Roll.Candidate a b c S (S/j) j ∧ AllPrefixes a b c S (S/j) := by
  have eq := (Nat.div_mul_cancel z.div).symm
  refine ⟨Roll.obstruction h e z eq dv atom,?_⟩
  obtain ⟨m,mul⟩ := dv
  have copy : S=j*(m*p) := by rw [eq,mul,Nat.mul_assoc]
  have pos := atom.1
  have large : 0<S := by have := h.1;have := h.2.1;unfold Once at z;omega
  have ok : 0<m*p := by
    by_cases no : m*p=0
    · rw [no,Nat.mul_zero] at copy;omega
    omega
  have shift : S/j=m*p := by rw [copy,Nat.mul_div_cancel_left _ (by omega)]
  intro n
  have tests := PrefixCost.ordinary h e (show 0<S/j by omega)
    (show p ∣ S/j by rw [shift];exact Nat.dvd_mul_left _ _) n
  have := h.1
  have := h.2.1
  rcases z with ⟨rfl,x,y,w⟩|⟨rfl,x,y,w⟩|⟨rfl,x,y,w⟩
  · exact ⟨fun _ => tests.1 x y w,fun _ => False.elim (by omega),fun _ => False.elim (by omega)⟩
  · exact ⟨fun _ => False.elim (by omega),fun _ => tests.2.1 x y w,fun _ => False.elim (by omega)⟩
  exact ⟨fun _ => False.elim (by omega),fun _ => False.elim (by omega),fun _ => tests.2.2 x y w⟩

theorem resolve (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S)
    (dead : ∀ j, ¬(Roll.Candidate a b c S (S/j) j ∧ AllPrefixes a b c S (S/j))) : p=S := by
  have eq := Nat.div_mul_cancel z.div
  have pos : 0<S := by have := h.1;have := h.2.1;unfold Once at z;omega
  by_cases big : 1<S/p
  · obtain ⟨j,atom,dv⟩ := primePart big
    exact False.elim (dead j (combine h e z dv atom))
  have m := Nat.div_pos (Nat.le_of_dvd pos z.div) e.1
  rwa [show S/p=1 by omega,Nat.one_mul] at eq

def A (k : Nat) := 9*k+1
def B (k : Nat) := 18*k+4
def C (k : Nat) := 18*k+13

theorem geometry (hk : 2≤k) :
    region (A k) (B k) (C k) ∧
    scale (A k) (B k) (C k)=1 ∧ Half.supply (A k) (B k) (C k)=6 ∧
    narrowRoom (A k) (B k) (C k)=1 ∧ ¬Half.Inside (A k) (B k) (C k) := by
  have w : C k-B k=9 := by unfold B C;omega
  have x : B k-2*A k=2 := by unfold A B;omega
  have r : (B k-A k)%9=3 := by unfold A B;omega
  have d : (B k-A k)/9=k := by unfold A B;omega
  have g : scale (A k) (B k) (C k)=1 := by
    let t := scale (A k) (B k) (C k)
    have da : t∣A k := Nat.gcd_dvd_left _ _
    have rem : t∣Nat.gcd (B k) (C k) := Nat.gcd_dvd_right _ _
    have db := Nat.dvd_trans rem (Nat.gcd_dvd_left _ _)
    have dc := Nat.dvd_trans rem (Nat.gcd_dvd_right _ _)
    have y := Nat.dvd_sub dc db
    have z := Nat.dvd_sub db (Nat.dvd_mul_left_of_dvd da 2)
    rw [w] at y
    rw [x] at z
    have h : t∣1 := Nat.dvd_gcd y z
    exact Nat.dvd_one.mp h
  refine ⟨?_,g,?_,?_,?_⟩
  · unfold region;rw [w,x,r,d];omega
  · simp only [Half.supply,w,x,r];decide
  · simp only [narrowRoom,room,w,x,r];decide
  · simp only [Half.Inside,w,x,r];decide

theorem outOfRing (k : Nat) : ¬Roll.InRing (A k) (B k) (C k) := by
  rintro ⟨h,D,guard⟩
  let f : Wheel := ⟨_,_,_,h⟩
  have w : f.W=9 := by unfold Wheel.W;dsimp only [f,B,C];omega
  have x : f.x=2 := by unfold Wheel.x;dsimp only [f,A,B];omega
  have r : f.r=3 := by unfold Wheel.r;rw [w];dsimp only [Wheel.P,f,A,B];omega
  have seed : ∀ i, i<f.r → f.r≤i+f.x → D i := guard.seed
  have step : ∀ i, f.x≤i → i+f.x<f.W → D i → D ((i+f.r)%f.W) := guard.step
  have apart : ∀ i, i<f.W → D i → ¬D ((i+f.x)%f.W) := guard.apart
  rw [x,r] at seed
  rw [w,x,r] at step
  rw [w,x] at apart
  have a : D 2 := seed _ (by decide) (by decide)
  have b : D 5 := step 2 (by decide) (by decide) a
  have c : D 8 := step 5 (by decide) (by decide) b
  exact apart 8 (by decide) c (seed 1 (by decide) (by decide))

theorem inBranch (hk : 2≤k) (e : Exact (A k) (B k) (C k) p q Q)
    (z : Once (A k) (B k) (C k) p S) : p=S := by
  obtain ⟨h,g,s,r,_⟩ := geometry hk
  have eq := (Nat.div_mul_cancel z.div).symm
  by_cases y : S=A k+C k
  · rw [y] at z eq ⊢
    by_cases done : p=A k+C k
    · exact done
    have bd := Half.joint h e z eq done
    rw [s,g,Nat.mul_one] at bd
    have := h.1; have := h.2.1
    have hit : p∣A k+C k ∧ ¬p∣A k+B k ∧ ¬p∣B k+C k := by
      rcases z with ⟨a,_⟩|⟨_,a⟩|⟨a,_⟩ <;> first | exact a | omega
    exact PrefixCost.nineSize hk rfl rfl rfl h e hit.1 hit.2.1 hit.2.2 (by omega)
  have ab : S=A k+B k ∨ S=B k+C k := by unfold Once at z;omega
  have bd := (branchBounds h e z eq).2.1 ab
  rw [g,r,Nat.mul_one] at bd
  exact unitRatio h e z (by rw [g,Nat.mul_one];omega) eq

theorem family (k : Nat) (hk : 2≤k) :
    let a := 9*k+1
    let b := 18*k+4
    let c := 18*k+13
    region a b c ∧ ¬Roll.InRing a b c ∧ ¬Half.Inside a b c ∧
    ∃ p q Q, Exact a b c p q Q ∧ p=hitGcd a b c p ∧
      (∀ S, Once a b c p S → p=S) ∧
      ∀ s d, 0<d →
        (Period (loss a b c) s d ↔ hitGcd a b c p ∣ d ∧ q≤s) ∧
        (Period (nim a b c) s d ↔ hitGcd a b c p ∣ d ∧ Q≤s) := by
  obtain ⟨h,_,_,_,out⟩ := geometry hk
  have e := (finiteClassification _ _ _ h).1
  let p := (encode _ _ _ h).play.scanP
  have every := fun S => inBranch (S:=S) hk e
  have gcd : p=hitGcd (A k) (B k) (C k) p := by
    by_cases m : Multiple (A k) (B k) (C k) p
    · exact multipleGcd h e m
    obtain ⟨S,z⟩ := onceOf h e m
    have eq := every S z
    exact (named h e (by unfold Once at z;omega)).2.2.2.1
  refine ⟨h,outOfRing k,out,_,_,_,e,gcd,every,?_⟩
  unfold p A B C at gcd
  simp only [A,B,C]
  rw [← gcd]
  exact e.2

end Wedge.Joined
