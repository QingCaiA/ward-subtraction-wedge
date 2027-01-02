import Std
namespace Wedge.Wide
set_option maxHeartbeats 1200000

def W (n : Nat) := 5*n+2
def X (n : Nat) := 2*n+2
def R (n : Nat) := 3*n+2
def offset (n : Nat) := 13*n+6
def BigSum (n k : Nat) := (4*W n)*k + offset n
def a (n k : Nat) := k*W n+n
def b (n k : Nat) := 2*a n k + X n
def c (n k : Nat) := b n k + W n

variable {n k d t L B : Nat}

theorem disjointOffset (odd : n%2=1) : Nat.Coprime (4*W n) (offset n) := by
  let v := Nat.gcd (4*W n) (offset n)
  have x : v ∣ 4*W n := Nat.gcd_dvd_left _ _
  have y : v ∣ offset n := Nat.gcd_dvd_right _ _
  have z : v ∣ 20*offset n - 13*(4*W n) :=
    Nat.dvd_sub (Nat.dvd_mul_left_of_dvd y _) (Nat.dvd_mul_left_of_dvd x _)
  rw [show 20*offset n - 13*(4*W n)=16 by unfold W offset;omega] at z
  have two : Nat.Coprime (offset n) 2 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec]
    have h : offset n%2=1 := by unfold offset;omega
    simp [h]
  have h : Nat.Coprime (offset n) 16 := two.pow_right 4
  exact (Nat.Coprime.coprime_dvd_left y h).eq_one_of_dvd z

theorem gcdWR (odd : n%2=1) : Nat.gcd (W n) (R n)=1 := by
  let v := Nat.gcd (W n) (R n)
  have x : v ∣ W n := Nat.gcd_dvd_left _ _
  have y : v ∣ R n := Nat.gcd_dvd_right _ _
  have h := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_left_of_dvd x 4) (disjointOffset odd)
  have z : v ∣ offset n := by
    rw [show offset n=2*W n+R n by unfold W R offset;omega]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd x _) y
  exact h.eq_one_of_dvd z

/-- Simultaneously include every small positive divisor which is coprime
    to B, while the whole product stays coprime to B. -/
theorem commonProduct (B L : Nat) :
    ∃ m, 0<m ∧ Nat.Coprime m B ∧
      ∀ d, 0<d → d≤L → Nat.Coprime d B → d∣m := by
  induction L with
  | zero => exact ⟨1,by decide,Nat.coprime_one_left B,fun d h k _ => by omega⟩
  | succ L ih =>
    obtain ⟨m,pos,cop,div⟩ := ih
    by_cases h : Nat.Coprime (L+1) B
    · refine ⟨m*(L+1),Nat.mul_pos pos (by omega),cop.mul_left h,?_⟩
      intro d a b c
      by_cases eq : d=L+1
      · rw [eq];exact Nat.dvd_mul_left _ _
      exact Nat.dvd_mul_right_of_dvd (div d a (by omega) c) _
    exact ⟨m,pos,cop,fun d a b c => div d a (by
      have : d≠L+1 := fun eq => h (eq ▸ c)
      omega) c⟩

def Clear (n k : Nat) := ∀ d, 1<d → d≤n-2 → ¬d∣BigSum n k

/-- An infinite arithmetic progression of acceptable k, for each n. -/
theorem progression (odd : n%2=1) :
    ∃ m, 0<m ∧ ∀ t, Clear n (m*(t*offset n+1)) := by
  obtain ⟨m,pos,h,f⟩ := commonProduct (offset n) (n-2)
  refine ⟨m,pos,?_⟩
  intro t d lo hi div
  have x : Nat.Coprime (t*offset n+1) (offset n) := by
    unfold Nat.Coprime
    rw [Nat.gcd_mul_right_add_left,Nat.gcd_one_left]
  have y : Nat.Coprime (BigSum n (m*(t*offset n+1))) (offset n) := by
    unfold BigSum Nat.Coprime
    rw [Nat.gcd_add_self_left]
    exact ((disjointOffset odd).mul_left (h.mul_left x)).gcd_eq_one
  have cop := Nat.Coprime.coprime_dvd_left div y
  have dm := f d (by omega) hi cop
  have a : d ∣ (4*W n)*(m*(t*offset n+1)) :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd dm _) _
  have b : d ∣ offset n := (Nat.dvd_add_right a).mp div
  exact Nat.ne_of_gt lo (cop.eq_one_of_dvd b)

theorem existence (odd : n%2=1) (L : Nat) : ∃ k, 3≤k ∧ L≤k ∧ Clear n k := by
  obtain ⟨m,pos,h⟩ := progression odd
  have z := Nat.le_mul_of_pos_left ((L+3)*offset n+1) pos
  have u := Nat.le_mul_of_pos_right (L+3) (show 0<offset n by unfold offset;omega)
  exact ⟨_,by omega,by omega,h (L+3)⟩

theorem identities (n k : Nat) :
    b n k - a n k = k*W n + R n ∧
    a n k + b n k = (3*k+1)*W n ∧ b n k + c n k = BigSum n k := by
  have rel : 3*n + X n = W n := by unfold W X;omega
  have r : n+X n=R n := by unfold X R;omega
  have q : 4*n+2*X n+W n=offset n := by unfold X W offset;omega
  unfold BigSum c b a
  rw [Nat.add_mul,Nat.mul_assoc 3,Nat.one_mul,Nat.mul_assoc 4,Nat.mul_comm (W n) k]
  omega

end Wedge.Wide
