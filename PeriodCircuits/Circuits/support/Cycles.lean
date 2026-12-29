import Divisors
namespace Wedge.Cycles

def track (i : Nat) :=
  if i%2=0 then [1,0,1,0,0,1,0,2,1,0,1][i/2%11]?.getD 4
  else [2,1,0,0,2,1,0,0,2,1,1,0,2,1,1,0,2,2,1,0,2,2,1,0,3][i/2%25]?.getD 4

def localCheck (i : Nat) : Prop :=
  track (i+36) = missing (track (i+22)) (track (i+6)) (track i) ∧
  (track i = 0 → track (i+80) ≠ 0)

theorem trackReduce (n i : Nat) (h : i%2=0) :
    track (n+i) = track ((if n%2=0 then n%22 else n%50)+i) := by
  unfold track
  by_cases k : n%2=0
  · rw [ite_eq_left k,ite_eq_left (by omega),ite_eq_left (by omega),
      show (n+i)/2%11=(n%22+i)/2%11 by omega]
  · rw [ite_eq_right k,ite_eq_right (by omega),ite_eq_right (by omega),
      show (n+i)/2%25=(n%50+i)/2%25 by omega]

set_option maxRecDepth 4000 in
theorem cyclicFailure :
    region 14 30 36 ∧ (∀ n, localCheck n) ∧ (∀ n, track (n+550)=track n) ∧
    (track 5 = 0 ∧ track (5+44) ≠ 0) ∧ (track 8 = 0 ∧ track (8+50) ≠ 0) ∧
    (track 5 = 0 ∧ track (5+66) ≠ 0) ∧ track 0 ≠ 0 := by
  refine ⟨by unfold region;decide +kernel,?_,?_,by decide +kernel⟩
  · have finite : ∀ i : Fin 50,
        track (i.val+36) = missing (track (i.val+22)) (track (i.val+6)) (track i.val) ∧
        (track i.val = 0 → track (i.val+80) ≠ 0) := by decide +kernel
    intro n
    let r := if n%2=0 then n%22 else n%50
    have lo : r < 50 := by unfold r;split <;> omega
    have e : track n = track r := trackReduce n 0 rfl
    unfold localCheck
    rw [trackReduce n 36 rfl,trackReduce n 22 rfl,trackReduce n 6 rfl,trackReduce n 80 rfl,e]
    exact finite ⟨r,lo⟩
  · intro n
    unfold track
    rw [show (n+550)%2=n%2 by omega,show (n+550)/2%11=n/2%11 by omega,
      show (n+550)/2%25=n/2%25 by omega]

def alt (n : Nat) := (2*n)%3

theorem gcdFailure :
    region 20 43 52 ∧ (∀ n, alt (n+52) = missing (alt (n+32)) (alt (n+9)) (alt n)) ∧
    (∀ n, alt n = 0 → alt (n+115) ≠ 0) ∧
    (∀ s d, Period (fun n => alt n = 0) s d ↔ 3 ∣ d) ∧
    (∀ s d, Period alt s d ↔ 3 ∣ d) ∧ hitGcd 20 43 52 3 = 9 ∧ alt 1 ≠ 0 := by
  refine ⟨by unfold region;decide +kernel,?_,?_,?_,?_,by decide +kernel⟩
  · intro n
    have k (i : Nat) : alt (n+i) = alt (n%3+i) := by unfold alt;omega
    have v : alt n = alt (n%3) := k 0
    rw [k 52,k 32,k 9,v]
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h <;> rw [h] <;> decide +kernel
  · intro n;unfold alt;omega
  · intro s d
    constructor
    · intro h
      have u := (Iff.of_eq (h (3*s) (by omega))).mpr (by unfold alt;omega)
      unfold alt at u;omega
    · intro h i _
      apply propext
      unfold alt;omega
  · intro s d
    constructor
    · intro h
      have u := h s (Nat.le_refl _)
      unfold alt at u;omega
    · intro h i _;unfold alt;omega

end Wedge.Cycles

