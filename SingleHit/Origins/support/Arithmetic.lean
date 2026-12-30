import Coverage
namespace Wedge

theorem modOrbit {a b d m : Nat} (hm : 0 < m)
    (h : a % Nat.gcd m d = b % Nat.gcd m d) :
    ∃ r, r < m ∧ (a+r*d)%m = b%m := by
  let P (n : Nat) := ∃ i : Nat, (a+i*d)%m=n%m
  have base : P a := ⟨0,by simp⟩
  have mm : Period P 0 m := by
    intro n _
    unfold P
    rw [Nat.add_mod_right]
  have dd : Period P 0 d := by
    apply Period.stepClosed hm mm
    rintro n _ ⟨i,u⟩
    refine ⟨i+1,?_⟩
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_mod (a+i*d),u,← Nat.add_mod]
  let g := Nat.gcd m d
  have G := mm.euclid dd
  have cut (n : Nat) : P n = P (n%g) := by
    have u := G.mul (n/g) (n%g) (Nat.zero_le _)
    rw [Nat.mul_comm (n/g),Nat.mod_add_div] at u
    exact u
  have w : P b := by rw [cut b,← show a%g=b%g from h,← cut a];exact base
  obtain ⟨i,u⟩ := w
  exact ⟨i%m,Nat.mod_lt _ hm,by
    rw [Nat.add_mod,Nat.mod_mul_mod,← Nat.add_mod,u]⟩

theorem squareHit {a b d D L : Nat} (hD : 0 < D)
    (h : a%Nat.gcd (Nat.gcd D L) d=b%Nat.gcd (Nat.gcd D L) d) :
    let m := Nat.gcd D L
    ∃ r i, r < m ∧ i < D ∧ ∀ k, k < m →
      i+k*(D/m) < 2*D ∧ (b+(i+k*(D/m))*L)%D=(a+r*d)%D := by
  let m := Nat.gcd D L
  have hm : 0 < m := Nat.gcd_pos_of_pos_left L hD
  obtain ⟨r,u,e⟩ := modOrbit hm h
  obtain ⟨i,v,f⟩ := modOrbit (a:=b) (d:=L) hD e.symm
  have md : m ∣ D := Nat.gcd_dvd_left _ _
  have ml : m ∣ L := Nat.gcd_dvd_right _ _
  have eq : D/m*L=D*(L/m) := by
    calc
      _ = D/m*(m*(L/m)) := congrArg (D/m * ·) (Nat.mul_div_cancel' ml).symm
      _ = _ := by rw [← Nat.mul_assoc,Nat.div_mul_cancel md]
  refine ⟨r,i,u,v,?_⟩
  intro k l
  have sz := Nat.mul_le_mul_right (D/m) (Nat.le_of_lt l)
  rw [Nat.mul_div_cancel' md] at sz
  refine ⟨by change i+k*(D/m)<2*D;omega,?_⟩
  rw [Nat.add_mul,← Nat.add_assoc,Nat.mul_assoc k,eq,Nat.mul_left_comm k D,
    Nat.add_mul_mod_self_left,f]

theorem residueGcd {d e f L : Nat} (h : L=d+e ∨ L=d+f) :
    Nat.gcd (Nat.gcd (e+f) L) d = Nat.gcd d (Nat.gcd e f) := by
  apply Nat.dvd_antisymm
  · let g := Nat.gcd (Nat.gcd (e+f) L) d
    have d0 : g ∣ d := Nat.gcd_dvd_right _ _
    have s : g ∣ e+f := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have t : g ∣ L := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    refine Nat.dvd_gcd d0 ?_
    rcases h with u|u
    · have v := Nat.dvd_sub t d0
      rw [show L-d=e by omega] at v
      have w := Nat.dvd_sub s v
      rw [show e+f-e=f by omega] at w
      exact Nat.dvd_gcd v w
    · have v := Nat.dvd_sub t d0
      rw [show L-d=f by omega] at v
      have w := Nat.dvd_sub s v
      rw [show e+f-f=e by omega] at w
      exact Nat.dvd_gcd w v
  · let g := Nat.gcd d (Nat.gcd e f)
    have a : g ∣ d := Nat.gcd_dvd_left _ _
    have b : g ∣ e := Nat.dvd_trans (Nat.gcd_dvd_right d _) (Nat.gcd_dvd_left e f)
    have c : g ∣ f := Nat.dvd_trans (Nat.gcd_dvd_right d _) (Nat.gcd_dvd_right e f)
    refine Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_add b c) ?_) a
    rcases h with rfl|rfl
    · exact Nat.dvd_add a b
    · exact Nat.dvd_add a c

theorem massMono {g : Nat → Nat} {n m : Nat} (l : n ≤ m) : total g 0 n ≤ total g 0 m := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    change _ ≤ total g 0 m + _
    omega

theorem manyHits (g : Nat → Nat) (N m : Nat) (j : Nat → Nat)
    (inc : ∀ i, i < m → j i < j (i+1)) (sz : ∀ i, i < m → j i < N)
    (v : ∀ i, i < m → 1 ≤ g (j i)) : m ≤ total g 0 N := by
  have aux (k : Nat) (l : k ≤ m) : k ≤ total g 0 (j k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      apply Nat.le_trans _ (massMono (inc k l))
      change _ ≤ total g 0 (j k) + g (0+j k)
      rw [Nat.zero_add]
      have := v _ l
      have := ih (by omega)
      omega
  cases m with
  | zero => omega
  | succ m =>
    have e : m < m+1 := by omega
    apply Nat.le_trans _ (massMono (sz m e))
    change _ ≤ total g 0 (j m) + g (0+j m)
    rw [Nat.zero_add]
    have := v _ e
    have := aux m (by omega)
    omega

end Wedge

