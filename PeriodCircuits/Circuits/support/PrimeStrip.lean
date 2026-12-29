import BranchStrip

namespace Wedge.Road
open Single Lift Stretch

def PrimeIndex (n : Nat) := 1<n ∧ ∀ d, 1<d → d ∣ n → d=n

def Passes (a b c d S j : Nat) :=
  PrimeIndex j ∧ S=j*d ∧ Once a b c d S ∧ 0<d ∧ scale a b c ∣ d ∧
  ¬d ∣ a ∧ ¬d ∣ b ∧ ¬d ∣ c ∧ ¬d ∣ a+b+c ∧ Bounds a b c d S j ∧
  (∀ E F, ((S=a+b ∧ E=a+c ∧ F=b+c) ∨ (S=a+c ∧ E=a+b ∧ F=b+c) ∨
    (S=b+c ∧ E=a+b ∧ F=a+c)) →
    Margin d (j*scale a b c) E ∧ Margin d (j*scale a b c) F ∧ E%d≠F%d)

def SafeSum (a b c S : Nat) := ∀ d j, ¬Passes a b c d S j

variable {a b c p q Q S m j k d : Nat}

theorem primePart (h : 1<m) : ∃ j, PrimeIndex j ∧ j ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : ∀ j, 1<j → j ∣ m → j=m
    · exact ⟨m,⟨h,e⟩,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro no
    apply e
    intro j l t
    have := Nat.le_of_dvd (by omega : 0<m) t
    by_cases z : j<m
    · obtain ⟨i,h1,h2⟩ := ih j z l
      exact False.elim (no ⟨i,h1,Nat.dvd_trans h2 t⟩)
    omega

theorem gcdBlow (p W k : Nat) : Nat.gcd (k*p) W ∣ k*Nat.gcd p W := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)

theorem boundsFactor (b1 : Bounds a b c p S m) (eq : m=j*k) (kp : 0<k) (hp : 0<p) : Bounds a b c (k*p) S j := by
  have jm : j≤m := by rw [eq];exact Nat.le_mul_of_pos_right _ kp
  have r := Nat.mul_le_mul_right (scale a b c) jm
  refine ⟨Nat.le_trans r b1.1,fun t => Nat.le_trans r (b1.2.1 t),?_,?_⟩
  · intro x
    have g := Nat.le_of_dvd (Nat.mul_pos kp (Nat.gcd_pos_of_pos_left (c-b) hp))
      (gcdBlow p (c-b) k)
    have l : (j-1)*k≤m-1 := by rw [Nat.sub_mul,Nat.one_mul,← eq];omega
    have y := Nat.mul_le_mul_left (j-1) g
    rw [← Nat.mul_assoc] at y
    exact Nat.lt_of_le_of_lt (Nat.le_trans y (Nat.mul_le_mul_right _ l)) (b1.2.2.1 x)
  intro h
  obtain ⟨t,I,u,v⟩ := b1.2.2.2 h
  refine ⟨t,fun i => I (i*k),fun i => ?_,?_⟩
  · rw [← Nat.mul_assoc]
    exact u (i*k)
  intro i l f z a1
  exact Nat.eq_of_mul_eq_mul_right kp (v _ _ (by rw [eq];exact Nat.mul_lt_mul_of_pos_right f kp)
    (by rw [eq];exact Nat.mul_lt_mul_of_pos_right z kp) a1)

theorem marginUp {r t E : Nat} (h : Margin p r E) (l : t≤r) (div : p ∣ d)
    (pos : 0<d) : Margin d t E := by
  have b : E%d%p=E%p := Nat.mod_mod_of_dvd _ div
  have z : p ∣ d-(E%d-E%p) := Nat.dvd_sub div (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq
    (show E%d%p=E%p%p by rw [b,Nat.mod_mod])))
  have := Nat.mod_lt E pos
  have := Nat.le_of_dvd (by omega : 0<d-(E%d-E%p)) z
  have := Nat.mod_le (E%d) p
  unfold Margin at *
  omega

theorem margins {E F u v w : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v) (l : ¬p ∣ u+w) (r : ¬p ∣ v+w)
    (eq : u+v=m*p) (se : E=u+w) (sf : F=v+w)
    (jm : j≤m) (div : p ∣ d) (pos : 0<d) :
    Margin d (j*scale a b c) E ∧ Margin d (j*scale a b c) F ∧ E%d≠F%d := by
  obtain ⟨_,_,_,_,_,_,_,_,z,y,x,_⟩ := necessary h e arr hit l r eq
  subst E F
  have a1 := Nat.mul_le_mul_right (scale a b c) jm
  refine ⟨marginUp z a1 div pos,marginUp y a1 div pos,?_⟩
  intro g
  apply x
  rw [← Nat.mod_mod_of_dvd (u+w) div,← Nat.mod_mod_of_dvd (v+w) div,g]

theorem primeObstruction (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) (eq : S=m*p) (f : m=j*k) (atom : PrimeIndex j) (pos : 0<k) :
    Passes a b c (k*p) S j := by
  have kp := Nat.mul_pos pos e.1
  have div : p ∣ k*p := Nat.dvd_mul_left _ _
  have up (t : Nat) (no : ¬p ∣ t) : ¬k*p ∣ t := fun v => no (Nat.dvd_trans div v)
  have eq1 : S=j*(k*p) := by rw [← Nat.mul_assoc,← f,eq]
  have y : k*p ∣ S := by rw [eq1];exact Nat.dvd_mul_left _ _
  obtain ⟨gp,_,na,nb,nc,ns,_⟩ := (gcdSieve h e).1
  have jm : j≤m := by rw [f];exact Nat.le_mul_of_pos_right _ pos
  refine ⟨atom,eq1,?_,kp,Nat.dvd_trans gp div,up _ na,up _ nb,up _ nc,up _ ns,
    boundsFactor (branchBounds h e z eq) f pos e.1,?_⟩
  · rcases z with ⟨rfl,_,u,v⟩|⟨rfl,_,u,v⟩|⟨rfl,_,u,v⟩
    · exact .inl ⟨rfl,y,up _ u,up _ v⟩
    · exact .inr (.inl ⟨rfl,y,up _ u,up _ v⟩)
    exact .inr (.inr ⟨rfl,y,up _ u,up _ v⟩)
  obtain ⟨_,_,_,hb,hc,_⟩ := Ledger.setup h e
  intro E F o
  rcases z with ⟨rfl,t,u,v⟩|⟨rfl,t,u,v⟩|⟨rfl,t,u,v⟩
  · exact margins h e (.inl ⟨rfl,rfl,rfl⟩) t u v eq (by omega) (by omega) jm div kp
  · exact margins h e (.inr (.inl ⟨rfl,rfl,rfl⟩)) t u (by rwa [Nat.add_comm]) eq
      (by omega) (by omega) jm div kp
  exact margins h e (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))) t (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm])
    eq (by omega) (by omega) jm div kp

theorem byPrime (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) (test : SafeSum a b c S) : p=S := by
  obtain ⟨m,t⟩ := z.div
  rw [Nat.mul_comm] at t
  obtain ⟨_,_,ha,hb,hc,_⟩ := Ledger.setup h e
  have b : 0<m := by
    by_cases g : m=0
    · rw [g,Nat.zero_mul] at t;unfold Once at z;omega
    omega
  by_cases l : 1<m
  · obtain ⟨j,k,i,r⟩ := primePart l
    have y : 0<i := by
      by_cases x : i=0
      · rw [x,Nat.mul_zero] at r;omega
      omega
    exact False.elim (test _ _ (primeObstruction h e z t r k y))
  rw [show m=1 by omega,Nat.one_mul] at t
  exact t.symm

end Wedge.Road
