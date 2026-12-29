import Ledger
namespace Wedge.Ledger
variable {o : Nat → Prop} {p q u v w : Nat}

noncomputable def Z (o : Nat → Prop) (p q : Nat) := total (F o) q p
noncomputable def M (o : Nat → Prop) (p q S d : Nat) := total (cross o S d) q p

theorem indicator (h : Stage o p q) : Period (F o) q p := by
  intro n l
  unfold F;rw [h.per n l]

theorem markPeriod (h : Stage o p q) {S d : Nat} (le : d ≤ S) : Period (cross o S d) q p := by
  intro n l
  unfold cross
  rw [h.per n l,show n+p+S-d=n+S-d+p by omega,h.per _ (by omega)]
  simp [show d ≤ n+p+S by omega,show d ≤ n+S by omega]

theorem terminal (h : Stage o p q) (a : Triangle o q u v w) {n : Nat} (l : q ≤ n) :
    I o (v+w) u n=I o (v+w) u q := by
  induction l with
  | refl => rfl
  | @step n l ih =>
    have g := a.law.rot.noDefect a.td h.1 (h.per.later l)
    rw [delta a.law.rot,ih]
    simp [defect,bit,g]

theorem average (h : Stage o p q) (a : Triangle o q u v w) :
    (p:Int)*I o (v+w) u q + (u:Int)*M o p q (v+w) u =
    ((v:Int)+w)*Z o p q := by
  let x := fun i => total (F o) i (v+w)
  let y := fun i => total (cross o (v+w) u) i u
  have eq (n : Nat) (l : q ≤ n) : x n + y q=y n+x q := by
    have := terminal h a l
    unfold I at this
    unfold x y;omega
  have m (k : Nat) : total x q k+k*y q=total y q k+k*x q := by
    induction k with
    | zero => simp [total];rfl
    | succ k ih =>
      rw [add,add,Nat.succ_mul,Nat.succ_mul]
      have := eq (q+k) (by omega);omega
  have e := m p
  unfold x y at e
  rw [avg (indicator h),avg (markPeriod h a.td)] at e
  have t := congrArg (fun n : Nat => (n:Int)) e
  simp only [Int.natCast_add,Int.natCast_mul] at t
  unfold I Z M
  rw [Int.mul_sub]
  omega

theorem noMarks (h : Stage o p q) (a : Triangle o q u v w) (pv : 0 < v) :
    M o p q (v+w) u=0 ↔ p ∣ v+w := by
  have td := a.td
  constructor
  · intro m
    apply ((h.2 q (v+w) (by omega)).mp _).1
    apply Period.stepClosed h.1 h.per
    intro i l z
    apply (a.along z).mpr
    intro y
    have k := zeroAfter (markPeriod h td) h.1 m i l
    unfold cross bit at k
    rw [show i+(v+w)-u=i+(v+w-u) by omega,ite_eq_left ⟨z,by omega,y⟩] at k
    omega
  · intro b
    have g := (h.2 q _ (by omega : 0 < v+w)).mpr ⟨b,Nat.le_refl _⟩
    have zero (i : Nat) (l : q ≤ i) : cross o (v+w) u i=0 := by
      have y := a.law.rot.splitPair i
      unfold cross bit
      apply ite_eq_right
      rintro ⟨z,k⟩
      exact (y z).mp (by rwa [g i l]) k
    exact (constSum zero).trans (Nat.mul_zero _)

theorem normalized (h : Stage o p q) (a : Triangle o q u v w) (pu : 0 < u) (pv : 0 < v)
    {n : Nat} (l : q ≤ n) :
    (p:Int)*I o (v+w) u n ≤ ((v:Int)+w)*Z o p q ∧
    ((p:Int)*I o (v+w) u n = ((v:Int)+w)*Z o p q ↔ p ∣ v+w) := by
  rw [terminal h a l,← average h a,← noMarks h a pv]
  have z := Int.mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg (M o p q (v+w) u))
  by_cases y : M o p q (v+w) u=0
  · rw [y];simp
  have := Int.mul_pos (show (0:Int)<u by omega) (show (0:Int)<M o p q (v+w) u by omega)
  omega

theorem doubleLocal (a : Triangle o q u v w) (ab : Period o q (u+v)) (ac : Period o q (u+w))
    {n : Nat} (l : q ≤ n) : o n ↔ ¬o (n+u) ∧ ¬o (n+v) := by
  have x : o (n+v)=o (n+w) := by
    rw [← ac _ (by omega),show n+v+(u+w)=n+w+(u+v) by omega,ab _ (by omega)]
  have t := a.law.right n (a.back n l)
  grind only

theorem coverMass (h : Stage o p q) (a : Triangle o q u v w) :
    2*Z o p q + M o p q (v+w) u ≤ p ∧
    (Period o q (u+v) → Period o q (u+w) → 2*Z o p q + M o p q (v+w) u = p) := by
  let f := fun n => F o (n+(v+w))+F o (n+(u+v+w))+cross o (v+w) u n
  have td := a.td
  have localBound (i : Nat) (l : q ≤ i) :
      f i ≤ 1 ∧ (Period o q (u+v) → Period o q (u+w) → f i=1) := by
    have A := a.apart i l
    have B := a.along (t:=i)
    have C := a.law.push (i+(v+w))
    rw [show i+(v+w)+u=i+(u+v+w) by omega] at C
    unfold f F bit cross
    rw [show i+(v+w)-u=i+(v+w-u) by omega]
    have le : u ≤ i+(v+w) := by omega
    constructor
    · unfold bit
      grind -ring only
    intro ab ac
    have t := a.law.right (i+(u+v+w)) (a.back _ (by omega))
    rw [show i+(u+v+w)+u=i+(u+v)+(u+w) by omega,ac _ (by omega),ab _ l,
      show i+(u+v+w)+v=i+(v+w)+(u+v) by omega,ab _ (by omega),
      show i+(u+v+w)+w=i+(v+w)+(u+w) by omega,ac _ (by omega)] at t
    unfold bit
    grind -ring only
  have rot (j : Nat) : total (fun i => F o (i+j)) q p=Z o p q := by
    have d (k : Nat) : total (fun i => F o (i+j)) q k = total (F o) (q+j) k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [add,add,ih,show q+k+j=q+j+k by omega]
    exact (d p).trans (rotate (indicator h) j)
  have eq : total f q p = 2*Z o p q + M o p q (v+w) u := by
    unfold f M
    rw [countSum,countSum,rot,rot];omega
  rw [← eq]
  constructor
  · suffices ∀ k, total f q k ≤ k from this p
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => rw [add];have := (localBound (q+k) (by omega)).1;omega
  intro ab ac
  exact (constSum (fun i l => (localBound i l).2 ab ac)).trans (Nat.mul_one _)

end Wedge.Ledger
