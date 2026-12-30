import PhaseSum
namespace Wedge.Residue
open Ledger Single
set_option maxHeartbeats 1200000
variable {o : Nat → Prop} {p q u v w d k r n b j t S : Nat} {g : Nat → Nat}

theorem positiveFlow (a : MoveLaw o u v w) (h : r≤k) (e : u+v=k*d) (b : w=r*d)
    (m n : Nat) : stock o (u+v) w d k r n≤stock o (u+v) w d k r (n+m*d) := by
  induction m with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact Nat.le_refl _
  | succ m ih => rw [Nat.succ_mul,← Nat.add_assoc, flow a h e b];omega

theorem phasePeriod (s : Stage o p q) (a : MoveLaw o u v w) (h : r≤k)
    (e : u+v=k*d) (b : w=r*d) (size : w≤u+v) :
    Period (stock o (u+v) w d k r) q (Nat.gcd d p) := by
  apply Period.euclid
  · intro i z
    rw [flow a h e b]
    have f := a.noDefect size s.1 (s.per.later z)
    simp [defect,bit,f]
  intro i z
  unfold stock
  rw [lanePeriod (indicator s) _ _ _ z,lanePeriod (markPeriod s size) _ _ _ z]

theorem hitRead (a : MoveLaw o u v w) (h : Period o q (u+v)) (z : q≤n) :
    stock o (u+v) w d k r n=lane (F o) d k n := by
  have e (i : Nat) : lane (cross o (u+v) w) d i n=0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [step,ih,Nat.zero_add]
      unfold cross bit
      apply ite_eq_right
      rintro ⟨x,y,t⟩
      exact (a.splitPair _ x).mp (by rwa [h _ (by omega)]) ⟨y,t⟩
  unfold stock;rw [e,Nat.sub_zero]

/-- Same vector on all residues of a fixed progression. P is an allowed tail period.
The extra clauses at a hit bind the capacity and the copy count on each residue. -/
def Allocation (o : Nat → Prop) (S w P : Nat) (X : Int) :=
  ∀ d k r, 0<d → S=k*d → w=r*d → ∀ n, ∃ V : Nat → Nat,
    Period V 0 (Nat.gcd d P) ∧ (total V 0 d:Int)=X ∧
    (∀ i, stock o S w d k r (n+i)≤V i) ∧
    (P ∣ S → ∀ i, 2*V i≤k ∧ ∀ b c, k=c*b → P ∣ b*d → c ∣ V i)

theorem allocate {P : Nat} (s : Stage o p q) (a : MoveLaw o u v w)
    (size : w≤u+v) (pos : 0<u+v) (dv : p ∣ P) :
    Allocation o (u+v) w P (I o (u+v) w q) := by
  intro d k r dp e b n
  have h : r≤k := Nat.le_of_mul_le_mul_right (by omega : r*d≤k*d) dp
  let X := stock o (u+v) w d k r
  have pd : Period X q d := by
    intro i z
    rw [show X=stock o (u+v) w d k r from rfl,flow a h e b]
    have v1 := a.noDefect size s.1 (s.per.later z)
    simp [defect,bit,v1]
  have pp : Period X q P := by
    obtain ⟨i,di⟩ := dv
    rw [di,Nat.mul_comm]
    exact (show Period X q p from by
      intro t z;unfold X stock
      rw [lanePeriod (indicator s) _ _ _ z,lanePeriod (markPeriod s size) _ _ _ z]).mul i
  let m := n+q*d
  have lo : q≤m := by have := Nat.le_mul_of_pos_right q dp;unfold m;omega
  let V := fun i => X (m+i)
  refine ⟨V,?_,?_,?_,?_⟩
  · intro i _
    unfold V
    rw [← Nat.add_assoc,pd.euclid pp _ (by omega)]
  · have same (i : Nat) : total V 0 i=total X m i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [add,add,ih,Nat.zero_add]
    rw [same]
    have z := rotate pd (m-q)
    rw [Nat.add_sub_cancel' lo] at z
    rw [z]
    exact partition h e b q
  · intro i
    unfold V X m
    rw [Nat.add_right_comm n]
    exact positiveFlow a h e b q _
  intro y i
  have t : Period o q (u+v) := (s.2 _ _ pos).mpr ⟨Nat.dvd_trans dv y,Nat.le_refl _⟩
  unfold V X
  rw [hitRead a t (by omega : q≤m+i)]
  refine ⟨laneLe (by rwa [← e]) a.rot.rot b (by omega),?_⟩
  intro l c eq dl
  by_cases z : l=0
  · rw [eq,z,Nat.mul_zero]
    exact Nat.dvd_zero _
  have pm : Period (F o) q (l*d) := by
    intro t1 z1
    unfold F
    rw [(s.2 _ _ (Nat.mul_pos (by omega : 0<l) dp)).mpr ⟨Nat.dvd_trans dv dl,Nat.le_refl _⟩ _ z1]
  rw [eq,laneMultiple pm c (by omega : q≤m+i)]
  exact Nat.dvd_mul_right _ _

end Wedge.Residue

