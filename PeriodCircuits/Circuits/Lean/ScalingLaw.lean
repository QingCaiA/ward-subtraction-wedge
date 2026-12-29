import BroadB
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

open Stretch
theorem regionScale (h : region a b c) (k0 : 0<k) : region (k*a) (k*b) (k*c) := by
  obtain ⟨x,y,z,l,r⟩ := h
  unfold region
  rw [Nat.mul_left_comm 2,← Nat.mul_sub,← Nat.mul_sub,Nat.mul_left_comm 2,
    ← Nat.mul_sub,Nat.mul_div_mul_left _ _ k0,Nat.mul_mod_mul_left]
  exact ⟨Nat.mul_lt_mul_of_pos_left x k0,Nat.mul_lt_mul_of_pos_left y k0,
    Nat.mul_lt_mul_of_pos_left z k0,l,Nat.mul_lt_mul_of_pos_left r k0⟩

theorem scalePeriod {α : Sort _} {x y : Nat → α} (k0 : 0<k)
    (bl : Blocks x y (fun n => k*n)) (s : Nat) :
    Period y s (k*p) ↔ Period x (s/k) p := by
  have sm : ScaleMap (fun n => k*n) :=
    ⟨Nat.mul_zero _,fun _ _ h => Nat.mul_lt_mul_of_pos_left h k0⟩
  constructor
  · intro u n l
    let i := k*n+s%k
    have a := Nat.mod_lt s k0
    have lo : s≤i := by
      have := Nat.mul_le_mul_left k l
      have := Nat.mod_add_div s k
      unfold i;omega
    have e := u i lo
    rw [bl (n+p) _ (by dsimp only;rw [Nat.left_distrib];unfold i;omega)
      (by dsimp only;rw [Nat.mul_succ,Nat.left_distrib];unfold i;omega),
      bl n _ (by dsimp only;unfold i;omega) (by dsimp only;rw [Nat.mul_succ];unfold i;omega)] at e
    exact e
  intro u i l
  obtain ⟨n,a,b⟩ := sm.locate i
  change k*n≤i at a
  change i<k*(n+1) at b
  have e : s/k≤n := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul k0).mpr (by rw [Nat.mul_comm];exact Nat.lt_of_le_of_lt l b))
  rw [bl n _ a b,bl (n+p) _ (by dsimp only;rw [Nat.left_distrib];omega)
    (by dsimp only;rw [Nat.mul_succ,Nat.left_distrib];rw [Nat.mul_succ] at b;omega),u _ e]

theorem exactScale (h : region a b c) (e : Exact a b c p q Q) (k0 : 0<k) :
    Exact (k*a) (k*b) (k*c) (k*p) (k*q) (k*Q) := by
  have hk := regionScale h k0
  obtain ⟨_,_,ha,hb,hc,_⟩ := Ledger.setup h e
  have sm : ScaleMap (fun n => k*n) :=
    ⟨Nat.mul_zero _,fun _ _ h => Nat.mul_lt_mul_of_pos_left h k0⟩
  have bl := sgBlocks sm ha hb hc (Nat.mul_pos k0 ha) (Nat.mul_lt_mul_of_pos_left hb k0)
    (Nat.mul_lt_mul_of_pos_left hc k0) (fun _ _ => Nat.left_distrib _ _ _)
    (fun _ _ => Nat.left_distrib _ _ _) (fun _ _ => Nat.left_distrib _ _ _)
  have base := (finiteClassification _ _ _ hk).1
  have v : k ∣ scale (k*a) (k*b) (k*c) :=
    Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
  have gp := Nat.dvd_trans v (gcdSieve hk base).1.1
  refine ⟨Nat.mul_pos k0 e.1,?_⟩
  intro s d dp
  by_cases f : k ∣ d
  · obtain ⟨t,rfl⟩ := f
    have tp : 0<t := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left _ _) dp
    rw [scalePeriod k0 bl,scalePeriod k0 (lossBlocks bl),(e.2 _ t tp).1,(e.2 _ t tp).2,
      Nat.mul_dvd_mul_iff_left k0,Nat.le_div_iff_mul_le k0,Nat.le_div_iff_mul_le k0,
      Nat.mul_comm q,Nat.mul_comm Q]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have n := fun x => f (Nat.dvd_trans gp x)
  have n1 : ¬k*p ∣ d := fun x => f (Nat.dvd_trans (Nat.dvd_mul_right _ _) x)
  rw [(base.2 s d dp).1,(base.2 s d dp).2]
  exact ⟨iff_of_false (fun x => n x.1) (fun x => n1 x.1),
    iff_of_false (fun x => n x.1) (fun x => n1 x.1)⟩

theorem scaleOnce (k0 : 0<k)
    (f : ∀ S, Once a b c p S → p=S) :
    ∀ S, Once (k*a) (k*b) (k*c) (k*p) S → k*p=S := by
  intro S t
  unfold Once at t
  simp only [← Nat.left_distrib,Nat.mul_dvd_mul_iff_left k0] at t
  rcases t with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩
  · exact congrArg (k*·) (f _ (.inl ⟨rfl,g⟩))
  · exact congrArg (k*·) (f _ (.inr (.inl ⟨rfl,g⟩)))
  exact congrArg (k*·) (f _ (.inr (.inr ⟨rfl,g⟩)))

theorem scaledZone {W : Nat} (lw : 8≤W) (fw : W%2=0) (ln : 2≤n)
    (a1 : a=(n+1)*W-5) (b1 : b=2*a+3) (c1 : c=b+W) (k0 : 0<k) :
    region (k*a) (k*b) (k*c) ∧ ∃ p q Q, Exact a b c p q Q ∧
      Exact (k*a) (k*b) (k*c) (k*p) (k*q) (k*Q) ∧
      (∀ S, Once (k*a) (k*b) (k*c) (k*p) S → k*p=S) ∧
      k*p=hitGcd (k*a) (k*b) (k*c) (k*p) := by
  obtain ⟨h,p,q,Q,e,f,_⟩ := wholeZone lw fw ln a1 b1 c1
  have e1 := exactScale h e k0
  have v := scaleOnce k0 f
  exact ⟨regionScale h k0,p,q,Q,e,e1,v,(formulaOf (regionScale h k0) e1 v).1⟩
end Wedge.Circuit
