import PhaseBound
namespace Wedge.Residue
open Ledger Single
set_option maxHeartbeats 1200000
variable {o : Nat → Prop} {p q u v w d k r n b j t S : Nat} {g : Nat → Nat}


def occupied (o : Nat → Prop) (w n : Nat) := ∃ i, o (n+i*w)

theorem occupations (s : Stage o p q) (w : Nat) :
    Period (occupied o w) q (Nat.gcd p w) := by
  have r : Period (occupied o w) q p := by
    intro n l
    unfold occupied
    apply propext
    apply exists_congr
    intro i
    rw [Nat.add_right_comm,s.per _ (by omega)]
  apply r.euclid
  apply Period.stepClosed s.1 r
  rintro n l ⟨i,y⟩
  have pe := s.per.mul w (n+i*w) (by omega)
  have := s.1
  refine ⟨i+p-1,?_⟩
  rw [show n+w+(i+p-1)*w=n+i*w+w*p by
    have h := Nat.succ_mul (i+p-1) w
    rw [show (i+p-1).succ=i+p by omega,Nat.add_mul,Nat.mul_comm p w] at h
    omega,pe]
  exact y

theorem follow (a : Triangle o q u v w) (small : w<u+v)
    (e : d ∣ u+v) (b : d ∣ w) (l : o t) (N : Nat) :
    ∃ x, N≤x ∧ x%d=t%d ∧ o x := by
  induction N with
  | zero => exact ⟨_,Nat.zero_le _,rfl,l⟩
  | succ N ih =>
    obtain ⟨x,y,z,f⟩ := ih
    by_cases g : o (x+(u+v))
    · refine ⟨_,by omega,?_,g⟩
      obtain ⟨k,a1⟩ := e
      rwa [a1,Nat.add_mul_mod_self_left]
    have k : o (x+(u+v-w)) := Classical.byContradiction (fun r => g ((a.rot.rot.along f).mpr r))
    refine ⟨_,by omega,?_,k⟩
    obtain ⟨i,s⟩ := Nat.dvd_sub e b
    rwa [s,Nat.add_mul_mod_self_left]

theorem allOrbits (s : Stage o p q) (a : Triangle o q u v w)
    (small : w<u+v) (hit : p ∣ u+v) (front : ∀ i, i<Nat.gcd p w → o i) :
    ∀ n, q≤n → occupied o w n := by
  intro n l
  let d := Nat.gcd p w
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ s.1
  have k := front (n%d) (Nat.mod_lt n dp)
  obtain ⟨x,m,e,y⟩ := follow a small (Nat.dvd_trans (Nat.gcd_dvd_left p w) hit)
    (Nat.gcd_dvd_right p w) k (q+1)
  rw [Nat.mod_mod] at e
  by_cases j : q<n
  · rw [Lift.Merge.tailResidue (occupations s w |>.later (by omega : q≤q+1)) j m (Eq.symm e)]
    exact ⟨0,by rwa [Nat.zero_mul,Nat.add_zero]⟩
  have t := occupations s w
  rw [← t _ l,Lift.Merge.tailResidue (t.later (by omega : q≤q+1)) (by change q<n+d;omega) m
      (by change (n+d)%d=x%d;rw [Nat.add_mod_right];exact e.symm)]
  exact ⟨0,by rwa [Nat.zero_mul,Nat.add_zero]⟩

theorem someDouble (a : Only o p q u v w) (N : Nat) :
    ∃ n, N≤n ∧ q≤n ∧ o n ∧ o (n+2*w) := by
  obtain ⟨t,l,x⟩ := (a.both (N+q) (by omega)).1
  apply Classical.byContradiction
  intro no
  have aux (i : Nat) (h : t≤i) (z : o i) :
      ¬o (i+2*w) ∧ (o (i+(u+w)) ∨ o (i+(v+w))) := by
    have r : ¬o (i+2*w) := fun y => no ⟨i,by omega,by omega,z,y⟩
    refine ⟨r,?_⟩
    apply Classical.byContradiction
    intro k
    apply a.tri.back (i+w) (by omega)
    exact ⟨a.tri.law.rot.rot.push _ z,fun y => k (.inl (by rwa [show i+(u+w)=i+w+u by omega])),
      fun y => k (.inr (by rwa [show i+(v+w)=i+w+v by omega])),by rwa [show i+w+w=i+2*w by omega]⟩
  apply a.noColumn (by omega : q≤t)
  intro i
  have col (j : Nat) : o (t+j*(v+w)) ∧ ¬o (t+j*(v+w)+(u+w)) := by
    induction j with
    | zero => rw [Nat.zero_mul,Nat.add_zero];exact x
    | succ j ih =>
      obtain ⟨k,y⟩ := aux _ (by omega : t≤t+j*(v+w)) ih.1
      rw [Nat.succ_mul,← Nat.add_assoc]
      refine ⟨y.resolve_left ih.2,?_⟩
      rw [show t+j*(v+w)+(v+w)+(u+w)=t+j*(v+w)+2*w+(u+v) by omega, a.per _ (by omega)]
      exact k
  exact (col i).1

theorem someGap (a : Only o p q u v w) (rich : ∀ n, q≤n → occupied o w n) (N : Nat) :
    ∃ n, N≤n ∧ q≤n ∧ o n ∧ ¬o (n+2*w) := by
  obtain ⟨t,l,x⟩ := (a.both (N+q) (by omega)).1
  obtain ⟨i,g⟩ := rich (t+u) (by omega)
  have y : ¬o (t+u) := a.tri.law.push _ x.1
  have z : ¬o (t+u+w) := by rw [Nat.add_assoc];exact x.2
  apply Classical.byContradiction
  intro no
  have f (j : Nat) : o (t+u+i*w+j*w) ∨ o (t+u+i*w+j*w+w) := by
    induction j with
    | zero => rw [Nat.zero_mul,Nat.add_zero];exact .inl g
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      rcases ih with r|r
      · exact .inr (Classical.byContradiction (fun e =>
          no ⟨_,by omega,by omega,r,by rwa [show t+u+i*w+j*w+2*w=t+u+i*w+j*w+w+w by omega]⟩))
      exact .inl r
  have h1 := f (i*(p-1))
  have h2 := a.stage.per.mul (i*w) (t+u) (by omega)
  have h3 := a.stage.per.mul (i*w) (t+u+w) (by omega)
  have hp := a.stage.1
  have m : i*w+i*(p-1)*w=i*w*p := by
    rw [Nat.mul_assoc i (p-1),← Nat.mul_add,Nat.add_comm w,← Nat.succ_mul,
      show (p-1).succ=p by omega,Nat.mul_comm p w,Nat.mul_assoc]
  rw [show t+u+i*w+i*(p-1)*w=t+u+i*w*p by omega,h2,
    show t+u+i*w*p+w=t+u+w+i*w*p by omega,h3] at h1
  exact z (h1.resolve_left y)

end Wedge.Residue

