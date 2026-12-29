import ReturnMap
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

def Census (o : Nat → Prop) (p q u v w d r t : Nat) :=
  ∃ k, 0<k ∧ d=k*p ∧ r=k*M o p q (u+w) v ∧ t=k*M o p q (v+w) u

theorem Census.div (c : Census o p q u v w d r t) : p ∣ d := by
  obtain ⟨k,_,rfl,_⟩ := c
  exact Nat.dvd_mul_left _ _

theorem Census.pos (c : Census o p q u v w d r t) (s : Only o p q u v w) :
    0<r ∧ 0<t ∧ 0<d := by
  obtain ⟨k,h,rfl,rfl,rfl⟩ := c
  exact ⟨Nat.mul_pos h (Nat.pos_of_ne_zero (mt (noMarks s.stage s.tri.swap s.pu).mp s.miss1)),
    Nat.mul_pos h (Nat.pos_of_ne_zero (mt (noMarks s.stage s.tri s.pv).mp s.miss2)),
    Nat.mul_pos h s.stage.1⟩

theorem Census.slope (c : Census o p q u v w d r t) (s : Only o p q u v w)
    (b : Loop o p q u v w N f z) : N*r=total z 0 N*(r+t) := by
  obtain ⟨k,h,rfl,rfl,rfl⟩ := c
  rw [← Nat.left_distrib,Nat.mul_left_comm N k,commonSlope s b,Nat.mul_left_comm k]

theorem wholeWindow (per : Period z 0 N) (pos : 0<N) (c : ∀ i, z i≤1)
    (eq : l*total z 0 N=N*h) : ∃ i, total z (i+1) l=h := by
  let y (i : Nat) := total z (i+1) l
  have avgEq : total y 0 N=N*h := by
    have b (n : Nat) : total y 0 n=total (fun i => total z i l) 1 n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [add,add,ih,Nat.zero_add,Nat.add_comm 1 n]
    have e := rotate per 1
    rw [Nat.zero_add] at e
    rw [b,avg (per.later (show 0≤1 by omega)),e,eq]
  have perY (i : Nat) : y (i+N)=y i := by
    unfold y
    rw [Nat.add_right_comm i N 1]
    exact total_eq _ _ _ _ (per.later (by omega))
  apply Classical.byContradiction
  intro no
  have cross (i : Nat) (h1 : y i≤h) : y (i+1)≤h := by
    have n : y i≠h := fun e => no ⟨i,e⟩
    have := slide z (i+1) l
    have := c (i+1+l)
    unfold y at *
    omega
  have low : ∃ i, y i≤h := by
    apply Classical.byContradiction
    intro none
    have b := leSum (z:=y) (t:=h+1) (fun i => Nat.lt_of_not_ge (fun e => none ⟨i,e⟩)) N
    rw [avgEq,Nat.mul_succ] at b;omega
  have all := everywhere (P:=fun i => y i≤h) (fun i _ => by dsimp only;rw [perY]) pos cross low
  have less (i : Nat) : y i<h := Nat.lt_of_le_of_ne (all i) (fun e => no ⟨i,e⟩)
  have b := sumLe (z:=y) (t:=h-1) (fun i => by have := less i;omega) N
  have := less 0
  rw [avgEq] at b
  have := Nat.le_of_mul_le_mul_left b pos
  omega

theorem red_unique (s : Only o p q u v w) (b : Loop o p q u v w N f z)
    (i j : Nat) (ph : f i%p=f j%p) : z i=z j := by
  have x := (same s (b.late i) (b.late j) ph).1
  rcases b.color i with ⟨a,k⟩|⟨a,k⟩ <;> rcases b.color j with ⟨y,t⟩|⟨y,t⟩
  · omega
  · exact False.elim (unique s (x.mpr t) k)
  · exact False.elim (unique s (x.mp k) t)
  omega

theorem integerReturn (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (a : Trail o q u v w f) (b : Loop o p q u v w N f z)
    (mean : l*r=(r+t)*h) (cl : d ∣ span (u+w) (v+w) l h) :
    (∀ j, f (j+l)%d=f j%d) ∧ Period z 0 l ∧ total z 0 l=h := by
  have mean' : l*total z 0 N=N*h := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<r+t by have := c.pos s;omega)
    rw [Nat.mul_assoc,← c.slope s b,Nat.mul_left_comm l N,mean,Nat.mul_assoc,Nat.mul_comm (r+t)]
  obtain ⟨i,m1⟩ := wholeWindow b.per b.pos b.bit mean'
  have e : f (i+l)%d=f i%d := by
    obtain ⟨k,g⟩ := cl
    rw [b.distance,m1,g,Nat.add_mul_mod_self_left]
  have all := repeatAt s c.div a e
  have per : Period z 0 l := by
    intro j _
    apply red_unique s b
    rw [← Nat.mod_mod_of_dvd _ c.div,← Nat.mod_mod_of_dvd (f j) c.div,all]
  exact ⟨all,per,by rw [← m1,← rotate per (i+1),Nat.zero_add]⟩

theorem returnMean (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (a : Trail o q u v w f) (b : Loop o p q u v w N f z)
    (eq : f (i+l)%d=f i%d) :
    l*r=(r+t)*total z 0 l ∧ d ∣ span (u+w) (v+w) l (total z 0 l) := by
  have all := repeatAt s c.div a eq
  have per : Period z 0 l := by
    intro j _
    apply red_unique s b
    rw [← Nat.mod_mod_of_dvd _ c.div,← Nat.mod_mod_of_dvd (f j) c.div,all]
  have m : l*total z 0 N=N*total z 0 l := by
    have h := avg b.per l
    have y := constSum (f:=fun j => total z j l) (n:=0) (k:=N) (a:=total z 0 l)
      (fun j _ => by simpa only [Nat.zero_add] using rotate per j)
    exact h.symm.trans y
  constructor
  · apply Nat.eq_of_mul_eq_mul_left b.pos
    rw [Nat.mul_left_comm N l,c.slope s b,← Nat.mul_assoc,m,Nat.mul_assoc,Nat.mul_comm (total z 0 l)]
  have e := all 0
  rw [b.distance,rotate per 1] at e
  have dd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
  rwa [Nat.add_sub_cancel_left] at dd

end Wedge.Circuit
