import CycleMain
namespace Wedge.Residue
open Ledger Single
set_option maxHeartbeats 1200000
variable {o : Nat → Prop} {p q u v w d k r n b j t S : Nat} {g : Nat → Nat}

def lane (g : Nat → Nat) (d k n : Nat) := total (fun i => g (n+i*d)) 0 k

theorem step (g : Nat → Nat) (d k n : Nat) :
    lane g d (k+1) n=lane g d k n+g (n+k*d) := by
  unfold lane;rw [add,Nat.zero_add]

theorem join (g : Nat → Nat) (n i k : Nat) :
    total g n (i+k)=total g n i+total g (n+i) k := by
  induction k with
  | zero => simp [total];rfl
  | succ k ih => rw [← Nat.add_assoc,add,ih,add g (n+i),Nat.add_assoc n i k,Nat.add_assoc]

theorem splitLanes (g : Nat → Nat) (n d k : Nat) :
    total (lane g d k) n d=total g n (k*d) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact (constSum (a:=0) (fun _ _ => rfl)).trans (Nat.mul_zero _)
  | succ k ih =>
    have h (j : Nat) : total (lane g d (k+1)) n j =
        total (lane g d k) n j + total g (n+k*d) j := by
      induction j with
      | zero => rfl
      | succ j ij => rw [add,add (lane g d k),add g,ij,step,Nat.add_right_comm n j];omega
    rw [Nat.succ_mul,join,h,ih]

theorem slideLane (g : Nat → Nat) (n d k : Nat) :
    lane g d k (n+d)+g n=lane g d k n+g (n+k*d) := by
  induction k with
  | zero => simp [lane,total];rfl
  | succ k ih =>
    rw [step,step,Nat.succ_mul,show n+d+k*d=n+(k*d+d) by omega];omega

theorem lanePeriod (h : Period g q p) (d k : Nat) : Period (lane g d k) q p := by
  intro n l
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [step,step,ih,Nat.add_right_comm n p,h _ (by omega)]

theorem laneCycle (h : Period g q (k*d)) : Period (lane g d k) q d := by
  intro n l
  have s := slideLane g n d k
  rw [h _ l] at s;omega

theorem laneMultiple (h : Period g q (b*d)) (c : Nat) (l : q≤n) :
    lane g d (c*b) n=c*lane g d b n := by
  induction c with
  | zero => rw [Nat.zero_mul,Nat.zero_mul];rfl
  | succ c ih =>
    have a (i : Nat) : lane g d (c*b+i) n=lane g d (c*b) n+lane g d i n := by
      induction i with
      | zero => rw [Nat.add_zero];exact (Nat.add_zero _).symm
      | succ i iy =>
        rw [← Nat.add_assoc,step,iy,step,Nat.add_mul,Nat.mul_assoc,
            show n+(c*(b*d)+i*d)=n+i*d+c*(b*d) by omega,h.mul c _ (by omega),Nat.add_assoc]
    rw [Nat.succ_mul,a,ih,Nat.succ_mul]

theorem laneLe (h : Period o q (k*d)) (a : MoveLaw o w u v) (e : w=r*d) (l : q≤n) :
    2*lane (F o) d k n≤k := by
  have p1 : Period (F o) q (k*d) := by intro i z;unfold F;rw [h _ z]
  have eq := (laneCycle p1).mul r n l
  rw [← e] at eq
  have aux (i : Nat) : lane (F o) d i n + lane (F o) d i (n+w)≤i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [step,step,Nat.add_right_comm n w]
      have z : F o (n+i*d)+F o (n+i*d+w)≤1 := by
        have t := a.push (n+i*d)
        unfold F bit
        grind -ring only
      omega
  have := aux k;omega

/-- Read the ordinary prefix on an arithmetic progression. -/
noncomputable def stock (o : Nat → Prop) (S w d k r n : Nat) :=
  lane (F o) d k n - lane (cross o S w) d r n

theorem stockEq (h : r≤k) :
    stock o S w d k r n + lane (cross o S w) d r n=lane (F o) d k n := by
  have a (i : Nat) : lane (cross o S w) d i n≤lane (F o) d i n := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [step,step]
      apply Nat.add_le_add ih
      unfold cross F bit;grind -ring only
  have b : lane (F o) d r n≤lane (F o) d k n := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [step];omega
  exact Nat.sub_add_cancel (Nat.le_trans (a _) b)

theorem partition (h : r≤k) (e : S=k*d) (b : w=r*d) (n : Nat) :
    (total (stock o S w d k r) n d:Int)=I o S w n := by
  have eq (i : Nat) : total (stock o S w d k r) n i + total (lane (cross o S w) d r) n i =
      total (lane (F o) d k) n i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [add,add (lane (cross o S w) d r),add (lane (F o) d k)]
      have z := stockEq (o:=o) (S:=S) (w:=w) (n:=n+i) (d:=d) h
      omega
  have y := eq d
  rw [splitLanes,splitLanes,← e,← b] at y
  unfold I;omega

theorem flow (a : MoveLaw o u v w) (h : r≤k) (e : u+v=k*d) (b : w=r*d) (n : Nat) :
    stock o (u+v) w d k r (n+d)=stock o (u+v) w d k r n+defect o (u+v) w n := by
  have x := stockEq (o:=o) (S:=u+v) (w:=w) (n:=n) (d:=d) h
  have y := stockEq (o:=o) (S:=u+v) (w:=w) (n:=n+d) (d:=d) h
  have z := slideLane (F o) n d k
  have t := slideLane (cross o (u+v) w) n d r
  rw [← e] at z
  rw [← b] at t
  have v1 := a.step n
  change F o (n+(u+v))+_ = F o n+_+_ at v1
  omega

end Wedge.Residue

