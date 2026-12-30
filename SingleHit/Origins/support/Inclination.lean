import Strands
namespace Wedge.Strands
open Single Walk Ledger Tiling
variable {o : Nat → Prop} {p q u v w i N : Nat} {f z : Nat → Nat}

theorem slideCost (s : Only o p q u v w) (h : Loop o p q u v w N f z) :
    Period (cost o u v w f z N) 0 (scale u v w) := by
  let C := cost o u v w f z N
  have x := h.phase 0
  rw [Nat.zero_add] at x
  have y : q≤f N := h.late _
  have b : q≤f 0 := h.late _
  have cu : Period C 0 u := by
    intro t _
    have e := (translate s h N t).1
    have k : o (f N+t+w) = o (f 0+t+w) :=
      Lift.Merge.tailResidue (q:=q) (s.stage.per.later (by omega)) (by have := s.pw;omega)
        (by have := s.pw;omega) (Lift.Merge.plusMod w (Lift.Merge.plusMod t x))
    unfold occ at e
    rw [k] at e
    unfold C
    omega
  have ce : Period C 0 (u+w) := by
    intro t _
    have e := (translate s h N t).2
    have k := (same s (show q≤f N+t+(v+w) by omega) (show q≤f 0+t+(v+w) by omega)
      (Lift.Merge.plusMod (v+w) (Lift.Merge.plusMod t x))).1
    unfold red at e
    rw [propext k] at e
    unfold C
    omega
  have cs : Period C 0 (u+v) := by
    intro t _
    unfold C cost
    generalize N = k
    induction k with
    | zero => rfl
    | succ k ih =>
      have l := h.late k
      rw [walkAdd,walkAdd,ih]
      simp only [fee,red,blue,Red,Blue]
      rw [show f k+(t+(u+v))+(v+w)=f k+t+(v+w)+(u+v) by omega,s.per _ (by omega),
        Nat.add_right_comm (f k+t+(v+w)) (u+v) (u+w),s.per _ (by omega),
        Nat.add_right_comm (f k+t+(v+w)) (u+v) u,s.per _ (by omega),
        Nat.add_right_comm (f k+t+(v+w)) (u+v) w,s.per _ (by omega)]
  rw [← Necklace.common]
  exact (cs.euclid ce).euclid cu

theorem flat (s : Only o p q u v w) (h : Loop o p q u v w N f z) (t : Nat) :
    cost o u v w f z N t = 0 := by
  let g := scale u v w
  let C := cost o u v w f z N
  have pg := slideCost s h
  have du : g ∣ u := Nat.gcd_dvd_left _ _
  have dv : g ∣ v := Nat.dvd_trans (Nat.gcd_dvd_right u _) (Nat.gcd_dvd_left v w)
  have dw : g ∣ w := Nat.dvd_trans (Nat.gcd_dvd_right u _) (Nat.gcd_dvd_right v w)
  have gp := Nat.pos_of_dvd_of_pos du s.pu
  let b := g-f 0%g
  have db : g ∣ f 0+b := by
    have := Nat.mod_lt (f 0) gp
    rw [show f 0+b=f 0/g*g+g by unfold b;have := Nat.div_add_mod' (f 0) g;omega]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_refl _)
  have dg (n : Nat) : g ∣ f n+b := by
    induction n with
    | zero => exact db
    | succ n ih =>
      rw [h.step,Nat.add_right_comm]
      apply Nat.dvd_add ih
      split
      · exact Nat.dvd_add du dw
      · exact Nat.dvd_add dv dw
  have eq (r : Nat) (lo : r<g) : C (b+r) = C b := by
    unfold C cost
    generalize N = k
    induction k with
    | zero => rfl
    | succ k ih =>
      have m := blockLaw s.tri.law s.pu s.pv s.pw du dv dw
      have a := Nat.dvd_add (dg k) (Nat.dvd_add dv dw)
      rw [walkAdd,walkAdd,ih]
      simp only [fee,red,blue,Red,Blue]
      rw [show f k+(b+r)+(v+w)=f k+b+(v+w)+r by omega,m _ a _ lo,
        Nat.add_right_comm (f k+b+(v+w)) r (u+w),m _ (Nat.dvd_add a (Nat.dvd_add du dw)) _ lo,
        Nat.add_right_comm (f k+b+(v+w)) r u,m _ (Nat.dvd_add a du) _ lo,
        Nat.add_right_comm (f k+b+(v+w)) r w,m _ (Nat.dvd_add a dw) _ lo]
  have all (n : Nat) : C n=C b := by
    let l := n+b*g-b
    have l1 := Nat.mul_le_mul_left b gp
    have e : b+l=n+b*g := by unfold l;omega
    have k : C (b+l)=C (b+l%g) := by
      have a : C (b+l%g+l/g*g)=C (b+l%g) := pg.mul (l/g) (b+l%g) (by omega)
      rwa [Nat.add_assoc,Nat.mul_comm (l/g),Nat.mod_add_div] at a
    rw [e,show C (n+b*g)=C n from pg.mul b n (by omega)] at k
    exact k.trans (eq _ (Nat.mod_lt l gp))
  exact (all t).trans ((all 0).symm.trans (zero s h N))

theorem sumPlus (A B : Nat → Int) (n : Nat) :
    walkSum (fun i => A i + B i) n = walkSum A n + walkSum B n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walkAdd,walkAdd,walkAdd,ih];omega

theorem rowRed (s : Only o p q u v w) (l : q≤i) :
    walkSum (fun t => red o u w (i+t)) p = M o p q (u+w) v := by
  have e (n : Nat) : walkSum (fun t => red o u w (i+t)) n = (total (cross o (u+w) v) i n:Int) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [walkAdd,ih,add,Int.natCast_add]
      have a := s.tri.swap.law.rot.splitPair (i+n)
      unfold red Red cross bit
      grind -ring only
  rw [e]
  have a := rotate (markPeriod s.stage s.tri.te) (i-q)
  rw [Nat.add_sub_cancel' l] at a
  rw [a];rfl

theorem rowBlue (s : Only o p q u v w) (l : q≤i) :
    walkSum (fun t => -blue o u w (i+t)) p = -(M o p q (v+w) u:Int) := by
  rw [← rowRed s.swap (show q≤i+u by omega)]
  generalize p = k
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [walkAdd,walkAdd,ih,swapColor s (by omega),Nat.add_right_comm i n u]
    omega

theorem averageCost (s : Only o p q u v w) (h : Loop o p q u v w N f z) (n : Nat) :
    walkSum (cost o u v w f z n) p =
    (n:Int)*M o p q (u+w) v - (total z 1 n:Int)*((M o p q (u+w) v:Int)+M o p q (v+w) u) := by
  induction n with
  | zero =>
    change walkSum (fun _ => 0) p = 0*_- (0:Int)*_
    have g (k : Nat) : walkSum (fun _ => 0) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [walkAdd,ih];rfl
    rw [g];omega
  | succ n ih =>
    let L := f n+(v+w)
    have l : q≤L := by unfold L;have := h.late n;omega
    have e : cost o u v w f z (n+1) = fun t =>
        cost o u v w f z n t + fee o u v w (f n+t) (z (n+1)) := rfl
    rw [e,sumPlus,ih,add,Nat.add_comm 1 n,Int.natCast_add,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.add_mul]
    rcases h.color (n+1) with a|a
    · have g : (fun t => fee o u v w (f n+t) (z (n+1))) =
          fun t => red o u w (L+t) := by
        funext t
        rw [fee,ite_eq_left a.1,Nat.add_right_comm]
      rw [g,rowRed s l,a.1,Int.natCast_zero,Int.zero_mul,Int.one_mul]
      omega
    have g : (fun t => fee o u v w (f n+t) (z (n+1))) =
          fun t => -blue o u w (L+t) := by
      funext t
      rw [fee,ite_eq_right (by omega),Nat.add_right_comm]
    rw [g,rowBlue s l,a.1,Int.natCast_one,Int.one_mul,Int.one_mul]
    omega

/-- Every closed marked walk has the global red fraction, including nonprimitive inputs. -/
theorem commonSlope (s : Only o p q u v w) (h : Loop o p q u v w N f z) :
    N*M o p q (u+w) v = total z 0 N * (M o p q (u+w) v + M o p q (v+w) u) := by
  have l (k : Nat) : walkSum (cost o u v w f z N) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [walkAdd,ih,flat s h];rfl
  have e := averageCost s h N
  have t := rotate h.per 1
  rw [Nat.zero_add] at t
  rw [l,t,← Int.natCast_add,← Int.natCast_mul,← Int.natCast_mul] at e
  omega
end Wedge.Strands
