import Port
namespace Wedge.Lift
open Necklace Ledger

def twiceOdd (n : Nat) := if n%2=0 then n else 2*n

theorem cancelPhase {D u : Nat} {k : Int} (pu : 0<u) (h : (D:Int) ∣ k*u) :
    (↑(D/Nat.gcd D u):Int) ∣ k := by
  have p := Nat.gcd_pos_of_pos_right D pu
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  apply (Nat.coprime_div_gcd_div_gcd p).dvd_of_dvd_mul_right
  apply (Nat.mul_dvd_mul_iff_left p).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at h
  exact h

theorem bothParity {N : Nat} {k : Int} (h : (N:Int) ∣ k) (e : k%2=0) :
    (twiceOdd N:Int) ∣ k := by
  unfold twiceOdd
  split
  · exact h
  next y =>
    obtain ⟨j,rfl⟩ := h
    have a : ((N:Int)*j)%2=((N:Int)%2*(j%2))%2 := Int.mul_emod _ _ _
    have b : (N:Int)%2=1 := by omega
    rw [b,Int.one_mul,Int.emod_emod] at a
    obtain ⟨l,g⟩ := Int.dvd_iff_emod_eq_zero.mpr (show j%2=0 by omega)
    subst j
    refine ⟨l,?_⟩
    rw [Int.natCast_mul,Int.mul_left_comm,Int.mul_assoc];rfl

theorem lowPoint (P : Int → Prop) (l : Int) (b : ∀ i, P i → l≤i) (a : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i≤j := by
  obtain ⟨i,x⟩ := a
  suffices ∀ n : Nat, ∀ k : Int, k-l≤n → P k → ∃ i, P i ∧ ∀ j, P j → i≤j from
    this (i-l).toNat i (by omega) x
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k s t
    by_cases e : ∃ j, P j ∧ j<k
    · obtain ⟨j,u,v⟩ := e
      have := b j u
      exact ih (j-l).toNat (by omega) j (by omega) u
    exact ⟨k,t,fun j u => Int.le_of_not_gt (fun v => e ⟨_,u,v⟩)⟩

variable {o : Nat → Prop} {u v w p q n : Nat}

theorem nextJump (a : Triangle o q u v w) (ab : Period o q (u+v))
    (ac : Period o q (u+w)) (l : q+1≤n) (h : Enter o u n) : jump o (n+u+u) := by
  have f (t : Nat) (s : q≤t) : o (t+u) ↔ ¬o (t+u+u) ∧ ¬o t := by
    rw [doubleLocal a ab ac (by omega : q≤t+u),Nat.add_assoc t u v,ab _ s]
  have A := f n (by omega)
  have B := f (n-1) (by omega)
  rw [show n-1+u=n+u-1 by omega,show n+u-1+u=n+u+u-1 by omega] at B
  unfold Enter jump old at *
  grind only

theorem X.shift {i j : Int} {k : Nat} (b : Board o u v w)
    (x : X o u v w i n) (y : X o u v w j (n+k*u)) (e : o (n+k*u)=o n) :
    (↑(D u v w / scale u v w):Int) ∣ j-i-k ∧ (j-i)%2=0 := by
  have d := Int.dvd_sub x.phase y.phase
  rw [Int.natCast_add,Int.natCast_mul] at d
  constructor
  · rw [← common]
    apply cancelPhase b.pu
    rw [Int.sub_mul,Int.sub_mul]
    rwa [show j*(u:Int)-i*u-k*u=(n-i*(u:Int))-(n+↑k*(u:Int)-j*u) by omega]
  have z := x.sign b
  have r := y.sign b
  rw [e] at r
  have := r.symm.trans z
  by_cases t : j%2=0
  · have := this.mp t;omega
  have := mt this.mpr t
  omega

theorem parityTest (s : Stage o p q) (a : Triangle o q u v w)
    (pu : 0<u) (pv : 0<v) (pw : 0<w) (N : Nat) (e : N=D u v w/scale u v w)
    (even : N%2=0) : (p/scale u v w)%2=0 := by
  let g := scale u v w
  let k := p/g
  have u0 : g ∣ u := Nat.gcd_dvd_left _ _
  have z : p ∣ k*u := by
    rw [show k*u=p*(u/g) by
      calc
        _ = k*(g*(u/g)) := congrArg (k * ·) (Nat.mul_div_cancel' u0).symm
        _ = _ := by unfold k g;rw [← Nat.mul_assoc,Nat.div_mul_cancel (blockPeriod s a pu pv pw)]]
    exact Nat.dvd_mul_right _ _
  have r : Period o q (k*u) := by
    obtain ⟨j,t⟩ := z
    rw [t,Nat.mul_comm];exact s.per.mul j
  obtain ⟨m,l,y⟩ : ∃ m, q≤m ∧ o m := by
    by_cases d : o (q+u+v+w)
    · exact ⟨_,by omega,d⟩
    rcases (a.law _).mp d with h|h|h
    · exact ⟨_,by omega,h.2⟩
    · exact ⟨_,by omega,h.2⟩
    · exact ⟨_,by omega,h.2⟩
  obtain ⟨n,t,x,f⟩ := adjacent y (a.law.push _ y)
  have b : Board o u v w := ⟨a.law,pu,pv,pw⟩
  have h : jump o (n+1) := by simp [jump,old,x,f]
  obtain ⟨i,l1⟩ := b.each h
  obtain ⟨j,l2⟩ := b.each (show jump o (n+1+k*u) by rw [jumpPer r _ (by omega)];exact h)
  have ⟨d1,d2⟩ := l1.shift b l2 (r _ (by omega))
  rw [← e] at d1
  have two := Int.dvd_trans (Int.dvd_iff_emod_eq_zero.mpr (show (N:Int)%2=0 by omega)) d1
  change k%2=0
  omega

end Wedge.Lift
