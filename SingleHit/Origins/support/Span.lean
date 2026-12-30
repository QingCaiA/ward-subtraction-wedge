import Signed
namespace Wedge.Lift
open Necklace

def Band (o : Nat → Prop) (u v w t : Nat) (L H : Int) :=
  ∀ n, t≤n → ∀ i, X o u v w i n → L≤i ∧ i≤H

variable {o : Nat → Prop} {u v w p q t : Nat} {L H : Int}

theorem twiceSpec (n : Nat) :
    n ∣ twiceOdd n ∧ twiceOdd n%2=0 ∧ n≤twiceOdd n := by
  unfold twiceOdd
  split
  · exact ⟨Nat.dvd_refl _,by omega,by omega⟩
  exact ⟨Nat.dvd_mul_left _ _,by omega,by omega⟩

theorem shiftPeriod {g V : Nat} (s : Stage o p q) (gu : g ∣ u)
    (gp : g ∣ p) (v1 : p/g ∣ V) : Period o q (V*u) := by
  have e : p/g*u=p*(u/g) := by
    calc
      _ = p/g*(g*(u/g)) := congrArg (p/g * ·) (Nat.mul_div_cancel' gu).symm
      _ = _ := by rw [← Nat.mul_assoc,Nat.div_mul_cancel gp]
  obtain ⟨k,rfl⟩ := v1
  rw [Nat.mul_comm (p/g),Nat.mul_assoc,e,Nat.mul_comm p,← Nat.mul_assoc]
  exact s.per.mul _

theorem addWidth {U V : Nat} {i j : Int} (v1 : 0<V) (h : i≤j)
    (d : (U:Int) ∣ j-i+V) : i+U≤j+V := by
  obtain ⟨r,e⟩ := d
  have p : 1≤r := by
    by_cases y : r≤0
    · have m := Int.mul_le_mul_of_nonneg_left y (show 0≤(U:Int) by omega)
      rw [Int.mul_zero] at m
      omega
    omega
  have m := Int.mul_le_mul_of_nonneg_left p (show 0≤(U:Int) by omega)
  rw [Int.mul_one] at m
  omega

theorem Band.width (z : Band o u v w t L H) (s : Stage o p q) (a : Triangle o q u v w)
    (pu : 0<u) (pv : 0<v) (pw : 0<w)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) :
    let N := D u v w / scale u v w
    let P := p / scale u v w
    L+twiceOdd N+1≤H+twiceOdd P ∧ (N%2=0 → P%2=0) := by
  intro N P
  have even : N%2=0 → P%2=0 := parityTest s a pu pv pw N rfl
  refine ⟨?_,even⟩
  have b : Board o u v w := ⟨a.law,pu,pv,pw⟩
  have gp := blockPeriod s a pu pv pw
  have gu : scale u v w ∣ u := Nat.gcd_dvd_left _ _
  have pp : 0<P := Nat.div_pos (Nat.le_of_dvd s.1 gp) (Nat.pos_of_dvd_of_pos gu pu)
  have P1 := twiceSpec P
  have N1 := twiceSpec N
  have pd : p ∣ D u v w := Nat.dvd_gcd A B
  have pn : P ∣ N := by
    apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans gp pd)).mpr
    unfold P
    rwa [Nat.mul_div_cancel' gp]
  let k := twiceOdd N-twiceOdd P
  have k0 : k%2=0 := by unfold k;omega
  have r := shiftPeriod (V:=k) s gu gp (Nat.dvd_sub (Nat.dvd_trans pn N1.1) P1.1)
  let E (i : Int) := ∃ n, q+1≤n ∧ t≤n ∧ Enter o u n ∧ X o u v w i (n+u)
  have start : ∃ i, E i := by
    obtain ⟨n,l,x⟩ := entry s a pu pv pw A B C
    have g : Enter o u (n+t*p) := by rw [(enterPer s.per u).mul t _ l];exact x
    obtain ⟨i,y⟩ := b.each g.2
    have := Nat.le_mul_of_pos_right t s.1
    exact ⟨i,_,by omega,by omega,g,y⟩
  have base (i : Int) (e : E i) : L≤i := by
    obtain ⟨n,_,l,_,x⟩ := e
    exact (z _ (by omega) i x).1
  obtain ⟨i,hi,minimal⟩ := lowPoint E L base start
  have li := base i hi
  obtain ⟨n,l,g,x,y⟩ := hi
  have x' : Enter o u (n+k*u) := by rw [enterPer r u _ l];exact x
  obtain ⟨j,y'⟩ := b.each x'.2
  have le := minimal j ⟨_,by omega,by omega,x',y'⟩
  have next := nextJump a ((s.2 q _ (by omega : 0<u+v)).mpr ⟨A,Nat.le_refl _⟩)
    ((s.2 q _ (by omega : 0<u+w)).mpr ⟨B,Nat.le_refl _⟩) (by omega) x'
  have hi' := (z _ (by omega) _ (X.step y' (e:=1) (.inl ⟨rfl,rfl⟩) next)).2
  rw [show n+k*u+u=n+u+k*u by omega] at y'
  have ⟨d,h⟩ := y.shift b y' (r _ (by omega))
  have div : (twiceOdd N:Int) ∣ j-i-k := bothParity d (by omega)
  by_cases l1 : twiceOdd N≤twiceOdd P
  · omega
  have e := Int.dvd_add div (Int.dvd_refl _)
  rw [show j-i-(k:Int)+twiceOdd N=j-i+twiceOdd P by unfold k;omega] at e
  have := addWidth (by omega) le e
  omega

theorem half {N P : Nat} (d : P ∣ N) (a : P<N) (b : N%2=0 → P%2=0) :
    2*twiceOdd P≤twiceOdd N := by
  have e : 2*P≤N := by
    have h := Nat.le_of_dvd (show 0<N-P by omega) (Nat.dvd_sub d (Nat.dvd_refl P))
    omega
  unfold twiceOdd
  split <;> split <;> omega

theorem Band.close (z : Band o u v w t L H) (s : Stage o p q) (a : Triangle o q u v w)
    (pu : 0<u) (pv : 0<v) (pw : 0<w)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w)
    (small : 2*(H-L)≤(twiceOdd (D u v w / scale u v w):Int)) : p=D u v w := by
  have ⟨e,f⟩ := z.width s a pu pv pw A B C
  have gp := blockPeriod s a pu pv pw
  have d : p ∣ D u v w := Nat.dvd_gcd A B
  let g := scale u v w
  let N := D u v w/g
  let P := p/g
  have pd : P ∣ N := by
    apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans gp d)).mpr
    unfold P g
    rwa [Nat.mul_div_cancel' gp]
  have pos : 0<N := Nat.div_pos
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_trans gp d))
    (Nat.pos_of_dvd_of_pos gp s.1)
  have eq : P=N := by
    have := Nat.le_of_dvd pos pd
    by_cases l : P<N
    · have := half pd l f
      change L+twiceOdd N+1≤H+twiceOdd P at e
      change 2*(H-L)≤(twiceOdd N:Int) at small
      omega
    omega
  have j := congrArg (· * g) eq
  unfold P N g at j
  rwa [Nat.div_mul_cancel gp,Nat.div_mul_cancel (Nat.dvd_trans gp d)] at j

end Wedge.Lift
