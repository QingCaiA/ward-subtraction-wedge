import WardStrip
import WideArithmetic

namespace Wedge.Wide
open Wedge.Road Wedge.Lift Wedge.Stretch
set_option maxHeartbeats 1600000

variable {n k t u v w : Nat}

theorem parameters (hn : 5≤n) (hk : 3≤k) :
    let u := a n k
    let v := b n k
    let w := c n k
    region u v w ∧ v-2*u=X n ∧ w-v=W n ∧
    (v-u)/(w-v)=k ∧ (v-u)%(w-v)=R n ∧
    room u v w=n-2 ∧ narrowRoom u v w=n-2 := by
  intro u v w
  have ex : v-2*u=X n := by unfold v b u;omega
  have ew : w-v=W n := by unfold w c v;omega
  have ww : 0<W n := by unfold W;omega
  have rr : R n<W n := by unfold R W;omega
  have id : v-u=k*W n+R n := (identities n k).1
  have eq : (v-u)/(w-v)=k := by
    rw [id,ew,Nat.add_comm,Nat.add_mul_div_right _ _ ww,Nat.div_eq_of_lt rr,Nat.zero_add]
  have rem : (v-u)%(w-v)=R n := by rw [id,ew,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt rr]
  have tt : room u v w=n-2 := by unfold room;rw [ew,ex];unfold W X;omega
  refine ⟨?_,ex,ew,eq,rem,tt,?_⟩
  · unfold region
    rw [eq,rem,ex,ew]
    unfold W X R at *
    omega
  · unfold narrowRoom
    dsimp only
    rw [rem,ew,ex,tt]
    unfold X R W
    omega

theorem primitive (odd : n%2=1) (k : Nat) : scale (a n k) (b n k) (c n k)=1 := by
  let d := scale (a n k) (b n k) (c n k)
  have h : d ∣ a n k := Nat.gcd_dvd_left _ _
  have r : d ∣ Nat.gcd (b n k) (c n k) := Nat.gcd_dvd_right _ _
  have hb := Nat.dvd_trans r (Nat.gcd_dvd_left _ _)
  have hc := Nat.dvd_trans r (Nat.gcd_dvd_right _ _)
  have y : d ∣ W n := by
    have x := Nat.dvd_sub hc hb
    rwa [show c n k-b n k=W n by unfold c;omega] at x
  have z : d ∣ R n := by
    have u := Nat.dvd_sub hb h
    rw [(identities n k).1] at u
    exact (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd y k)).mp u
  have g := Nat.dvd_gcd y z
  rw [gcdWR odd] at g
  exact Nat.dvd_one.mp g

theorem scaled (h : region u v w) (pos : 0<t) :
    region (t*u) (t*v) (t*w) ∧
    scale (t*u) (t*v) (t*w)=t*scale u v w ∧
    room (t*u) (t*v) (t*w)=t*room u v w ∧
    narrowRoom (t*u) (t*v) (t*w)=t*narrowRoom u v w := by
  have mv (z) : 2*(t*z) = t*(2*z) := by
    rw [← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
  have left : t*v-2*(t*u)=t*(v-2*u) := by rw [mv,Nat.mul_sub]
  have rem : (t*v-t*u)%(t*w-t*v)=t*((v-u)%(w-v)) := by
    rw [← Nat.mul_sub,← Nat.mul_sub,Nat.mul_mod_mul_left]
  have wide : room (t*u) (t*v) (t*w)=t*room u v w := by
    unfold room
    rw [left,mv,← Nat.mul_sub,← Nat.mul_sub]
  refine ⟨?_,by unfold scale;rw [Nat.gcd_mul_left,Nat.gcd_mul_left],wide,?_⟩
  · unfold region
    rw [rem,left,mv,mv,← Nat.mul_sub,← Nat.mul_sub,Nat.mul_div_mul_left _ _ pos]
    exact ⟨Nat.mul_lt_mul_of_pos_left h.1 pos,Nat.mul_lt_mul_of_pos_left h.2.1 pos,
      Nat.mul_lt_mul_of_pos_left h.2.2.1 pos,h.2.2.2.1,Nat.mul_lt_mul_of_pos_left h.2.2.2.2 pos⟩
  have dist (i j : Nat) : min (t*i) (t*j)=t*min i j := by
    by_cases a : i≤j
    · rw [Nat.min_eq_left (Nat.mul_le_mul_left _ a),Nat.min_eq_left a]
    have b : j≤i := by omega
    rw [Nat.min_eq_right (Nat.mul_le_mul_left _ b),Nat.min_eq_right b]
  unfold narrowRoom
  dsimp only
  rw [rem,left,wide,← Nat.mul_sub,← Nat.mul_sub,← Nat.mul_sub,dist,dist,dist]

def Rough (n k : Nat) := ∀ j, PrimeIndex j → j≤n-2 → ¬j ∣ BigSum n k

theorem safeB (clear : Rough n k) (pos : 0<t)
    (g : scale u v w=t) (width : room u v w=t*(n-2)) (sum : v+w=t*BigSum n k) :
    SafeSum u v w (v+w) := by
  rintro d j ⟨prime,eq,_,_,s,_,_,_,_,bd,_⟩
  have small := bd.1
  rw [g,width,Nat.mul_comm j] at small
  rw [g] at s
  obtain ⟨l,rfl⟩ := s
  apply clear j prime (Nat.le_of_mul_le_mul_left small pos)
  have y := sum.symm.trans eq
  rw [← Nat.mul_assoc j,Nat.mul_comm j t,Nat.mul_assoc] at y
  exact ⟨l,Nat.eq_of_mul_eq_mul_left pos y⟩

def Solved (u v w : Nat) :=
  ∃ p q Q, Exact u v w p q Q ∧ p=hitGcd u v w p ∧
    (∀ S, Once u v w p S → p=S) ∧
    (∀ s d, 0<d →
      (Period (loss u v w) s d ↔ hitGcd u v w p ∣ d ∧ q≤s) ∧
      (Period (nim u v w) s d ↔ hitGcd u v w p ∣ d ∧ Q≤s))

theorem mixedCriterion (h : region u v w)
    (large : 2*room u v w≤Nat.gcd (u+v) (w-v)) (safe : SafeSum u v w (v+w)) :
    Solved u v w := by
  have e := (finiteClassification u v w h).1
  let p := (encode u v w h).play.scanP
  have one (S) (z : Once u v w p S) : p=S := by
    by_cases f : S=u+v ∨ S=u+w
    · exact onLargeGcd h e z f large
    have eq : S=v+w := by unfold Once at z;omega
    exact byPrime h e z (eq.symm ▸ safe)
  have answer : p=hitGcd u v w p := by
    by_cases mult : Multiple u v w p
    · exact (wardOn h e (.inr (.inl mult))).1
    obtain ⟨S,z⟩ := onceOf h e mult
    have eq := one S z
    have l : p=u+v ∨ p=u+w ∨ p=v+w := by unfold Once at z;omega
    exact (named h e l).2.2.2.1
  refine ⟨_,_,_,e,answer,one,?_⟩
  rw [← answer]
  exact e.2

theorem atScale (hn : 5≤n) (odd : n%2=1) (hk : 3≤k)
    (clear : Rough n k) (pos : 0<t) :
    let u := t*a n k
    let v := t*b n k
    let w := t*c n k
    region u v w ∧ scale u v w=t ∧ room u v w=t*(n-2) ∧
      narrowRoom u v w=t*(n-2) ∧ (v+w)/scale u v w=BigSum n k ∧
      2*room u v w≤Nat.gcd (u+v) (w-v) ∧ SafeSum u v w (v+w) ∧ Solved u v w := by
  intro u v w
  obtain ⟨reg,_,ew,_,_,w₀,d₀⟩ := parameters hn hk
  obtain ⟨hr,g,wide,nar⟩ := scaled reg pos
  rw [primitive odd,Nat.mul_one] at g
  rw [w₀] at wide
  rw [d₀] at nar
  have sum : v+w=t*BigSum n k := by unfold v w;rw [← Nat.mul_add,(identities n k).2.2]
  have large : 2*room u v w≤Nat.gcd (u+v) (w-v) := by
    have h : Nat.gcd (a n k+b n k) (c n k-b n k)=W n := by
      rw [ew,(identities n k).2.1,Nat.gcd_mul_left_left]
    unfold u v w
    rw [wide,← Nat.mul_add,← Nat.mul_sub,Nat.gcd_mul_left,h,← Nat.mul_assoc,
      Nat.mul_comm 2 t,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold W;omega)
  have ok := safeB clear pos g wide sum
  exact ⟨hr,g,wide,nar,by rw [sum,show scale u v w=t from g,Nat.mul_div_cancel_left _ pos],
    large,ok,mixedCriterion hr large ok⟩

theorem unbounded (hn : 5≤n) (odd : n%2=1) (L : Nat) :
    ∃ k, 3≤k ∧ L≤k ∧ Rough n k ∧
      ∀ t, 0<t →
      let u := t*a n k
      let v := t*b n k
      let w := t*c n k
      region u v w ∧ scale u v w=t ∧ room u v w=t*(n-2) ∧
      narrowRoom u v w=t*(n-2) ∧ (v+w)/scale u v w=BigSum n k ∧ Solved u v w := by
  obtain ⟨k,h,large,ok⟩ := existence odd L
  have rough : Rough n k := fun j p => ok j p.1
  refine ⟨k,h,large,rough,?_⟩
  intro t pos
  obtain ⟨r,g,y,d,e,_,_,q⟩ := atScale hn odd h rough pos
  exact ⟨r,g,y,d,e,q⟩

end Wedge.Wide
