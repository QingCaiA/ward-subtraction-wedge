import Quotas
namespace Wedge.PrefixCost
open Ledger

/-- A feasibility test from three integers in one prefix window.
The order is S=u+v, E=u+w, F=v+w. The occupation counts are in a d-window. -/
def Fits (u v w d : Nat) (s e f : Int) :=
  ∃ (z r t : Nat) (X Y W : Int),
    0<r ∧ 0<t ∧ 2*z+r≤d ∧ 2*z+t≤d ∧
    (d:Int)*X=((u:Int)+v)*z ∧
    (d:Int)*Y+(v:Int)*r=((u:Int)+w)*z ∧
    (d:Int)*W+(u:Int)*t=((v:Int)+w)*z ∧
    s+e-f≤X+Y-W ∧ s+f-e≤X+W-Y ∧ e+f-s≤Y+W-X

def Test (o : Nat → Prop) (u v w d n : Nat) :=
  Fits u v w d (I o (u+v) w n) (I o (u+w) v n) (I o (v+w) u n)

variable {o : Nat → Prop} {p q u v w d n : Nat}

theorem bound (s : Stage o p q) (a : Triangle o q u v w) (n : Nat) :
    J o u v w n ≤ J o u v w q := by
  have now : J o u v w (n+q) = J o u v w q := by
    unfold J
    rw [terminal s a.rot.rot (Nat.le_add_left q n),terminal s a.swap (Nat.le_add_left q n),
      terminal s a (Nat.le_add_left q n)]
  rw [← now]
  exact mono a.law (Nat.le_add_right n q)

theorem single (s : Stage o p q) (a : Triangle o q u v w)
    (pu : 0<u) (pv : 0<v)
    (hit : p ∣ u+v) (le : ¬p ∣ u+w) (ri : ¬p ∣ v+w)
    (pos : 0<d) (dv : p ∣ d) (n : Nat) : Test o u v w d n := by
  have b := bound s a n
  have c := bound s a.swap n
  have h := bound s a.rot.rot n
  unfold J at b c h
  rw [Nat.add_comm v u] at c
  rw [Nat.add_comm w u,Nat.add_comm w v] at h
  have e1 := average s a.rot.rot
  have e2 := average s a.swap
  have e3 := average s a
  have y := (noMarks s a.rot.rot pu).mpr hit
  rw [y,Int.natCast_zero,Int.mul_zero,Int.add_zero] at e1
  have r : 0<M o p q (u+w) v := Nat.pos_of_ne_zero (mt (noMarks s a.swap pu).mp le)
  have t : 0<M o p q (v+w) u := Nat.pos_of_ne_zero (mt (noMarks s a pv).mp ri)
  obtain ⟨k,eq⟩ := dv
  have kp : 0<k := by
    by_cases m : k=0
    · rw [m,Nat.mul_zero] at eq;omega
    omega
  rw [Nat.mul_comm] at eq
  refine ⟨k*Z o p q,k*M o p q (u+w) v,k*M o p q (v+w) u,
    I o (u+v) w q,I o (u+w) v q,I o (v+w) u q,Nat.mul_pos kp r,Nat.mul_pos kp t,
    ?_,?_,?_,?_,?_,b,c,h⟩
  · rw [eq, Nat.mul_left_comm 2,← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ (coverMass s a.swap).1
  · rw [eq, Nat.mul_left_comm 2,← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ (coverMass s a).1
  · rw [eq,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,e1,Int.mul_left_comm (↑k:Int)]
  · rw [eq,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm (↑v:Int),
      ← Int.mul_add,e2,Int.mul_left_comm (↑k:Int)]
  rw [eq,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm (↑u:Int),
    ← Int.mul_add,e3,Int.mul_left_comm (↑k:Int)]

theorem ordinary {a b c Q : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (pos : 0<d) (dv : p ∣ d) (n : Nat) :
    let o := loss a b c
    (p ∣ a+b → ¬p ∣ a+c → ¬p ∣ b+c → Test o a b c d n) ∧
    (p ∣ a+c → ¬p ∣ a+b → ¬p ∣ b+c → Test o a c b d n) ∧
    (p ∣ b+c → ¬p ∣ a+b → ¬p ∣ a+c → Test o b c a d n) := by
  obtain ⟨s,t,u,v,w,_⟩ := setup h e
  exact ⟨fun A H B => single s t u (by omega) A H B pos dv n,
    fun H A B => single s t.rot.rot.swap u (by omega) H A (by rwa [Nat.add_comm]) pos dv n,
    fun B A H => single s t.rot (by omega) (by omega) B (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) pos dv n⟩

end Wedge.PrefixCost

namespace Wedge.PrefixCost
set_option maxHeartbeats 2500000

theorem resonance {n d z r L : Int} (pn : 1≤n) (dd : d=27*n+7)
    (pr : 1≤r) (lr : r≤8) (lo : 18*n+1≤2*z) (hi : 2*z+r≤d)
    (e : d*L=27*z+11*r) : L=11 ∧ r=7 ∧ z=11*n := by
  have a : 9≤L := by
    apply Int.le_of_not_gt
    intro k
    have := Int.mul_le_mul_of_nonneg_left (show L≤8 by omega) (show 0≤d by omega)
    omega
  have b : L≤13 := by
    apply Int.le_of_not_gt
    intro k
    have := Int.mul_le_mul_of_nonneg_left (show 14≤L by omega) (show 0≤d by omega)
    omega
  have v : 27*(n*L)+7*L=27*z+11*r := by rw [← e,dd];grind
  have u : L=11 ∧ r=7 := by
    have m : r=8*L+27*(5*(n*L-z)+L-2*r) := by omega
    rcases (show L=9 ∨ L=10 ∨ L=11 ∨ L=12 ∨ L=13 by omega) with h|h|h|h|h <;> omega
  rw [u.1,u.2] at e
  omega

theorem checkD {n d z r t X Y Z : Int} (pn : 1≤n) (dd : d=27*n+7)
    (pr : 1≤r) (hr : 2*z+r≤d) (ht : 2*z+t≤d)
    (e1 : d*X=(54*n+14)*z) (e2 : d*Y+(36*n+13)*r=(54*n+5)*z)
    (e3 : d*Z+(18*n+1)*t=(72*n+17)*z)
    (m : 18*n+1≤X) (u : 18*n-10≤X+Y-Z) : False := by
  have pd : 0<d := by omega
  have hx : X=2*z := by
    apply Int.eq_of_mul_eq_mul_left (by omega : d≠0)
    rw [e1,dd];grind
  have cost : (36*n+13)*r+(18*n+1)*(d-2*z-t)≤11*d := by
    have v := Int.mul_le_mul_of_nonneg_left u (show 0≤d by omega)
    have k : d*(X+Y-Z)=(18*n+1)*(2*z+t)-(36*n+13)*r := by
      rw [Int.mul_sub,Int.mul_add,e1,
        show d*Y=(54*n+5)*z-(36*n+13)*r by omega,
        show d*Z=(72*n+17)*z-(18*n+1)*t by omega]
      grind
    rw [k] at v
    have r1 : (18*n+1)*(d-2*z-t) = d*(18*n-10)+11*d-(18*n+1)*(2*z+t) := by grind
    omega
  have lr : r≤8 := by
    apply Int.le_of_not_gt
    intro f
    have a := Int.mul_nonneg (show 0≤18*n+1 by omega) (show 0≤d-2*z-t by omega)
    have b := Int.mul_le_mul_of_nonneg_left (show 9≤r by omega) (show 0≤36*n+13 by omega)
    omega
  have w : d*(6*z-3*Y-4*r)=27*z+11*r := by
    rw [dd]
    rw [dd] at e2
    grind
  obtain ⟨_,a,b⟩ := resonance pn dd pr lr (by omega) hr w
  rw [a,b] at cost
  have m1 : 5*n+5≤t := by
    apply Int.le_of_not_gt
    intro i
    have := Int.mul_le_mul_of_nonneg_left (show 3≤d-2*(11*n)-t by omega) (show 0≤18*n+1 by omega)
    omega
  have e4 : d*(3*(Z-26*n)+2*(t-5*n))=11*(t-5*n) := by
    rw [dd]
    rw [dd,b] at e3
    clear pn dd pr hr ht e1 e2 m u pd hx cost lr w a b m1
    grind
  let e := 3*(Z-26*n)+2*(t-5*n)
  change d*e=_ at e4
  have sm : 0<e ∧ e≤2 := by
    have k : 0<e := Int.pos_of_mul_pos_right (by omega : 0<d*e) (by omega)
    by_cases v : e≤2
    · exact ⟨k,v⟩
    have := Int.mul_le_mul_of_nonneg_left (show 3≤e by omega) (show 0≤d by omega)
    omega
  rcases (show e=1 ∨ e=2 by omega) with h|h <;> rw [h] at e4 <;> omega

theorem nine (n : Nat) (l : 1≤n) {a b c p q Q : Nat}
    (a1 : a=18*n+1) (b1 : b=36*n+4) (c1 : c=36*n+13)
    (h : region a b c) (e : Exact a b c p q Q)
    (hit : p ∣ a+c) (le : ¬p ∣ a+b) (ri : ¬p ∣ b+c) :
    ¬p ∣ 27*n+7 ∧ ¬2 ∣ (a+c)/p ∧
    ∀ k, ¬Period (loss a b c) k (27*n+7) ∧ ¬Period (nim a b c) k (27*n+7) := by
  have d : 0<27*n+7 := by omega
  have z : ¬p ∣ 27*n+7 := by
    intro y
    have v := (ordinary h e d y 0).2.1 hit le ri
    obtain ⟨_,w,_,_,_,_⟩ := Ledger.setup h e
    obtain ⟨r,s,t⟩ := Ledger.initial w.law h.1 h.2.1 (by omega) h.2.2.1
    unfold Test at v
    rw [Nat.add_comm c b,r,s,t] at v
    obtain ⟨Z,R,T,U,V,F,pr,_,g1,g2,h1,h2,h3,h4,h5,h6⟩ := v
    apply checkD (n:=n) (d:=↑(27*n+7:Nat)) (z:=Z) (r:=R) (t:=T)
      (X:=U) (Y:=V) (Z:=F) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rwa [show 54*(n:Int)+14=(a:Int)+c by omega]
    · rwa [show 36*(n:Int)+13=(c:Int) by omega,show 54*(n:Int)+5=(a:Int)+b by omega]
    · rwa [show 18*(n:Int)+1=(a:Int) by omega,show 72*(n:Int)+17=(c:Int)+b by omega]
    · omega
    omega
  refine ⟨z,?_,fun k => ⟨fun u => z (((e.2 k _ d).1).mp u).1,fun u => z (((e.2 k _ d).2).mp u).1⟩⟩
  rintro ⟨r,g⟩
  have v := Nat.div_mul_cancel hit
  rw [g,Nat.mul_assoc] at v
  apply z
  rw [show 27*n+7=r*p by omega]
  exact Nat.dvd_mul_left _ _

theorem nineSize {k a b c p q Q : Nat} (x : 2≤k)
    (a1 : a=9*k+1) (b1 : b=18*k+4) (c1 : c=18*k+13)
    (h : region a b c) (e : Exact a b c p q Q)
    (hit : p ∣ a+c) (le : ¬p ∣ a+b) (ri : ¬p ∣ b+c)
    (cap : (a+c)/p≤3) : p=a+c := by
  have t := Nat.div_mul_cancel hit
  have m : 0<(a+c)/p := Nat.div_pos (Nat.le_of_dvd (by omega) hit) e.1
  rcases (show (a+c)/p=1 ∨ (a+c)/p=2 ∨ (a+c)/p=3 by omega) with d|d|d
  · rw [d,Nat.one_mul] at t;exact t
  · rw [d] at t
    have u : k=2*(k/2) := by omega
    have g := nine (k/2) (by omega) (by omega : a=18*(k/2)+1)
      (by omega : b=36*(k/2)+4) (by omega : c=36*(k/2)+13) h e hit le ri
    exact False.elim (g.1 (by rw [show 27*(k/2)+7=p by omega];exact Nat.dvd_refl _))
  rw [d] at t
  omega

end Wedge.PrefixCost
