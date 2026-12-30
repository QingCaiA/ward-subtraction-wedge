import FullZone
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

set_option maxHeartbeats 1200000
variable {x W : Nat}

theorem boundB (_a1 : b=2*a+x) (a2 : c=b+W) (hw : 2*W<a)
    (dp : 0<d) (jp : 2≤j) (eq : b+c=j*d) (hi : K≤W+x)
    (e : Turns b c a d r t K) : r+t≤W+x := by
  have hd : d≤b+a := by
    have := Nat.mul_le_mul_right d jp
    omega
  have le := Nat.mul_le_mul_left t hd
  have lt := Nat.mul_le_mul_left r (by omega : d≤c+a)
  have g : (r+t)*d≤K*d := by
    rw [Nat.right_distrib,Nat.mul_comm K]
    unfold Turns at e
    omega
  exact Nat.le_trans (Nat.le_of_mul_le_mul_right g dp) hi

theorem oddWidth (a1 : b=2*a+x) (a2 : c=b+W)
    (eq : b+c=2*d) (m : r+t≤W+x) (e : Turns b c a d r t K)
    (broad : (3*W+2*x)*(W+x)<b+c) : (r+t)%2=0 := by
  have f : (b+c)*(3*(r+t))+4*W*r=(b+c)*(2*K)+(3*W+2*x)*(r+t) := by
    unfold Turns at e
    grind
  have a1 := Nat.mul_le_mul_left (3*W+2*x) m
  have ub : 4*W*r≤(3*W+2*x)*(r+t)+(3*W+2*x)*(W+x) := by
    have i := Nat.mul_le_mul_left W (show r≤W+x by omega)
    have u : 4*W*r=W*r+3*(W*r) := by grind
    have v : (3*W+2*x)*(r+t)=3*(W*r)+3*(W*t)+2*(x*(r+t)) := by grind
    have z : (3*W+2*x)*(W+x)=3*(W*(W+x))+2*(x*(W+x)) := by grind
    omega
  rcases Nat.lt_trichotomy (3*(r+t)) (2*K) with y|y|y
  · have u := Nat.mul_le_mul_left (b+c) (show 3*(r+t)+1≤2*K by omega)
    rw [Nat.mul_succ] at u
    omega
  · omega
  have u := Nat.mul_le_mul_left (b+c) (show 2*K+1≤3*(r+t) by omega)
  rw [Nat.mul_succ] at u
  omega

theorem excludeB (h : region a b c) (ex : Exact a b c p q Q)
    (hit : p ∣ b+c) (x1 : ¬p ∣ a+b) (y : ¬p ∣ a+c)
    (eq : b+c=2*d) (dv : p ∣ d) (odd : d%2=1)
    (broad : (3*(c-b)+2*(b-2*a))*(c-b+(b-2*a))<b+c) : False := by
  have b1 := h.1
  have b2 := h.2.1
  obtain ⟨_,tri,_,_,_,lim⟩ := Ledger.setup h ex
  obtain ⟨y1,y2,y3⟩ := initial tri.law b1 b2 lim h.2.2.1
  obtain ⟨r,t,K,_,_,e,⟨z,g⟩,_,⟨_,_,k⟩,_⟩ := forced h ex
    (.inr (.inr ⟨rfl,rfl,rfl⟩) : Ordered a b c b c a) hit
    (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) eq dv (by decide) 0
  rw [J,y1,y2,y3] at k
  have a1 : b=2*a+(b-2*a) := by omega
  have a2 : c=b+(c-b) := by omega
  have u := boundB a1 a2 lim (by omega) (by decide) eq (by omega) e
  have := oddWidth a1 a2 eq u e broad
  omega

end Wedge.Circuit
