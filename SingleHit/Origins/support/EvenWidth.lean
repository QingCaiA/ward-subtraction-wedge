import GapPlane
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

set_option maxHeartbeats 2200000
variable {W : Nat}

theorem convert {R T : Nat} (hu : b=a+((n+1)*W-2)) (sz : 2≤(n+1)*W)
    (hv : c=b+W)
    (e : T*(a+b)+R*(c+b)=(a+c)*K) :
    (W:Int)*T=(((n:Int)+1)*W-2)*R-((a:Int)+c)*((K:Int)-R-T) := by
  have h : (b:Int)=a+((n+1: Int)*W-2) := by
    have x : (↑(n+1:Nat):Int)=n+1 := by omega
    rw [← x,← Int.natCast_mul]
    omega
  have h1 : (c:Int)=b+W := by omega
  have g := congrArg (fun n : Nat => (n:Int)) e
  simp only [Int.natCast_add,Int.natCast_mul] at g
  clear hu hv sz e
  grind

theorem impossible (h : region a b c) (ex : Exact a b c p q Q)
    (lw : 8≤W) (ew : W%2=0) (ln : 2≤n)
    (a1 : a=(n+1)*W-5) (b1 : b=2*a+3) (c1 : c=b+W)
    (dp : 0<d) (jp : 1<j) (eq : a+c=j*d)
    (tt : Test a b c a c b d j 0) : False := by
  obtain ⟨_,tri,_,_,_,lim⟩ := Ledger.setup h ex
  obtain ⟨y1,y2,y3⟩ := initial tri.law h.1 h.2.1 lim h.2.2.1
  obtain ⟨r,t,K,pr,pt,e,mass,_,⟨x,_,_⟩,_,cycle,win⟩ := tt
  unfold J at x
  rw [Nat.add_comm c b,y2,y1,y3,← Int.natCast_mul] at x
  let R := j*r
  let T := j*t
  have rp : 0<R := Nat.mul_pos (by omega) pr
  have tp : 0<T := Nat.mul_pos (by omega) pt
  have size := Nat.le_mul_of_pos_left W (by omega : 0<n+1)
  have h1 : a+c+12=(3*n+4)*W := by
    have : (3*n+4)*W=3*((n+1)*W)+W := by grind
    omega
  have h2 : ((a:Int)+c)=(3*(n:Int)+4)*W-12 := by
    rw [show 3*(n:Int)+4=↑(3*n+4:Nat) by omega,← Int.natCast_mul]
    omega
  have ew1 : ((n+1)*W)%2=0 := by rw [Nat.mul_mod,ew];simp
  have e1 : T*(a+b)+R*(c+b)=(a+c)*K := by
    unfold R T
    unfold Turns at e
    rw [Nat.mul_assoc,Nat.mul_assoc j r,← Nat.left_distrib,e,eq,Nat.mul_assoc]
  have adr : (R:Int)≤W+3 := by change (↑(j*r):Int)≤_;omega
  have odd : AllOdd a c b := by unfold AllOdd;omega
  obtain ⟨rt,tt0,kt,hg⟩ := cycle odd
  have rr : 2 ∣ R := Nat.dvd_mul_left_of_dvd rt _
  have tr : 2 ∣ T := Nat.dvd_mul_left_of_dvd tt0 _
  have b0 := convert (n:=n) (W:=W) (by omega : b=a+((n+1)*W-2)) (by omega) c1 e1
  obtain ⟨lt,ne⟩ := direction (by omega) (by omega) (by omega) h2 (by omega)
    (by omega) (by omega) adr (by omega) (by omega) (by omega) b0
  rw [← Int.natCast_mul] at lt
  rw [show (n:Int)+1=↑(n+1:Nat) by omega,← Int.natCast_mul] at ne
  exact shortWindow dp jp pr hg a1 (by omega) b1 c1 eq
    (by change n*R<2*T;omega) (by change (n+1)*R≠T;omega) win

/-- Two freely growing parameters. In this region an H-only hit cannot shorten at all. -/
theorem evenWidth (h : region a b c) (ex : Exact a b c p q Q)
    (lw : 8≤W) (ew : W%2=0) (ln : 2≤n)
    (a1 : a=(n+1)*W-5) (b1 : b=2*a+3) (c1 : c=b+W)
    (hit : p ∣ a+c) (x : ¬p ∣ a+b) (y : ¬p ∣ b+c) :
    p=a+c ∧ Exact a b c (a+c) q Q ∧
    ∀ d, a+c=2*d → ∀ i, ¬Period (loss a b c) i d ∧ ¬Period (nim a b c) i d := by
  obtain ⟨j,eq⟩ := hit
  rw [Nat.mul_comm] at eq
  have u : 0<a+c := by have := h.2.1;omega
  have pos : 0<j := by
    by_cases b : j=0
    · rw [b,Nat.zero_mul] at eq;omega
    omega
  have j1 : j=1 := by
    by_cases jy : 1<j
    · have e := forced h ex (.inr (.inl ⟨rfl,rfl,rfl⟩) : Ordered a b c a c b)
        ⟨j,by rwa [Nat.mul_comm p]⟩ x (by rwa [Nat.add_comm]) eq (Nat.dvd_refl p) jy 0
      exact False.elim (impossible h ex lw ew ln a1 b1 c1 ex.1 jy eq e)
    omega
  rw [j1,Nat.one_mul] at eq
  refine ⟨eq.symm,by rwa [eq],?_⟩
  intro d e i
  have l : 0<d := by omega
  have bad : ¬p ∣ d := fun k => by have := Nat.le_of_dvd l k;omega
  exact ⟨fun k => bad (((ex.2 _ _ l).1.mp k).1),fun k => bad (((ex.2 _ _ l).2.mp k).1)⟩

end Wedge.Circuit
