import Decompose
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

def Size (o : Nat → Prop) (q u v w d h : Nat) :=
  ∃ g, Fleet o q u v w d h g

theorem fleetMax (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (hp : 0<N) (eq : r+t=h*N)
    (least : ∀ f, Trail o q u v w f → ∀ j l, f (j+l)%d=f j%d → N ∣ l)
    (fam : Size o q u v w d k) : k≤h := by
  classical
  obtain ⟨g,B,G⟩ := fam
  obtain ⟨e,_,_,all⟩ := enum (Dot o u w) q d
  rw [number s c (Nat.le_refl _)] at all
  have dp := (c.pos s).2.2
  let P (i j : Nat) := j<r+t ∧ e j%d=g (i/N) (i%N)%d
  have sel (i : Nat) (l : i<k*N) : ∃ j, P i j := by
    have z := B (i/N) ((Nat.div_lt_iff_lt_mul hp).mpr l) (i%N)
    let n := g (i/N) (i%N)
    let m := q+(n-q)%d
    have h1 := Nat.mod_lt (n-q) dp
    have eq1 : m%d=n%d := by
      have : q≤n := z.1
      unfold m
      rw [Nat.add_mod_mod,Nat.add_sub_of_le this]
    have t : m%p=n%p := by rw [← Nat.mod_mod_of_dvd _ c.div,← Nat.mod_mod_of_dvd n c.div,eq1]
    have b := same s (show q≤m by unfold m;omega) z.1 t
    have x : Dot o u w m := by rw [Dot,b.1,b.2];exact z.2.1
    obtain ⟨j,u,v⟩ := all m (by unfold m;omega) (by unfold m;omega) x
    exact ⟨j,u,by rw [v];exact eq1⟩
  let C (i : Nat) := if l : i<k*N then Classical.choose (sel i l) else 0
  have ok (i : Nat) (l : i<k*N) : P i (C i) := by
    unfold C
    rw [dite_eq_left l];exact Classical.choose_spec (sel i l)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← eq]
  apply cap (k*N) (r+t) C (fun i l => (ok i l).1)
  intro i j l l1 a
  have e1 := (ok _ l).2.symm
  rw [a,(ok _ l1).2] at e1
  have l2 := (Nat.div_lt_iff_lt_mul hp).mpr l
  have l3 := (Nat.div_lt_iff_lt_mul hp).mpr l1
  have u1 := G _ _ _ _ l2 l3 e1
  rw [← u1] at e1
  have sameIndex (x y : Nat) (lx : x<N) (ly : y<N)
      (eq : g (i/N) x%d=g (i/N) y%d) (le : x≤y) : x=y := by
    have a1 := least _ (B _ l2) x (y-x) (by rw [Nat.add_sub_of_le le,eq])
    by_cases t : x=y
    · exact t
    have := Nat.le_of_dvd (by omega : 0<y-x) a1
    omega
  have v1 : i%N=j%N := by
    rcases Nat.le_total (i%N) (j%N) with d|d
    · exact sameIndex _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) e1 d
    exact (sameIndex _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) e1.symm d).symm
  rw [← Nat.div_add_mod' i N,← Nat.div_add_mod' j N,u1,v1]

/-- The number of disjoint simple cycles and their common first return time.
The ambient modulus d can be any positive multiple of p. -/
theorem decomposition (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (e : Turns u v w d r t K) :
    let C := count r t K
    Size o q u v w d C ∧ (∀ k, Size o q u v w d k → k≤C) ∧
    ∃ R T L, r=C*R ∧ t=C*T ∧ K=C*L ∧ count R T L=1 ∧
      ∀ f, Trail o q u v w f →
        (∀ n l, f (n+l)%d=f n%d ↔ R+T ∣ l) ∧
        total (fun i => color o u w (f i)) 0 (R+T)=R := by
  intro C
  obtain ⟨R,T,L,cp,x,y,z,e1,ck⟩ := splitCount e (c.pos s).1
  have eq : r+t=C*(R+T) := by rw [Nat.left_distrib];unfold C;omega
  have pos : 0<R+T := by
    have := (c.pos s).1
    by_cases h : R=0
    · rw [h,Nat.mul_zero] at x;omega
    omega
  have core (f : Nat → Nat) (a : Trail o q u v w f) :
      (∀ i, f (i+(R+T))%d=f i%d) ∧ (∀ n l, f (n+l)%d=f n%d → R+T ∣ l) ∧
      total (fun i => color o u w (f i)) 0 (R+T)=R := by
    obtain ⟨N,b,H⟩ := loopFrom s a
    obtain ⟨ret,_,val,min1⟩ := clock s c a H e x y z e1 rfl
    have a1 : (fun i => color o u w (f i))=b := by
      funext i
      rcases H.color i with ⟨l,t1⟩|⟨l,t1⟩
      · rw [color,bit,ite_eq_right (fun t => unique s t t1),l]
      rw [color,bit,ite_eq_left t1,l]
    exact ⟨ret,min1,by rwa [a1]⟩
  refine ⟨fleetExists s c pos eq (fun f a => (core f a).1),
    fun _ h => fleetMax s c pos eq (fun f a => (core f a).2.1) h,R,T,L,x,y,z,ck,?_⟩
  intro f a
  obtain ⟨ret,min1,val⟩ := core f a
  refine ⟨fun n l => ⟨min1 n l,?_⟩,val⟩
  rintro ⟨j,rfl⟩
  rw [Nat.mul_comm]
  have per : Period (fun i => f i%d) 0 (R+T) := fun j _ => ret j
  exact per.mul j n (by omega)

end Wedge.Circuit
