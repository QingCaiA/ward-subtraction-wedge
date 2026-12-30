import EqualCycles
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

def Distinct (d h : Nat) (A : Nat → Nat) :=
  ∀ i j, i<h → j<h → A i%d=A j%d → i=j

def Many (d h : Nat) (P : Nat → Prop) :=
  ∃ A : Nat → Nat, (∀ i, i<h → P (A i)) ∧ Distinct d h A

variable {P V : Nat → Prop}

theorem Many.map (a : Many d h P) (m : Nat) (e : ∀ i, P i → V (i+m)) : Many d h V := by
  obtain ⟨f,b,g⟩ := a
  exact ⟨fun i => f i+m,fun i l => e _ (b _ l),fun i j l k x => g i j l k (cancelAdd x)⟩

theorem Many.up (a : Many d h P) (dp : 0<d) (j : Nat)
    (pres : ∀ i l, P i → P (i+l*d)) : Many (j*d) (h*j) P := by
  obtain ⟨f,b,g⟩ := a
  let A (i : Nat) := f (i%h)+i/h*d
  have hi {i : Nat} (l : i<h*j) : 0<h ∧ i/h<j := by
    have e : 0<h := by
      by_cases y : h=0
      · rw [y,Nat.zero_mul] at l;omega
      omega
    exact ⟨e,(Nat.div_lt_iff_lt_mul e).mpr (by rwa [Nat.mul_comm])⟩
  refine ⟨A,fun i l => pres _ _ (b (i%h) (Nat.mod_lt _ (hi l).1)),?_⟩
  intro i k l y eq
  have z : A i%d=A k%d := by
    have a : d ∣ j*d := Nat.dvd_mul_left _ _
    rw [← Nat.mod_mod_of_dvd _ a,← Nat.mod_mod_of_dvd (A k) a,eq]
  unfold A at z eq
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right] at z
  have u := g _ _ (Nat.mod_lt _ (hi l).1) (Nat.mod_lt _ (hi y).1) z
  rw [u] at eq
  have v := Nat.eq_of_mul_eq_mul_right dp (cancelPhase (Nat.mul_lt_mul_of_pos_right (hi l).2 dp)
    (Nat.mul_lt_mul_of_pos_right (hi y).2 dp) eq)
  rw [← Nat.div_add_mod' i h,← Nat.div_add_mod' k h,v,u]

theorem selectEach (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (e : Turns u v w d r t K)
    (ok : ∀ f, Trail o q u v w f → ∃ i, P (f i)) : Many d (count r t K) P := by
  classical
  obtain ⟨g,b,l⟩ := (decomposition s c e).1
  let sel (i : Nat) := if v : i<count r t K then Classical.choose (ok _ (b _ v)) else 0
  refine ⟨fun i => g i (sel i),?_,fun i j a y eq => l _ _ _ _ a y eq⟩
  intro i h
  dsimp only
  unfold sel
  rw [dite_eq_left h];exact Classical.choose_spec (ok _ (b _ h))

def RT (o : Nat → Prop) (q u w l i : Nat) :=
  q≤i ∧ Red o u w i ∧ Blue o u w (i+l)
def TR (o : Nat → Prop) (q u w l i : Nat) :=
  q≤i ∧ Blue o u w i ∧ Red o u w (i+l)

theorem crossings (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (e : Turns u v w d r t K) (lo : (r+t)*h<n*r) (hi : n*r<(r+t)*(h+1)) :
    Many d (count r t K) (RT o q u w (span (u+w) (v+w) n h)) ∧
    Many d (count r t K) (TR o q u w (span (u+w) (v+w) n (h+1))) := by
  have m (f) (a : Trail o q u v w f) :
      (∃ i, RT o q u w (span (u+w) (v+w) n h) (f i)) ∧
      (∃ i, TR o q u w (span (u+w) (v+w) n (h+1)) (f i)) := by
    obtain ⟨N,z,b⟩ := loopFrom s a
    have l : N*h<n*total z 0 N := by
      have v := Nat.mul_lt_mul_of_pos_left lo b.pos
      rw [Nat.mul_left_comm N n,c.slope s b,Nat.mul_left_comm N (r+t),
        ← Nat.mul_assoc n,Nat.mul_comm (n*_)] at v
      exact Nat.lt_of_mul_lt_mul_left v
    have y : n*total z 0 N<N*(h+1) := by
      have v := Nat.mul_lt_mul_of_pos_left hi b.pos
      rw [Nat.mul_left_comm N n,c.slope s b,Nat.mul_left_comm N (r+t),
        ← Nat.mul_assoc n,Nat.mul_comm (n*_)] at v
      exact Nat.lt_of_mul_lt_mul_left v
    obtain ⟨⟨i,d1,x1,y1⟩,⟨j,d2,x2,y2⟩⟩ := crosses b.per b.pos b.bit l y
    constructor
    · refine ⟨j,b.late j,((b.color j).resolve_left (by omega)).2,?_⟩
      rw [← d2,← b.distance]
      exact ((b.color (j+n)).resolve_right (by omega)).2
    refine ⟨i,b.late i,((b.color i).resolve_right (by omega)).2,?_⟩
    rw [← d1,← b.distance]
    exact ((b.color (i+n)).resolve_left (by omega)).2
  exact ⟨selectEach s c e (fun f a => (m f a).1),selectEach s c e (fun f a => (m f a).2)⟩

def Encounter (o : Nat → Prop) (q u w l i : Nat) :=
  RT o q u w l i ∨ TR o q u w l i

theorem encounter (s : Only o p q u v w) (dv : p ∣ d)
    (z : Encounter o q u w l i) (x : Nat) : Encounter o q u w l (i+x*d) := by
  have y : (i+x*d)%p=i%p := by
    obtain ⟨k,y⟩ := Nat.dvd_mul_left_of_dvd dv x
    rw [y,Nat.add_mul_mod_self_left]
  have b : q≤i := by rcases z with g|g <;> exact g.1
  have a := same s (by omega) b y
  have h := same s (by omega) (by omega) (plusMod l y)
  unfold Encounter RT TR at *
  rw [a.1,a.2,h.1,h.2]
  grind only

theorem encounterBase (s : Only o p q u v w) (dv : p ∣ d)
    (z : Encounter o q u w l i) : Encounter o q u w (l%d) i := by
  have y : (i+l%d)%p=(i+l)%p := by
    rw [Nat.add_comm i,Nat.add_comm i l]
    exact plusMod i (Nat.mod_mod_of_dvd _ dv)
  have b : q≤i := by rcases z with g|g <;> exact g.1
  have h := same s (by omega) (by omega) y
  unfold Encounter RT TR at *
  rwa [h.1,h.2]

theorem encounterRev (s : Only o p q u v w) (dv : p ∣ d) (dp : 0<d)
    (z : Encounter o q u w l i) : Encounter o q u w (d-l%d) (i+l%d) := by
  have b := encounterBase s dv z
  have a : q≤i := by rcases b with g|g <;> exact g.1
  have y : (i+d)%p=i%p := by obtain ⟨k,h⟩ := dv;rw [h,Nat.add_mul_mod_self_left]
  have x := same s (by omega) a y
  unfold Encounter RT TR at *
  rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ dp)),x.1,x.2]
  grind only

end Wedge.Circuit
