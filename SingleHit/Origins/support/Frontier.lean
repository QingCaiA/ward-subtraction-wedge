import Immortal
namespace Wedge.Lift
open Necklace
variable {o : Nat → Prop} {u v w q n : Nat} {i : Int}

def Front (o : Nat → Prop) (q u v w : Nat) :=
  ∀ m, m≤q → ∀ j, X o u v w j m →
  ∀ n, q<n → n≤q+max u w → ∀ i, X o u v w i n → j<i →
    ∃ t, q<t ∧ t≤q+D u v w ∧ jump o t ∧ (D u v w:Int) ∣ (t:Int)-j*u

def Direct (o : Nat → Prop) (q u v w : Nat) :=
  ∀ n, q<n → ∀ i, X o u v w i n → Ever o u v w (i-1) →
    X o u v w (i-1) (n+v) ∧ X o u v w (i-1) (n+w)

theorem Occupied.short (y : Occupied o q u v w i) (b : Pair o q u v w) :
    ∃ t, q<t ∧ t≤q+D u v w ∧ jump o t ∧ (D u v w:Int) ∣ (t:Int)-i*u := by
  obtain ⟨n,s,x,e⟩ := y
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n≤q+D u v w
    · exact ⟨n,s,h,x,e⟩
    have d : 0<D u v w := Nat.gcd_pos_of_pos_left _ (by have := b.pu;omega)
    have r := Int.dvd_sub e (Int.dvd_refl _)
    rw [show (n:Int)-i*u-D u v w=↑(n-D u v w)-i*u by omega] at r
    exact ih _ (by omega) (by omega) (by
      rw [← jumpPer b.per _ (by omega : q+1≤n-D u v w),Nat.sub_add_cancel (by omega)];exact x) r

theorem Weak.front (h : Weak o u v w) (b : Pair o q u v w) : Front o q u v w := by
  intro m _ j y n l _ k x z
  exact ((h.down ⟨m,y⟩ (x.live b l) (by omega)).occupied b).short b

theorem Front.below (h : Front o q u v w) (b : Pair o q u v w)
    (x : X o u v w i n) (l : q<n) :
    ∀ j, j<i → Ever o u v w j → Occupied o q u v w j := by
  induction x with
  | root => omega
  | @step m d k e y r g ih =>
    rintro j s ⟨a,z⟩
    by_cases f : q<a
    · exact (z.live b f).occupied b
    by_cases t : q<m
    · by_cases eq : j=k
      · rw [eq];exact (y.live b t).occupied b
      exact ih t j (by unfold Edge at r;omega) ⟨_,z⟩
    have v1 := b.vw
    have hi : m+d≤q+max u w := by unfold Edge at r;omega
    obtain ⟨c,h1,_,h2,h3⟩ := h a (by omega) j z (m+d) l hi (k+e) (X.step y r g) s
    exact ⟨c,h1,h2,h3⟩

theorem Front.direct (h : Front o q u v w) (b : Pair o q u v w) : Direct o q u v w := by
  intro n l j x y
  exact x.descend b l (h.below b x l _ (by omega) y)

theorem Direct.weak (h : Direct o q u v w) : Weak o u v w := by
  intro i y z t
  obtain ⟨n,l,x⟩ := z (q+1+t)
  exact ⟨_,by omega,(h n (by omega) i x y).1⟩

theorem Pair.equivalence (b : Pair o q u v w) :
    (Weak o u v w ↔ Front o q u v w) ∧ (Weak o u v w ↔ Direct o q u v w) := by
  exact ⟨⟨fun h => h.front b,fun h => (h.direct b).weak⟩,
    ⟨fun h => (h.front b).direct b,fun h => h.weak⟩⟩

def Early (o : Nat → Prop) (q u v w : Nat) :=
  ∀ i n, n≤q → X o u v w i n → (∃ j, X o u v w (i-1) j ∧ j+u≤n) →
    ∃ m, X o u v w (i-1) m ∧ n≤m+u ∧ m≤n+w

theorem Pair.window (b : Pair o q u v w) :
    Window o u v w ↔ Early o q u v w ∧ Front o q u v w := by
  constructor
  · exact fun h => ⟨fun i n _ => h i n,h.last.weak.front b⟩
  rintro ⟨g,f⟩ i n x y
  by_cases k : n≤q
  · exact g i n k x y
  obtain ⟨_,z,_⟩ := y
  exact ⟨n+w,(f.direct b n (by omega) i x ⟨_,z⟩).2,by omega,by omega⟩

theorem Pair.exactCut (b : Pair o q u v w) :
    Window o u v w ↔ ∀ i n, n≤q+max u w+(2*q+max u w+1)*v+(u+v) →
      X o u v w i n → (∃ j, X o u v w (i-1) j ∧ j+u≤n) →
      ∃ m, X o u v w (i-1) m ∧ n≤m+u ∧ m≤n+w := by
  refine ⟨fun h i n _ => h i n,?_⟩
  intro h
  rw [b.window]
  refine ⟨fun i n l => h i n (by omega),?_⟩
  intro m hm j y n hn hi k x r
  have zk := x.bounds b.toBoard
  have zj := y.bounds b.toBoard
  have a : ∀ d : Nat, (d:Int)≤k-j → X o u v w (k-d) (n+d*v) := by
    intro d
    induction d with
    | zero => intro _;simpa using x
    | succ d ih =>
      intro l
      have t := ih (by omega)
      have ef : Ever o u v w (k-d-1) :=
        Ever.between ⟨_,y⟩ ⟨_,x⟩ (by omega) (by omega)
      obtain ⟨j1,w1⟩ := ef
      have oc : Occupied o q u v w (k-d-1) := by
        by_cases sy : q<j1
        · exact (w1.live b sy).occupied b
        have w2 := (t.repeatBoth b (by omega)).1
        have dv := Nat.mul_le_mul_right v (show d≤2*q+max u w+1 by omega)
        obtain ⟨j2,y2,s2,_⟩ := h _ _ (by omega) w2 ⟨_,w1,by omega⟩
        exact (y2.live b (by omega)).occupied b
      rw [Nat.succ_mul,← Nat.add_assoc,Int.natCast_succ,show k-(↑d+1)=k-d-1 by omega]
      exact (t.descend b (by omega) oc).1
  have y1 := a (k-j).toNat (by omega)
  rw [show k-↑(k-j).toNat=j by omega] at y1
  exact ((y1.live b (by omega)).occupied b).short b

end Wedge.Lift
