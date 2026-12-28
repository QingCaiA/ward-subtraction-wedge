import Interior
namespace Wedge.Lift
open Necklace
variable {o : Nat → Prop} {u v w p q n m s len : Nat} {i j k L H : Int}

theorem Pair.extremes (b : Pair o q u v w) (st : Stage o p q)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) :
    ∃ L H, Live o u v w L ∧ Live o u v w H ∧
      ∀ j, Live o u v w j → L≤j ∧ j≤H := by
  obtain ⟨i,x,e⟩ := b.boundsAll st A B C
  have a (j : Int) (y : Live o u v w j) :
      -(q:Int)-D u v w≤j ∧ j≤q+D u v w := by
    obtain ⟨m,_,z⟩ := y 0
    exact e _ ⟨_,z⟩
  obtain ⟨L,l,g⟩ := lowPoint (Live o u v w) _ (fun j y => (a j y).1) ⟨i,x⟩
  obtain ⟨t,r,h⟩ := lowPoint (fun k => Live o u v w (-k)) (-(q:Int)-D u v w)
    (fun k y => by have := a (-k) y;omega) ⟨-i,by simpa using x⟩
  exact ⟨L,-t,l,r,fun j y => ⟨g _ y,by have := h (-j) (by simpa using y);omega⟩⟩

theorem Solid.inject (g : Solid (Live o u v w)) (b : Pair o q u v w)
    (l : Live o u v w L) (low : ∀ i, Live o u v w i → L≤i)
    (x : Live o u v w i) (y : Live o u v w j)
    (eq : (D u v w:Int) ∣ i*u-j*u) : i=j := by
  have aux (r t : Int) (a : Live o u v w r) (c : Live o u v w t)
      (e : (D u v w:Int) ∣ r*u-t*u) : t≤r := by
    apply Int.le_of_not_gt
    intro m
    have := low _ a
    have far := g _ _ (L-1+(t-r)) l c (by omega) (by omega)
    obtain ⟨n,f,h⟩ := l (q+1)
    obtain ⟨k,j1,j2,j3⟩ := far.occupied b
    have occ : Occupied o q u v w (L-1) := by
      refine ⟨k,j1,j2,?_⟩
      have := Int.dvd_sub j3 e
      rw [Int.add_mul,Int.sub_mul t r,show (k:Int)-((L-1)*u+(t*u-r*u))-(r*u-t*u)=k-(L-1)*(u:Int) by omega] at this
      exact this
    have := low _ ((h.descend b f occ).1.live b (by omega))
    omega
  exact Int.le_antisymm (aux j i y x (by rw [← Int.neg_sub];exact Int.dvd_neg.mpr eq))
    (aux i j x y eq)

theorem Solid.allTail (g : Solid (Live o u v w)) (b : Pair o q u v w)
    (l : Live o u v w L) (low : ∀ i, Live o u v w i → L≤i)
    (ls : q<s) (wide : D u v w≤len) : Slice o u v w s len=Live o u v w := by
  funext i
  apply propext
  constructor
  · rintro ⟨n,a,_,x⟩
    exact x.live b (by omega)
  intro x
  obtain ⟨n,a,t⟩ := x s
  let d := D u v w
  have pd : 0<d := Nat.gcd_pos_of_pos_left _ (by have := b.pu;omega)
  let m := s+(n-s)%d
  have mh : s≤m ∧ m<s+len := by
    have := Nat.mod_lt (n-s) pd
    unfold m d at *
    omega
  have ds : (d:Int) ∣ (n:Int)-m := by
    have := Nat.div_add_mod (n-s) d
    rw [show (n:Int)-m=↑(d*((n-s)/d)) by unfold m;omega]
    exact Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
  have z := t.changed b.toBoard
  rw [periodEq (jumpPer b.per) (by omega) (by omega : q+1≤m) ds] at z
  obtain ⟨j,k⟩ := b.each z
  have e := Int.dvd_sub ds (Int.dvd_sub t.phase k.phase)
  rw [show (n:Int)-m-(n-i*(u:Int)-(m-j*u))=i*u-j*u by omega] at e
  have := g.inject b l low x (k.live b (by omega)) e
  exact ⟨m,mh.1,mh.2,by rwa [this]⟩

theorem meshOne {P : Int → Prop} (h : Solid P) : Mesh 1 P :=
  fun i j x y t => ⟨_,h i j (i+1) x y (by omega) (by omega),by omega,by omega,by omega⟩

theorem Pair.onset (b : Pair o q u v w) (st : Stage o p q)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) (vw : v<w) :
    let P := Live o u v w
    (Solid P ↔ ∃ s len, q<s ∧ max u w≤len ∧ Mesh 3 (Slice o u v w s len)) ∧
    (Solid P ↔ ∀ s len, q<s → D u v w≤len →
        Slice o u v w s len=P ∧ Mesh 1 (Slice o u v w s len)) ∧
    (Solid P ↔ Mesh 3 (Slice o u v w (q+1) (max u w))) := by
  intro P
  have lowD : D u v w≤max u w := by
    have f := Nat.dvd_sub (Nat.gcd_dvd_right (u+v) (u+w)) (Nat.gcd_dvd_left _ _)
    have := Nat.le_of_dvd (by omega : 0<u+w-(u+v)) f
    unfold D;omega
  have all1 (h : Solid P) (t k : Nat) (e : q<t) (f : D u v w≤k) :
      Slice o u v w t k=P ∧ Mesh 1 (Slice o u v w t k) := by
    obtain ⟨l,_,g,_,z⟩ := b.extremes st A B C
    have y := h.allTail b g (fun i x => (z i x).1) e f
    rw [y]
    exact ⟨rfl,meshOne h⟩
  have relax {R : Int → Prop} (a : Mesh 1 R) : Mesh 3 R := by
    intro i j x y l
    obtain ⟨k,h,t,f,z⟩ := a i j x y l
    exact ⟨k,h,t,f,by omega⟩
  have first1 (h : Solid P) := relax (all1 h (q+1) _ (by omega) lowD).2
  refine ⟨⟨fun h => ⟨q+1,max u w,by omega,by omega,first1 h⟩,?_⟩,
    ⟨all1,?_⟩,⟨first1,b.inside (by omega) (by omega)⟩⟩
  · rintro ⟨_,_,l,r,g⟩;exact b.inside l r g
  intro h
  exact b.inside (by omega) (by omega) (relax (h (q+1) _ (by omega) lowD).2)

end Wedge.Lift
