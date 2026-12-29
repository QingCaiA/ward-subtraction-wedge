import GapFill
namespace Wedge.Lift
open Necklace

variable {o : Nat → Prop} {u v w p q s len n : Nat} {i j : Int}

theorem Pair.through (b : Pair o q u v w) (l : q<s) (size : max u w≤len)
    (x : X o u v w i n) (k : s≤n) :
    ∃ j, Slice o u v w s len j ∧ ∀ z, (i≤z ∧ z≤j) ∨ (j≤z ∧ z≤i) → Live o u v w z := by
  induction x with
  | root => omega
  | @step m d a e y h g ih =>
    have t := X.step y h g
    have z := t.live b (by omega)
    by_cases r : s≤m
    · obtain ⟨j,v1,v2⟩ := ih r
      refine ⟨j,v1,?_⟩
      intro f hf
      by_cases eq : f=a+e
      · rwa [eq]
      exact v2 f (by unfold Edge at h;omega)
    have := b.vw
    refine ⟨a+e,⟨_,k,by unfold Edge at h;omega,t⟩,?_⟩
    intro f hf
    rwa [show f=a+e by omega]

theorem Pair.inside (b : Pair o q u v w) (l : q<s) (size : max u w≤len)
    (h : Mesh 3 (Slice o u v w s len)) : Solid (Live o u v w) := by
  have f : ∀ j, Slice o u v w s len j → Live o u v w j := by
    rintro j ⟨m,a,_,y⟩
    exact y.live b (by omega)
  have g := h.enclose f (fun _ _ x y => x.stepThree y b)
  intro i j k x y a c
  obtain ⟨n,n1,n2⟩ := x s
  obtain ⟨m,m1,m2⟩ := y s
  obtain ⟨r,r1,r2⟩ := b.through l size n2 n1
  obtain ⟨t,t1,t2⟩ := b.through l size m2 m1
  by_cases e : k≤r
  · exact r2 k (by omega)
  by_cases d : t≤k
  · exact t2 k (by omega)
  exact g r t k r1 t1 (by omega) (by omega)

theorem Solid.unique (h : Solid (Live o u v w)) (b : Pair o q u v w)
    (l : q+1≤n) (y : Enter o u n) (x : X o u v w i (n+u))
    (z : Live o u v w j) : i≤j := by
  apply Int.le_of_not_gt
  intro a
  obtain ⟨m,r,t⟩ := h j i (i-1) z (x.live b (by omega)) (by omega) (by omega) (q+1)
  have := noLeft b.toBoard b.per l y x (k:=i-1) (by simp) t
  omega

theorem Solid.period (h : Solid (Live o u v w)) (b : Pair o q u v w) (st : Stage o p q)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) : p=D u v w := by
  obtain ⟨n,l,y⟩ := entry st b.tri b.pu b.pv b.pw A B C
  have g : Enter o u (n+p) := by rw [enterPer st.per u n l];exact y
  obtain ⟨i,x⟩ := b.each y.2
  obtain ⟨j,z⟩ := b.each g.2
  have eq := Int.le_antisymm (h.unique b l y x (z.live b (by omega)))
    (h.unique b (by omega) g z (x.live b (by omega)))
  subst j
  have d := Int.dvd_sub z.phase x.phase
  rw [show (↑(n+p+u):Int)-i*u-(↑(n+u)-i*u)=p by omega,Int.ofNat_dvd] at d
  exact Nat.dvd_antisymm (Nat.dvd_gcd A B) d

theorem Pair.boundsAll (b : Pair o q u v w) (st : Stage o p q)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) :
    ∃ i, Live o u v w i ∧ ∀ j, Ever o u v w j →
      -(q:Int)-D u v w≤j ∧ j≤q+D u v w := by
  obtain ⟨n,l,y⟩ := entry st b.tri b.pu b.pv b.pw A B C
  obtain ⟨i,x⟩ := b.each y.2
  refine ⟨i,x.live b (by omega),?_⟩
  have d : 0<D u v w := Nat.gcd_pos_of_pos_left _ (by have := b.pu;omega)
  rintro j ⟨m,z⟩
  have block (k : Int) (e : (D u v w:Int) ∣ k-(i-1))
      (r : (0≤k ∧ k≤j) ∨ (j≤k ∧ k≤0)) : -(q:Int)≤k ∧ k≤q := by
    obtain ⟨_,_,a⟩ := z.cross k r
    have := noLeft b.toBoard b.per l y x e a
    have := a.bounds b.toBoard
    omega
  have choose (a : Int) : ∃ k : Int, a≤k ∧ k<a+D u v w ∧ (D u v w:Int) ∣ k-(i-1) := by
    let r := i-1-a
    have e := Int.emod_nonneg r (by omega : (D u v w:Int)≠0)
    have g := Int.emod_lt_of_pos r (by omega : 0<(D u v w:Int))
    refine ⟨a+r%(D u v w:Int),by omega,by omega,?_⟩
    rw [show a+r%(D u v w:Int)-(i-1)= -(r-r%(D u v w:Int)) by unfold r;omega]
    apply Int.dvd_neg.mpr
    rw [Int.emod_def]
    exact ⟨r/(D u v w:Int),by omega⟩
  obtain ⟨r,r1,r2,r3⟩ := choose (q+1)
  obtain ⟨t,t1,t2,t3⟩ := choose (- (q:Int)-D u v w)
  constructor
  · apply Int.le_of_not_gt
    intro c
    have := block t t3 (by omega)
    omega
  apply Int.le_of_not_gt
  intro c
  have := block r r3 (by omega)
  omega

theorem Pair.bottom (b : Pair o q u v w) (st : Stage o p q)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) :
    ∃ i, Bottom o u v w i := by
  obtain ⟨_,_,f⟩ := b.boundsAll st A B C
  exact lowPoint (Ever o u v w) (-(q:Int)-D u v w) (fun j a => (f j a).1) ⟨0,0,.root⟩

theorem Pair.factor (b : Pair o q u v w) (st : Stage o p q)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) :
    Front o q u v w ↔ Keeps o u v w ∧ Solid (Live o u v w) := by
  rw [← b.equivalence.1]
  constructor
  · intro h
    obtain ⟨i,t,_⟩ := b.boundsAll st A B C
    obtain ⟨j,y⟩ := b.bottom st A B C
    have ev {k : Int} (z : Live o u v w k) : Ever o u v w k := by
      obtain ⟨m,_,x⟩ := z 0
      exact ⟨m,x⟩
    refine ⟨⟨_,y,h.down y.1 t (y.2 i (ev t))⟩,?_⟩
    exact fun _ _ _ x z a c => h.down ((ev x).between (ev z) a c) z c
  rintro ⟨⟨i,y,z⟩,h⟩ j g k
  exact h _ _ _ z k (y.2 _ g) (by omega)

end Wedge.Lift
