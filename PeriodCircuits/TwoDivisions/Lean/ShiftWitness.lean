import EitherMesh
namespace Wedge.Lift.Merge.Refine

variable {b : Play} {u T n t y : Nat}

def Obstacle (b : Play) (u T n : Nat) :=
  n+b.b≤T ∧ T<n+b.b+b.a ∧ BlockedB b.O b.a b.b b.c n ∧
  (u=b.b → ¬jump b.O (n+b.b+b.b+b.a)) ∧
  (u≠b.b → T<n+b.c ∧ jump b.O (n+b.c) ∧ ¬jump b.O (n+b.c+b.a))

theorem obstructed (f : ¬Exit2 b u T) : ∃ n, Obstacle b u T n := by
  have h := b.hb
  have k := b.hc
  apply Classical.byContradiction
  intro none
  apply f
  intro n l e j x y m
  apply Classical.byContradiction
  intro z
  have na : ¬jump b.O (n+b.b+b.a) := fun v => m ⟨_,.inl rfl,by omega,v⟩
  have nc : ¬jump b.O (n+b.b+b.c) := fun v => m ⟨_,.inr (.inr rfl),by omega,v⟩
  refine none ⟨n,l,e,⟨j,x,y,na,nc,fun v => z (.inl v)⟩,
    fun r v => z (.inr (.inl ⟨r,v⟩)),?_⟩
  intro r
  have g := fun d => z (.inr (.inr ⟨r,d⟩))
  grind only

def Duo (b : Play) (n t y : Nat) :=
  (t=n ∧ y+1=n+b.b) ∨ (t+1=n ∧ y=n+b.b)

def Twin (b : Play) (u T n t y : Nat) :=
  Duo b n t y ∧ b.middle4 t ∧ b.O y ∧ b.O (y+(b.b+b.c-b.a)) ∧
  (u=b.b → b.middle3 y) ∧ (u≠b.b → T<n+b.c ∧ ¬b.O (t+(b.a+b.c)))

theorem pairLoss {o : Nat → Prop} {j : Nat} (l : 0<j) (x : jump o j) :
    o j ↔ ¬o (j-1) := by
  unfold jump old at x
  rw [and_iff_right l] at x
  grind only

theorem sameLoss {o : Nat → Prop} {j : Nat} (l : 0<j) (x : ¬jump o j) :
    o j = o (j-1) := by
  unfold jump old at x
  rw [and_iff_right l] at x
  exact Classical.byContradiction x

theorem twin (z : b.Zone) (v : Obstacle b u T n) : ∃ t y, Twin b u T n t y := by
  have := b.ha
  have := b.hb
  have := b.hc
  have := narrowGeom b z
  obtain ⟨_,_,⟨j,j1,j2,na,nc,nd⟩,ex,ey⟩ := v
  obtain ⟨t,y,g,f,h,k⟩ : ∃ t y, Duo b n t y ∧ b.O t ∧ b.O y ∧ b.O (t+2*b.b) := by
    have c := pairLoss (by omega) j1
    have d := pairLoss (by omega) j2
    by_cases o : b.O n
    · have x := b.lawO.rot.push _ o
      have h : b.O (n+b.b-1) := Classical.byContradiction (fun w => x (c.mpr w))
      refine ⟨n,n+b.b-1,.inl ⟨rfl,by omega⟩,o,h,?_⟩
      rw [show n+2*b.b=n+b.b+b.b by omega,d,show n+b.b+b.b-1=n+b.b-1+b.b by omega]
      exact b.lawO.rot.push _ h
    have l : 0<n := by
      apply Nat.pos_of_ne_zero
      intro e
      apply j
      exact propext (iff_of_false o (by unfold old;omega))
    have a : b.O (n-1) := Classical.byContradiction (fun w => o ((pairLoss l j).mpr w))
    have d1 : b.O (n+b.b) := c.mpr (by rw [show n+b.b-1=n-1+b.b by omega];exact b.lawO.rot.push _ a)
    have d2 := b.lawO.rot.push _ d1
    refine ⟨n-1,n+b.b,.inr ⟨by omega,rfl⟩,a,d1,?_⟩
    rw [show n-1+2*b.b=n+b.b+b.b-1 by omega]
    exact Classical.byContradiction fun w => d2 (d.mpr w)
  have exchange (d : Nat) (off : ¬jump b.O (n+b.b+d)) : b.O (t+b.b+d)=b.O (y+d) := by
    have a := sameLoss (by omega) off
    rcases g with ⟨e,r⟩|⟨e,r⟩
    · rwa [e,show y+d=n+b.b+d-1 by omega]
    rw [r,show t+b.b+d=n+b.b+d-1 by omega,a]
  have right (i : Nat) (a : b.O i) (no : ¬b.O (i+b.b+b.a)) : b.O (i+(b.a+b.b-b.c)) := by
    have g1 := b.lawO.swap.splitPair i a
    rw [Nat.add_assoc,g1] at no
    have g2 := Classical.byContradiction no
    rw [show i+(b.b+b.a)-b.c=i+(b.a+b.b-b.c) by omega] at g2
    exact g2.2
  have left (i : Nat) (a : b.O i) (no : ¬b.O (i+b.b+b.c)) : b.O (i+(b.b+b.c-b.a)) := by
    have g1 := b.lawO.rot.splitPair i a
    rw [Nat.add_assoc,g1] at no
    have g2 := Classical.byContradiction no
    rw [show i+(b.b+b.c)-b.a=i+(b.b+b.c-b.a) by omega] at g2
    exact g2.2
  have vt := left t f (by rw [exchange _ nc];exact b.lawO.rot.rot.push _ h)
  have ut := right t f (by rw [exchange _ na];exact b.lawO.push _ h)
  have vy := left y h (by rw [Nat.add_assoc,← exchange _ (by rwa [← Nat.add_assoc]),
    show t+b.b+(b.b+b.c)=t+2*b.b+b.c by omega];exact b.lawO.rot.rot.push _ k)
  refine ⟨t,y,g,⟨⟨f,ut,vt⟩,k⟩,h,vy,fun a => ⟨h,right y h ?_,vy⟩,?_⟩
  · rw [Nat.add_assoc,← exchange _ (by rw [← Nat.add_assoc];exact ex a),
      show t+b.b+(b.b+b.a)=t+2*b.b+b.a by omega]
    exact b.lawO.push _ k
  intro neq
  obtain ⟨r,x,y0⟩ := ey neq
  refine ⟨r,?_⟩
  have w1 := pairLoss (by omega) x
  have a1 := sameLoss (by omega) y0
  have k1 := b.lawO.rot.rot.push _ f
  rcases g with ⟨a,_⟩|⟨a,_⟩
  · rw [a] at k1
    have o : b.O (n+b.c-1) := Classical.byContradiction (fun u1 => k1 (w1.mpr u1))
    rw [show t+(b.a+b.c)=n+b.c+b.a by omega,a1,show n+b.c+b.a-1=n+b.c-1+b.a by omega]
    exact b.lawO.push _ o
  have o := w1.mpr (by rwa [show n+b.c-1=t+b.c by omega])
  rw [show t+(b.a+b.c)=n+b.c+b.a-1 by omega,← a1]
  exact b.lawO.push _ o

end Wedge.Lift.Merge.Refine
