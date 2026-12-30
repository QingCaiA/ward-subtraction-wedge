import ShiftWitness
namespace Wedge.Lift.Merge.Refine

variable {b : Play} {n j p q Q u v w T t y : Nat}

theorem stripe (z : b.Zone) (l : j*(b.a+b.c)+b.a≤y) (h : y<(j+1)*(b.a+b.b))
    (a : b.O y) (d : b.O (y+(b.b+b.c-b.a))) : False := by
  have := b.ha
  have := b.hb
  have := b.hc
  have m := (b.markNat (by omega : b.a≤b.b+b.c) y).mpr
    ⟨a,by rwa [show y+(b.b+b.c)-b.a=y+(b.b+b.c-b.a) by omega]⟩
  clear a d
  induction j generalizing y with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add] at l
    rw [Nat.zero_add,Nat.one_mul] at h
    rcases b.threeParents (.inr (.inr ⟨rfl,rfl,rfl⟩)) (by omega) m with r|r|⟨_,r⟩
    · have := b.nonnegZ r.1;omega
    · have := b.nonnegZ r.1;omega
    exact (b.noRect z.1 _).1 r
  | succ j ih =>
    rw [Nat.succ_mul] at l h
    rcases b.threeParents (.inr (.inr ⟨rfl,rfl,rfl⟩)) (by omega) m with r|r|⟨_,r⟩
    · apply ih (y:=y-(b.a+b.b)) (by omega) (by omega)
      rwa [show (↑(y-(b.a+b.b)):Int)=↑y-b.a-b.b by omega]
    · apply ih (y:=y-(b.a+b.c)) (by omega) (by omega)
      rwa [show (↑(y-(b.a+b.c)):Int)=↑y-b.a-b.c by omega]
    exact (b.noRect z.1 _).1 r

theorem thirdFault (z : b.Zone) (r : b.middle4 t) (no : ¬b.O (t+(b.a+b.c))) :
    b.J (t+b.c) := by
  have := b.ha
  have := b.hb
  have := b.hc
  have v := (not_congr (b.lawO.rot.rot.swap.splitPair t r.1.1)).mp no
  have d := (Classical.byContradiction v).2
  have x := (Play.middleInt z).mp r
  refine b.crashHole (d:=b.c) (e:=b.a) (f:=b.b) z (t+b.c) (t:Int) (by omega) (.inr ⟨rfl,rfl,rfl⟩) ?_
  refine ⟨x.1,?_,by rw [show (↑t:Int)+b.c+b.b-b.a=↑t+b.b+b.c-b.a by omega];exact x.2.2.1⟩
  rw [show (↑t:Int)+b.c+b.a-b.b=↑(t+(b.a+b.c)-b.b) by omega,nowZ]
  exact d

def Band (a b c u s q : Nat) :=
  ∃ j r, r<c-b ∧ a≤j*(c-b)+r+1 ∧
    j*(a+c)+r+b<s ∧ s≤j*(a+c)+r+b+a+1 ∧
    (u=b → s+b≤q+a) ∧ (u≠b → s≤j*(a+c)+r+c+1 ∧ s≤q)

theorem localize (z : b.Zone) (e : Exact b.a b.b b.c p q Q)
    (f : Obstacle b u T n) : Band b.a b.b b.c u (T+1) q := by
  obtain ⟨t,y,g,r,m,h,a1,a2⟩ := twin z f
  have h1 := b.ha
  have h2 := b.hb
  have h3 := b.hc
  have g1 := z.1.2
  have g2 := z.2
  have per : Period b.O q p := ((e.2 q p e.1).1).mpr ⟨Nat.dvd_refl _,by omega⟩
  let H := b.a+b.c
  let j := t/H
  let i := t%H
  have eq : j*(b.a+b.c)+i=t := Nat.div_add_mod' t H
  have phase : i<b.c-b.b := Play.middlePhase z r
  have cut := f.1
  have top := f.2.1
  unfold Duo at g
  have ov : b.a≤j*(b.c-b.b)+i+1 := by
    have d : j*(b.a+b.c)=j*(b.a+b.b)+j*(b.c-b.b) := by
      rw [← Nat.mul_add,show b.a+b.b+(b.c-b.b)=b.a+b.c by omega]
    apply Nat.le_of_not_gt
    intro bad
    exact stripe (j:=j) z (by omega) (by rw [Nat.succ_mul];omega) m h
  refine ⟨j,i,phase,ov,by omega,by omega,?_,?_⟩
  · intro ub
    have rr : ¬b.middle4 y := by
      intro ry
      have py := Play.middlePhase z ry
      have l0 : j*(b.a+b.c)≤y := by omega
      have d : y%(b.a+b.c)=y-j*(b.a+b.c) := by
        have xx := Nat.add_mul_mod_self_right (y-j*(b.a+b.c)) j (b.a+b.c)
        rw [Nat.sub_add_cancel l0,Nat.mod_eq_of_lt (by omega : y-j*(b.a+b.c)<b.a+b.c)] at xx
        exact xx
      omega
    have hole := Play.middleHole z (a1 ub) (fun yy => rr ⟨a1 ub,yy⟩)
    have l : y+b.b<q := Nat.lt_of_not_ge (fun k => b.future e.1 per _ k hole)
    omega
  intro ub
  obtain ⟨le,off⟩ := a2 ub
  have hole := thirdFault z r off
  have l : t+b.c<q := Nat.lt_of_not_ge (fun k => b.future e.1 per _ k hole)
  omega

theorem windows (z : b.Zone) (e : Exact b.a b.b b.c p q Q)
    (r : Order b.a b.b b.c u v w) (s L : Nat) (wide : b.b+b.c≤L)
    (bad : ¬Mesh 2 (Slice b.O u v w s L)) :
    Band b.a b.b b.c u s q ∧ ∃ n, n+b.b<s ∧ s≤n+b.b+b.a ∧ BlockedB b.O b.a b.b b.c n := by
  cases s with
  | zero => exact False.elim (bad (atRoot _ _ _ _ _ (by omega)))
  | succ T =>
    obtain ⟨n,f⟩ := obstructed (fun d => bad (localTwo r z wide d))
    exact ⟨localize z e f,n,by have := f.1;omega,by have := f.2.1;omega,f.2.2.1⟩

end Wedge.Lift.Merge.Refine
