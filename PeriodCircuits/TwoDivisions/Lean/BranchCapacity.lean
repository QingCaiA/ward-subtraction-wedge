import GateBound

namespace Wedge.Single
open Lift Lift.Merge Stretch
variable {a b c p q Q u v w m : Nat}

def width (a b c : Nat) : Nat :=
  let x := b-2*a
  let W := c-b
  let r := (b-a)%W
  W-2*min x (r-x)

theorem offsetTrap (s : SoloCase g p q u v w m) {D : Nat}
    (e : w=v+D ∨ v=w+D) (N : Nat) :
    ∃ t, N≤t ∧ q+D≤t ∧ Trap (apartAt g.O D) u v w t := by
  obtain ⟨i,l,r,x,y⟩ := turnAtSum s.only N
  rcases e with e|e
  · have a : Blue g.O u w (i+D) := by
      unfold Blue at *
      rw [show i+(u+w)+u=i+D+u+(u+v) by omega,show i+(u+w)+w=i+D+w+(u+v) by omega,
        s.only.per _ (by omega),s.only.per _ (by omega)] at y
      exact y
    exact ⟨i+D,by omega,by omega,((meeting s.only (L:=D) (n:=i+D) (by omega)).2.mpr
      ⟨a,by rwa [Nat.add_sub_cancel]⟩).1⟩
  have z : Red g.O u w (i+(u+v)) := by
    unfold Red
    rw [s.only.per _ l,show i+(u+v)+(u+w)=i+(u+w)+(u+v) by omega,s.only.per _ (by omega)]
    exact x
  exact ⟨_,by omega,by omega,((meeting s.only (L:=D) (n:=i+(u+v)) (by omega)).1.mpr
    ⟨z,by rwa [show i+(u+v)-D=i+(u+w) by omega]⟩).1⟩

theorem shortWidth (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) (ratio : u+v=m*p)
    (low : u=a ∨ v=a) : m*scale a b c ≤ width a b c := by
  let d := encode a b c h
  have r : d.a=a ∧ d.b=b ∧ d.c=c := recovered a b c h
  have t : d.play.a=a ∧ d.play.b=b ∧ d.play.c=c := r
  obtain ⟨_,_,ha,hb,hc,_⟩ := Ledger.setup h e
  have geom := d.geometry
  have W : d.W=c-b := by omega
  have s : SoloCase d.play p q u v w m := by
    refine ⟨d.zone.1.1,?_,?_,ratio,?_,?_⟩
    · unfold Arrangement at arr;constructor <;> (try unfold Dir) <;> omega
    · unfold Play.O;rw [t.1,t.2.1,t.2.2];exact getOnly h e arr hit x y
    · rw [t.1,t.2.1,t.2.2];exact (gcdSieve h e).1.1
    rw [t.1,t.2.1,t.2.2];exact basicSize h e arr hit x y ratio
  have cap {i j : Nat} (z : SoloCase d.play p q i j w m)
      (diff : w=j+d.W ∨ j=w+d.W) : m*scale a b c ≤ width a b c := by
    obtain ⟨l,k,o,f⟩ := offsetTrap z diff d.base
    have v1 := d.lateCapacity z k o f
    unfold Param.unitG Param.depth at v1
    rw [r.1,r.2.1,r.2.2,W] at v1
    exact v1
  unfold Arrangement at arr
  rcases low with l|l
  · exact cap s (by omega)
  exact cap s.swap (by omega)

def Survives (a b c u v w d m : Nat) :=
  let g := scale a b c
  0<d ∧ 0<m ∧ u+v=m*d ∧ g ∣ d ∧
  ¬d ∣ a ∧ ¬d ∣ b ∧ ¬d ∣ c ∧ ¬d ∣ a+b+c ∧
  Margin d (m*g) (u+w) ∧ Margin d (m*g) (v+w) ∧ (u+w)%d≠(v+w)%d ∧
  2*(m*g)<d ∧ 2*(m*m)*g<u+v ∧ m*g≤a ∧
  (u=a ∨ v=a → m*g≤width a b c)

def Safe (a b c u v w : Nat) := ∀ d m, Survives a b c u v w d m → m=1

theorem necessary (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) (ratio : u+v=m*p) :
    Survives a b c u v w p m := by
  obtain ⟨g,rfl,rfl,rfl,s⟩ := toSolo h e arr hit x y ratio
  obtain ⟨gp,_,na,nb,nc,ns,_⟩ := (gcdSieve h e).1
  have a := s.only.pu
  have mp : 0<m := by
    by_cases z : m=0
    · rw [z,Nat.zero_mul] at ratio;omega
    omega
  exact ⟨e.1,mp,ratio,gp,na,nb,nc,ns,s.margin,s.swap.margin,residuesDistinct s.only,
    s.strictSize.1,s.strictSize.2,s.small,shortWidth h e arr hit x y ratio⟩

theorem onBranch (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) :
    Survives a b c u v w p ((u+v)/p) ∧
    (Safe a b c u v w → p=u+v ∧ Exact a b c (u+v) q Q) := by
  have eq := (Nat.div_mul_cancel hit).symm
  have n := necessary h e arr hit x y eq
  refine ⟨n,fun s => ?_⟩
  rw [s _ _ n,Nat.one_mul] at eq
  exact ⟨eq.symm,by rwa [eq]⟩

end Wedge.Single
