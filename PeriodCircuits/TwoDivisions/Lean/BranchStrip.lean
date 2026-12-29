import SmallCount

namespace Wedge.Road
open Single Lift Lift.Merge Stretch

def room (a b c : Nat) := c-b-2*(b-2*a)
def narrowRoom (a b c : Nat) :=
  let x := b-2*a
  let W := c-b
  let r := (b-a)%W
  min (min x (r-x)) (min (room a b c) (W-r))

def Once (a b c p S : Nat) :=
  (S=a+b ∧ p ∣ a+b ∧ ¬p ∣ a+c ∧ ¬p ∣ b+c) ∨
  (S=a+c ∧ p ∣ a+c ∧ ¬p ∣ a+b ∧ ¬p ∣ b+c) ∨
  (S=b+c ∧ p ∣ b+c ∧ ¬p ∣ a+b ∧ ¬p ∣ a+c)

def Slots (a b c p m : Nat) :=
  let x := b-2*a
  let W := c-b
  let r := (b-a)%W
  let G := Nat.gcd (a+c) (b+c)
  ∃ (t : Nat) (I : Nat → Nat),
    (∀ i, (x≤I i ∧ I i<W ∧ (I i<r-x ∨ r≤I i)) ∧ I i%G=(t+i*p)%G) ∧
    (∀ i j, i<m → j<m → I i=I j → i=j)

def Bounds (a b c p S m : Nat) :=
  m*scale a b c≤room a b c ∧
  (S=a+b ∨ S=b+c → m*scale a b c≤narrowRoom a b c) ∧
  (S=a+b ∨ S=a+c → (m-1)*Nat.gcd p (c-b)<room a b c) ∧
  (S=a+c → Slots a b c p m)

variable {a b c p q Q S m : Nat}

theorem Once.div (t : Once a b c p S) : p ∣ S := by
  rcases t with ⟨rfl,k,_⟩|⟨rfl,k,_⟩|⟨rfl,k,_⟩ <;> exact k

theorem onceOf (h : region a b c) (e : Exact a b c p q Q)
    (z : ¬Multiple a b c p) : ∃ S, Once a b c p S := by
  unfold Multiple at z
  rcases branchCoverage _ _ _ _ _ _ h e with x|x|x
  · exact ⟨a+b,.inl ⟨rfl,x,fun y => z (.inl ⟨x,y⟩),fun y => z (.inr (.inl ⟨x,y⟩))⟩⟩
  · exact ⟨a+c,.inr (.inl ⟨rfl,x,fun y => z (.inl ⟨y,x⟩),fun y => z (.inr (.inr ⟨x,y⟩))⟩)⟩
  exact ⟨b+c,.inr (.inr ⟨rfl,x,fun y => z (.inr (.inl ⟨y,x⟩)),fun y => z (.inr (.inr ⟨y,x⟩))⟩)⟩

theorem asCase (h : region a b c) (e : Exact a b c p q Q)
    {u v w : Nat} (arr : Arrangement a b c u v w) (hit : p ∣ u+v)
    (k : ¬p ∣ u+w) (l : ¬p ∣ v+w) (eq : u+v=m*p) :
    SoloCase (encode a b c h).play p q u v w m := by
  have t := (encode a b c h).zone.1
  obtain ⟨_,_,_,hb,hc,_⟩ := Ledger.setup h e
  let r := (encode a b c h).play
  have f : r.a=a ∧ r.b=b ∧ r.c=c := recovered a b c h
  have y : Trio r u v w := by
    unfold Arrangement at arr
    constructor <;> (try unfold Dir) <;> omega
  change SoloCase r p q u v w m
  refine ⟨t.1,y,?_,eq,?_,?_⟩
  · unfold Play.O
    rw [f.1,f.2.1,f.2.2]
    exact getOnly h e arr hit k l
  · rw [f.1,f.2.1,f.2.2];exact (gcdSieve h e).1.1
  rw [f.1,f.2.1,f.2.2]
  exact basicSize h e arr hit k l eq

theorem branchBounds (h : region a b c) (e : Exact a b c p q Q)
    (z : Once a b c p S) (eq : S=m*p) : Bounds a b c p S m := by
  let w := encode a b c h
  have t : w.a=a ∧ w.b=b ∧ w.c=c := recovered a b c h
  obtain ⟨_,_,_,hb,hc,_⟩ := Ledger.setup h e
  have x : w.x=b-2*a := rfl
  have W : w.W=c-b := by rw [← t.2.2,← t.2.1,w.geometry.2.2.2.2.2.1]
  have r : w.r=(b-a)%(c-b) := rfl
  have u : w.unitG=scale a b c := by unfold Param.unitG;rw [t.1,t.2.1,t.2.2]
  have R : w.W-2*w.x=room a b c := by rw [x,W];rfl
  have D : w.gateSize=narrowRoom a b c := by rw [w.gates.2,x,W,r];rfl
  have nr : narrowRoom a b c≤room a b c := by unfold narrowRoom;dsimp;omega
  let K := Nat.gcd p (c-b)
  have kp : K ∣ p := Nat.gcd_dvd_left _ _
  have kw : K ∣ w.W := by rw [W];exact Nat.gcd_dvd_right _ _
  have pos := Nat.pos_of_dvd_of_pos kp e.1
  have small {d f : Nat} (y : Only w.play.O p q d w.a f)
      (arr : d=w.b ∧ f=w.c ∨ d=w.c ∧ f=w.b) (sum : w.a+d=m*p) :
      (m-1)*K<room a b c := by rw [← R];exact w.lowCopies kp kw y arr sum pos
  rcases z with ⟨rfl,i,j,k⟩|⟨rfl,i,j,k⟩|⟨rfl,i,j,k⟩
  · have s : SoloCase w.play p q w.a w.b w.c m := by
      rw [t.1,t.2.1,t.2.2]
      exact asCase h e (.inl ⟨rfl,rfl,rfl⟩) i j k eq
    have b1 := w.midA s
    rw [u,D] at b1
    exact ⟨Nat.le_trans b1 nr,fun _ => b1,fun _ =>
      small s.only.swap (.inl ⟨rfl,rfl⟩) s.ratio,fun f => by omega⟩
  · have s : SoloCase w.play p q w.a w.c w.b m := by
      rw [t.1,t.2.1,t.2.2]
      exact asCase h e (.inr (.inl ⟨rfl,rfl,rfl⟩)) i j (by rwa [Nat.add_comm]) eq
    have b1 := small s.only.swap (.inr ⟨rfl,rfl⟩) s.ratio
    have g1 : w.unitG ∣ w.W := by
      rw [← w.geometry.2.2.2.2.2.1]
      exact Nat.dvd_sub (dirDiv s.trio.two) (dirDiv s.trio.three)
    have g2 : w.unitG ∣ w.x := by
      rw [← w.geometry.2.2.2.2.1]
      exact Nat.dvd_sub (dirDiv s.trio.three) (Nat.dvd_mul_left_of_dvd (dirDiv s.trio.one) 2)
    have g3 : w.unitG ∣ K := Nat.dvd_gcd s.gp (by rwa [← W])
    have g4 : w.unitG ∣ room a b c := by rw [← R];exact Nat.dvd_sub g1 (Nat.dvd_mul_left_of_dvd g2 2)
    have b2 := stripDiv pos g3 g4 b1
    rw [u] at b2
    refine ⟨b2,fun f => by omega,fun _ => b1,fun _ => ?_⟩
    have cp := w.outerCopies s
    unfold Param.sourceC Param.classC at cp
    rw [x,r,W,t.1,t.2.1,t.2.2] at cp
    exact cp
  have s : SoloCase w.play p q w.b w.c w.a m := by
    rw [t.1,t.2.1,t.2.2]
    exact asCase h e (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))) i (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) eq
  have b1 := w.midB s
  rw [u,D] at b1
  exact ⟨Nat.le_trans b1 nr,fun _ => b1,fun f => by omega,fun f => by omega⟩

end Wedge.Road
