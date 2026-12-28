import InputOrder
namespace Wedge.Lift

def LinkUp (o : Nat → Prop) (u v w : Nat) (i : Int) (n : Nat) :=
  (∃ j, n=j+u ∧ X o u v w (i-1) j) ∨ X o u v w (i-1) (n+v) ∨ X o u v w (i-1) (n+w)

def offset (i : Int) := i%2

variable {g : Play} {u v w n m d f : Nat} {i : Int}

theorem nowZ (g : Play) (n : Nat) : g.Z n ↔ g.O n := by unfold Play.Z;rw [g.tag];rfl

theorem oldZ (g : Play) (n : Nat) : g.Z ((n:Int)-1) ↔ old g.O n := by
  by_cases h : 0<n
  · rw [show (n:Int)-1=↑(n-1) by omega,nowZ,old,and_iff_right h]
  exact iff_of_false (fun z => by have := g.nonnegZ z;omega) (fun z => h z.1)

theorem X.shade (x : X g.O u v w i n) (b : Board g.O u v w) :
    g.Z ((n:Int)-offset i) ∧ ¬g.Z ((n:Int)-offset (i+1)) := by
  have y := x.changed b
  have h := x.sign b
  unfold jump at y
  unfold offset
  by_cases t : i%2=0
  · rw [t,show (i+1)%2=1 by omega,Int.sub_zero,nowZ,oldZ]
    grind only
  rw [show i%2=1 by omega,show (i+1)%2=0 by omega,Int.sub_zero,oldZ,nowZ]
  grind only

theorem orderedBoard (s : Order g.a g.b g.c u v w) : Board g.O u v w := by
  have := g.ha
  have := g.hb
  have := g.hc
  refine ⟨?_,by unfold Order at s;omega,by unfold Order at s;omega,by unfold Order at s;omega⟩
  rcases s with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact g.lawO
  · exact g.lawO.swap
  exact g.lawO.rot.rot

theorem X.send (x : X g.O u v w i n) (s : Order g.a g.b g.c u v w)
    (e : d=v ∨ d=w) (z : g.Z ((n:Int)-offset (i-1)+d)) : X g.O u v w (i-1) (n+d) := by
  have a := (x.shade (orderedBoard s)).1
  have y := g.zEx (j:=(n:Int)-offset i+d) a (by unfold Order at s;omega)
  apply X.step x (e:= -1) (.inr ⟨e,rfl⟩)
  rw [show (n:Int)-offset i+d=↑(n+d)-offset i by omega] at y
  rw [show (n:Int)-offset (i-1)+d=↑(n+d)-offset (i-1) by omega] at z
  unfold offset at y z
  unfold jump
  by_cases h : i%2=0
  · rw [h,Int.sub_zero,nowZ] at y
    rw [show (i-1)%2=1 by omega,oldZ] at z
    grind only
  rw [show i%2=1 by omega,oldZ] at y
  rw [show (i-1)%2=0 by omega,Int.sub_zero,nowZ] at z
  grind only

theorem X.join (x : X g.O u v w i n) (s : Order g.a g.b g.c u v w)
    (y : X g.O u v w (i-1) m) (r : (d=v ∧ f=w) ∨ (d=w ∧ f=v))
    (h : n+d=m+u+f) : X g.O u v w (i-1) (n+d) := by
  have b := orderedBoard s
  have a := (x.shade b).2
  rw [show offset (i+1)=offset (i-1) by unfold offset;omega] at a
  have p := (y.shade b).1
  apply x.send s (by omega)
  have l := g.nonnegZ p
  apply (g.zLaw (by omega)).mpr
  have k (t : Nat) (e : t=g.a ∨ t=g.b ∨ t=g.c) :
      ¬g.Z ((n:Int)-offset (i-1)+d-t) := by
    by_cases j : d=t
    · rwa [j,Int.add_sub_cancel]
    exact g.zEx p (by unfold Order at s;omega)
  exact ⟨k _ (.inl rfl),k _ (.inr (.inl rfl)),k _ (.inr (.inr rfl))⟩

theorem relay (s : Order g.a g.b g.c u v w) (r : d=v ∨ d=w)
    (x : X g.O u v w i (n+(u+d)))
    (y : X g.O u v w (i-1) (n+v) ∨ X g.O u v w (i-1) (n+w)) :
    LinkUp g.O u v w i (n+(u+d)) := by
  rcases r with rfl|rfl <;> rcases y with a|a
  · exact .inl ⟨_,by omega,a⟩
  · exact .inr (.inr (x.join s a (f:=d) (.inr ⟨rfl,rfl⟩) (by omega)))
  · exact .inr (.inl (x.join s a (f:=d) (.inl ⟨rfl,rfl⟩) (by omega)))
  exact .inl ⟨_,by omega,a⟩

end Wedge.Lift
