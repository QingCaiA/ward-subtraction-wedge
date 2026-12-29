import OuterBound

namespace Wedge.Road
variable {o : Nat → Prop} {d e f q i j n : Nat}

def Joined (o : Nat → Prop) (d e f i j : Nat) :=
  ∃ t, Route o d e f i t ∧ Route o d e f j t

theorem Joined.symm (a : Joined o d e f i j) : Joined o d e f j i := by
  obtain ⟨t,h,k⟩ := a
  exact ⟨t,k,h⟩

theorem Joined.swap (a : Joined o d e f i j) : Joined o d f e i j := by
  obtain ⟨t,h,k⟩ := a
  exact ⟨t,h.swap,k.swap⟩

theorem Route.compose (a : Route o d e f i j) (b : Route o d e f j n) : Route o d e f i n := by
  induction a with
  | here => exact b
  | next v _ ih => exact .next v (ih b)

theorem Joined.trans (l : MoveLaw o d e f) (a : Joined o d e f i j)
    (b : Joined o d e f j n) : Joined o d e f i n := by
  obtain ⟨_,u,v⟩ := a
  obtain ⟨_,x,y⟩ := b
  obtain ⟨t,r,s⟩ := join l v x
  exact ⟨t,u.compose r,y.compose s⟩

theorem Joined.tips (a : Joined o d e f i j) (per : Period o q (d+e))
    (x : Tip o d e f q i) (y : Tip o d e f q j) :
    i%(d+e)=j%(d+e) := by
  obtain ⟨_,r,s⟩ := a
  exact (tipRun per x r).symm.trans (tipRun per y s)

theorem adjacent (l : MoveLaw o d e f) (eq : i+(d+f)=j+(d+e))
    (x : Link o d e f i) (y : Link o d e f j) :
    Joined o d e f i j := by
  have z (n m : Nat) (e1 : n+(d+f)=m+(d+e)) (a : o n) (b : o m) : o (n+(d+f)) := by
    apply (l.swap.rot.splitPair _ a).mpr
    rintro ⟨_,h⟩
    apply l.push _ b
    rwa [show n+(d+f)-e=m+d by omega] at h
  have g : Link o d e f (i+(d+f)) := by
    refine ⟨z _ _ eq x.1 y.1,?_⟩
    rw [Nat.add_right_comm]
    exact z _ _ (by omega) x.2 y.2
  exact ⟨_,.next ⟨g,.inr (.inl rfl)⟩ .here,.next ⟨g,.inl eq⟩ .here⟩

end Wedge.Road

namespace Wedge.Play
open Road
def lowMark (g : Play) := Link g.O g.a g.b g.c
variable {g : Play} {n : Nat}

theorem lowBack (z : g.Zone) (h : g.lowMark n) (l : g.a≤n) :
    ∃ i, i<n ∧ g.lowMark i ∧ Step g.O g.a g.b g.c i n ∧
      (n=i+(g.a+g.b) ∨ n=i+(g.a+g.c)) := by
  have := g.ha
  have := g.hb
  have := g.hc
  have iff (j : Nat) : g.lowMark j ↔ g.mark g.a g.b g.c j := by
    unfold lowMark Link mark
    rw [show (↑j:Int)+g.b+g.c-g.a=↑(j+(g.b+g.c-g.a)) by omega]
    simp only [Lift.nowZ]
  have m := g.threeParents (t:=n) (d:=g.a) (e:=g.b) (f:=g.c)
    (.inr (.inr ⟨rfl,rfl,rfl⟩)) (by omega) ((iff n).mp h)
  rcases m with u|u|⟨_,r⟩
  · have := g.nonnegZ u.1
    have e : n=n-(g.a+g.b)+(g.a+g.b) := by omega
    refine ⟨_,by omega,(iff _).mpr ?_,⟨h,.inl e⟩,.inl e⟩
    rwa [show (↑(n-(g.a+g.b)):Int)=n-g.a-g.b by omega]
  · have := g.nonnegZ u.1
    have e : n=n-(g.a+g.c)+(g.a+g.c) := by omega
    refine ⟨_,by omega,(iff _).mpr ?_,⟨h,.inr (.inl e)⟩,.inr e⟩
    rwa [show (↑(n-(g.a+g.c)):Int)=n-g.a-g.c by omega]
  exact False.elim ((g.noRect z.1 _).1 r)

end Wedge.Play

namespace Wedge.Param
open Road

variable (w : Param)

theorem seamLow (i : Nat) (h : 0<i) (l : i≤w.L) (a : w.play.O (w.base-i)) :
    w.x<i ∧ w.x≤(i-1)%w.W := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.hy
  have := w.hk
  have v : w.base=(w.k-1)*w.H+w.H := by
    unfold base
    rw [← Nat.succ_mul,show (w.k-1).succ=w.k by omega]
  change nim w.a w.b w.c (w.base-i)=0 at a
  have j : w.row (w.k-1)=w.seam := by unfold row;grind only
  rw [w.formula _ (by rw [Nat.succ_mul];unfold base;omega),v,Nat.add_sub_assoc (by omega),
      w.read_word _ _ (by omega),j] at a
  unfold readRow block at a
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show w.H-1-(w.H-i)=i-1 by omega] at a
  have g : w.y≤i-1 ∧ (i-1-w.y)%w.W<w.x := by
    change w.seamC _=0 at a
    unfold seamC growC Z at a
    grind (splits := 20) -ring only
  have k : (i-1)%w.W=(i-1-w.y)%w.W+w.y := by
    calc
      _ = (i-1-w.y+w.y)%w.W := by rw [Nat.sub_add_cancel g.1]
      _ = _ := by rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : (i-1-w.y)%w.W+w.y<w.W)]
  omega

theorem lowBlank (n : Nat) (l : w.base≤n+w.c) (u : n<w.base) (m : w.play.lowMark n) :
    False := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.hk
  have v : w.base=(w.k-1)*w.H+w.H := by
    unfold base
    rw [← Nat.succ_mul,show (w.k-1).succ=w.k by omega]
  have e : w.base=w.k*(w.a+w.b)+w.L := by
    unfold base L
    rw [← Nat.mul_add,show w.H=w.a+w.b+w.W by omega]
  have d : w.base-n≤w.L := by
    apply Nat.le_of_not_gt
    intro bad
    apply Lift.Merge.Refine.stripe (j:=w.k-1) w.zone.1 _ _ m.1 m.2
    · change (w.k-1)*(w.a+w.c)+w.a≤n
      rw [← w.geometry.2.2.2.2.2.2.2];omega
    change n<(w.k-1+1)*(w.a+w.b)
    rw [Nat.sub_add_cancel (by omega : 1≤w.k)]
    omega
  obtain ⟨x,y⟩ := w.seamLow (w.base-n) (by omega) d (by rw [Nat.sub_sub_self (by omega : n≤w.base)];exact m.1)
  have b : w.lit (w.P-(w.base-n)) := by
    apply (w.stripA _ (by omega)).mpr
    unfold pattern
    rw [show w.P-1-(w.P-(w.base-n))=w.base-n-1 by omega]
    exact Nat.not_lt_of_ge y
  apply w.play.lawO.rot.rot.push _ b
  change w.play.O (w.base+(w.P-(w.base-n))+w.c)
  rw [show w.base+(w.P-(w.base-n))+w.c=n+(w.b+w.c-w.a) by omega]
  exact m.2

end Wedge.Param
