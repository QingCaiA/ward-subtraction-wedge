import WardStrip

namespace Wedge.Road

variable {o : Nat → Prop} {d e f q i j n t : Nat}

theorem Route.endTip (per : Period o q (d+e))
    (x : Tip o d e f q t) (r : Route o d e f t i) : Tip o d e f q i := by
  induction r with
  | here => exact x
  | next s _ ih =>
    have b := tipShift per x
    rcases s.2 with rfl|rfl|⟨_,k,_⟩
    · exact ih b
    · exact False.elim (x.2.2 s.1)
    exact False.elim (k b.2.1)

/-- A common descendant with a tip gives an outgoing edge at the source. -/
theorem Joined.nextTip (per : Period o q (d+e))
    (x : Tip o d e f q t) (r : Joined o d e f n t) :
    ∃ i, Step o d e f n i ∧ Joined o d e f i t := by
  obtain ⟨m,b,c⟩ := r
  cases b with
  | next s u => exact ⟨_,s,_,u,c⟩
  | here =>
    have s : Step o d e f n (n+(d+e)) :=
      ⟨(tipShift per (c.endTip per x)).2.1,.inl rfl⟩
    exact ⟨_,s,_,.here,c.later s⟩

end Wedge.Road

namespace Wedge.Play
open Road

variable {g : Play} {n i j t u p q Q : Nat}

theorem clashStep (z : g.Zone) (h : g.middle3 n)
    (l : Step g.O g.a g.c g.b n i) (r : Step g.O g.c g.a g.b n j) :
    i=n+(g.a+g.c) ∧ j=n+(g.a+g.c) := by
  have := g.ha
  have := g.hb
  have := g.hc
  have a := z
  unfold Zone Narrow at a
  obtain ⟨T,U,V⟩ := h
  have X : ¬g.O (n+(g.a+g.b)) := by
    rw [show n+(g.a+g.b)=n+(g.a+g.b-g.c)+g.c by omega]
    exact g.lawO.rot.rot.push _ U
  have Y : ¬g.O (n+(g.c+g.b)) := by
    rw [show n+(g.c+g.b)=n+(g.b+g.c-g.a)+g.a by omega]
    exact g.lawO.push _ V
  have mid (w : g.O (n+(g.a+g.b+g.c))) : g.O (n+(g.a+g.c-g.b)) := by
    apply Classical.byContradiction
    intro h
    have Z : g.O (n+(g.a+g.c)) :=
      (g.lawO.rot.rot.swap.splitPair _ T).mpr (fun b =>
        h (by rw [show n+(g.a+g.c)-g.b=n+(g.a+g.c-g.b) by omega] at b; exact b.2))
    exact g.lawO.rot.push _ Z (by rwa [show n+(g.a+g.c)+g.b=n+(g.a+g.b+g.c) by omega])
  have zz (t : Nat) (h : g.O t) : g.Z t := (Lift.nowZ _ _).mpr h
  constructor
  · rcases l.2 with h|h|⟨h,_⟩
    · exact h
    · exact False.elim (X (h ▸ l.1.1))
    obtain ⟨e,f⟩ := l.1
    rw [h,show n+2*g.a+(g.c+g.b-g.a)=n+(g.a+g.b+g.c) by omega] at f
    rw [h] at e
    exfalso
    apply (g.noRect z.1 n).1
    refine ⟨zz _ T,?_,?_,?_⟩
    · rw [show (n:Int)+g.a+g.b-g.c=↑(n+(g.a+g.b-g.c)) by omega]; exact zz _ U
    · rw [show (n:Int)+g.a+g.c-g.b=↑(n+(g.a+g.c-g.b)) by omega]; exact zz _ (mid f)
    rw [show (n:Int)+2*g.a=↑(n+2*g.a) by omega]; exact zz _ e
  rcases r.2 with h|h|⟨h,_⟩
  · omega
  · exact False.elim (Y (h ▸ r.1.1))
  obtain ⟨e,f⟩ := r.1
  rw [h,show n+2*g.c+(g.a+g.b-g.c)=n+(g.a+g.b+g.c) by omega] at f
  rw [h] at e
  exfalso
  apply (g.noRect z.1 n).2
  refine ⟨zz _ T,?_,?_,?_⟩
  · rw [show (n:Int)+g.c+g.a-g.b=↑(n+(g.a+g.c-g.b)) by omega]; exact zz _ (mid f)
  · rw [show (n:Int)+g.c+g.b-g.a=↑(n+(g.b+g.c-g.a)) by omega]; exact zz _ V
  rw [show (n:Int)+2*g.c=↑(n+2*g.c) by omega]; exact zz _ e

theorem sharedForces (z : g.Zone) (ex : Exact g.a g.b g.c p q Q)
    (per : Period g.O q (g.a+g.c)) (x : Tip g.O g.a g.c g.b q t)
    (y : Tip g.O g.c g.a g.b q u) (h : g.middle3 n)
    (l : Joined g.O g.a g.c g.b n t) (r : Joined g.O g.c g.a g.b n u) :
    p=g.a+g.c := by
  have pp : Period g.O q (g.c+g.a) := by rwa [Nat.add_comm]
  have late (k : Nat) : ∃ m, k≤m ∧ g.middle3 m ∧
      Joined g.O g.a g.c g.b m t ∧ Joined g.O g.c g.a g.b m u := by
    induction k with
    | zero => exact ⟨n,by omega,h,l,r⟩
    | succ k ih =>
      obtain ⟨m,lo,s,a,b⟩ := ih
      obtain ⟨i,v,vi⟩ := a.nextTip per x
      obtain ⟨j,w,wj⟩ := b.nextTip pp y
      obtain ⟨rfl,rfl⟩ := clashStep z s v w
      have := g.ha
      exact ⟨_,by omega,⟨w.1.1,w.1.2,(linkSwap.mp v.1).2⟩,vi,wj⟩
  obtain ⟨m,a,b,_⟩ := late q
  exact forcesH z ex a b

end Wedge.Play

