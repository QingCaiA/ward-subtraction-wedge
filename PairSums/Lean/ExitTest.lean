import TwoWindow
namespace Wedge.Lift.Merge

variable {p : Play} {u v w T L n m d e f t : Nat} {i j k z : Int}

theorem Hit.lateTwo {P : Int → Prop} (r : Order p.a p.b p.c u v w)
    (h : Hit p u T L n i z) (x : X p.O u v w i n) (l : T<n)
    (dye : Dye p u v w T L 2 P) : P z ↔ P i := by
  induction h with
  | stop => exact Iff.rfl
  | @step n d j z1 a h t ih =>
    have y := a.step r x h
    have := t.limit
    have := wt_unit u d
    have := show (1:Int)≤2 by omega
    exact (ih y (by omega)).trans (dye _ _ ⟨_,by omega,by omega,y⟩
      ⟨_,l,by omega,x⟩ (by omega) (by omega))

theorem monoTwo {P : Int → Prop} (r : Order p.a p.b p.c u v w)
    (zone : p.Zone) (wide : p.b+p.c≤L) (e0 : Exit p T) (dye : Dye p u v w T L 2 P)
    (x : X p.O u v w i n) :
    ∀ z z', Hit p u T L n i z → Hit p u T L n i z' → (P z ↔ P z') := by
  suffices ∀ h : Nat, ∀ m, T<m+h → ∀ j, X p.O u v w j m →
      ∀ z z', Hit p u T L m j z → Hit p u T L m j z' → (P z ↔ P z') from
    this (T+1) n (by omega) i x
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m l j y z z' k k'
    by_cases g : T<m
    · exact (k.lateTwo r y g dye).trans (k'.lateTwo r y g dye).symm
    cases k with
    | stop => omega
    | @step _ d _ _ a j1 t1 =>
      cases k' with
      | stop => omega
      | @step _ f _ _ c j3 t2 =>
        obtain ⟨r1,r2,h1,h2,y1,y2⟩ :=
          closeTwo r zone wide e0 y a j1 t1.good c j3 t2.good (by omega)
        have := a.pos
        have := c.pos
        have p1 := a.step r y j1
        have p2 := c.step r y j3
        have i1 := ih (h-1) (by omega) _ (by omega) _ p1 _ _ t1 h1
        have i2 := ih (h-1) (by omega) _ (by omega) _ p2 _ _ h2 t2
        exact i1.trans ((dye _ _ (h1.inSlice r p1) (h2.inSlice r p2) y1 y2).trans i2)

theorem localTwo (r : Order p.a p.b p.c u v w) (zone : p.Zone)
    (wide : p.b+p.c≤L) (e0 : Exit p T) :
    Mesh 2 (Slice p.O u v w (T+1) L) := by
    intro i j x y l
    obtain ⟨k,⟨z,t⟩,m⟩ := lowPoint (fun k => Slice p.O u v w (T+1) L k ∧ i<k) i
      (fun _ e => by omega) ⟨_,y,l⟩
    have le := m j ⟨y,l⟩
    refine ⟨k,z,t,le,?_⟩
    apply Int.le_of_not_gt
    intro no
    have dye : Dye p u v w T L 2 (fun a => a≤i) := by
      intro m1 m2 a b g f
      by_cases e : m1≤i
      · have : m2≤i := Int.le_of_not_gt fun h => by have := m m2 ⟨b,h⟩;omega
        exact iff_of_true e this
      have : ¬m2≤i := fun h => by have := m m1 ⟨a,by omega⟩;omega
      exact iff_of_false e this
    have z1 := monoTwo r zone wide e0 dye .root _ _ (ofSlice r x) (ofSlice r y)
    exact (Int.not_le.mpr l) (z1.mp (Int.le_refl _))

end Wedge.Lift.Merge
