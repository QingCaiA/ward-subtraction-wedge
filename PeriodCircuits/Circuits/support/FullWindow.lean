import Across
namespace Wedge.Lift.Merge

variable {p : Play} {u v w n m d e f T L : Nat} {i j k z R : Int}

theorem prefer (r : Order p.a p.b p.c u v w) (zone : p.Zone)
    (x : X p.O u v w i n) (a : Dir p d) (j1 : jump p.O (n+d))
    (g : Good p u T (n+d) (i+wt u d))
    (l : n+d≤T) (ne : d≠p.b) : Bend p n d :=
  Classical.byContradiction fun no => ne (earlyStraight r zone.1 x a j1 g l no).1

theorem closeChildren (r : Order p.a p.b p.c u v w) (zone : p.Zone)
    (wide : p.a+p.c≤L) (x : X p.O u v w i n)
    (a : Dir p d) (j1 : jump p.O (n+d)) (y : Good p u T (n+d) (i+wt u d))
    (c : Dir p f) (j3 : jump p.O (n+f)) (g : Good p u T (n+f) (i+wt u f))
    (l : n≤T) :
    Near p u T L (radius p u) (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  have := radMin p u
  have := a.le
  have := c.le
  have := p.hb
  by_cases ne : d=f
  · subst f
    obtain ⟨z,h⟩ := y.bounded (L:=L) (by omega) (by omega)
    exact ⟨z,z,h,h,by omega,by omega⟩
  by_cases x1 : T<n+d
  · by_cases x2 : T<n+f
    · have := wt_unit u d
      have := wt_unit u f
      exact ⟨_,_,.stop x1 (by omega),.stop x2 (by omega),by omega,by omega⟩
    exact (oneLate r zone (L:=L) (by omega) x c j3 g a (by omega) x1).flip.1
  by_cases x2 : T<n+f
  · exact oneLate r zone (by omega) x a j1 y c (by omega) x2
  by_cases h : d≠p.b ∧ f≠p.a
  · exact earlyWindow r zone wide x a j1 (prefer r zone x a j1 y (by omega) h.1)
      c j3 g (by omega) (by omega) h.2 ne
  exact (earlyWindow r zone wide x c j3 (prefer r zone x c j3 g (by omega) (by omega))
    a j1 y (by omega) (by omega) (by omega) (Ne.symm ne)).flip.1

def Dye (p : Play) (u v w T L : Nat) (R : Int) (P : Int → Prop) :=
  ∀ i j, Slice p.O u v w (T+1) L i → Slice p.O u v w (T+1) L j →
    i≤j+R → j≤i+R → (P i ↔ P j)

theorem Hit.inSlice (r : Order p.a p.b p.c u v w) (h : Hit p u T L n i z)
    (x : X p.O u v w i n) : Slice p.O u v w (T+1) L z := by
  induction h with
  | stop t l => exact ⟨_,t,by omega,x⟩
  | step a h _ ih => exact ih (a.step r x h)

theorem Hit.late {P : Int → Prop} (r : Order p.a p.b p.c u v w)
    (h : Hit p u T L n i z) (x : X p.O u v w i n) (l : T<n)
    (dye : Dye p u v w T L (radius p u) P) : P z ↔ P i := by
  induction h with
  | stop => exact Iff.rfl
  | @step n d j z1 a h t ih =>
    have y := a.step r x h
    have := t.limit
    have := wt_unit u d
    have := radMin p u
    exact (ih y (by omega)).trans (dye _ _ ⟨_,by omega,by omega,y⟩
      ⟨_,l,by omega,x⟩ (by omega) (by omega))

theorem monoWindow {P : Int → Prop} (r : Order p.a p.b p.c u v w)
    (zone : p.Zone) (wide : p.a+p.c≤L) (dye : Dye p u v w T L (radius p u) P)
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
    · exact (k.late r y g dye).trans (k'.late r y g dye).symm
    cases k with
    | stop => omega
    | @step _ d _ _ a j1 t1 =>
      cases k' with
      | stop => omega
      | @step _ f _ _ c j3 t2 =>
        obtain ⟨r1,r2,h1,h2,y1,y2⟩ :=
          closeChildren r zone wide y a j1 t1.good c j3 t2.good (by omega)
        have := a.pos
        have := c.pos
        have p1 := a.step r y j1
        have p2 := c.step r y j3
        have i1 := ih (h-1) (by omega) _ (by omega) _ p1 _ _ t1 h1
        have i2 := ih (h-1) (by omega) _ (by omega) _ p2 _ _ h2 t2
        exact i1.trans ((dye _ _ (h1.inSlice r p1) (h2.inSlice r p2) y1 y2).trans i2)

theorem atRoot (o : Nat → Prop) (u v w L : Nat) (r : 1≤R) :
    Mesh R (Slice o u v w 0 L) := by
  intro i j a c t
  obtain ⟨n,_,h,x⟩ := a
  obtain ⟨m,_,k,y⟩ := c
  by_cases l : i<0
  · obtain ⟨z,v,g⟩ := x.cross (i+1) (by omega)
    exact ⟨i+1,⟨_,by omega,by omega,g⟩,by omega,by omega,by omega⟩
  obtain ⟨z,v,g⟩ := y.cross (i+1) (by omega)
  exact ⟨i+1,⟨_,by omega,by omega,g⟩,by omega,by omega,by omega⟩

theorem allWindows (r : Order p.a p.b p.c u v w) (zone : p.Zone)
    (wide : p.a+p.c≤L) (s : Nat) :
    Mesh (radius p u) (Slice p.O u v w s L) := by
  cases s with
  | zero => exact atRoot _ _ _ _ _ (by have := radMin p u;omega)
  | succ T =>
    intro i j x y l
    obtain ⟨k,⟨z,t⟩,m⟩ := lowPoint (fun k => Slice p.O u v w (T+1) L k ∧ i<k) i
      (fun _ e => by omega) ⟨_,y,l⟩
    have le := m j ⟨y,l⟩
    refine ⟨k,z,t,le,?_⟩
    apply Int.le_of_not_gt
    intro no
    have dye : Dye p u v w T L (radius p u) (fun a => a≤i) := by
      intro m1 m2 a b g f
      by_cases e : m1≤i
      · have : m2≤i := Int.le_of_not_gt fun h => by have := m m2 ⟨b,h⟩;omega
        exact iff_of_true e this
      have : ¬m2≤i := fun h => by have := m m1 ⟨a,by omega⟩;omega
      exact iff_of_false e this
    have z1 := monoWindow r zone wide dye .root _ _ (ofSlice r x) (ofSlice r y)
    exact (Int.not_le.mpr l) (z1.mp (Int.le_refl _))

end Wedge.Lift.Merge
