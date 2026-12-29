import Crossing

namespace Wedge.Play
variable (w : Play)

theorem noAxis (s : w.Zone) (j : Int)
    (l : w.Z (j+w.a-w.b)) (r : w.Z (j+w.b-w.a)) (z : w.Z (j+w.c)) :
    ¬w.Z (j-w.c) := by
  intro x
  apply (w.noRect s.1 (j-w.c)).2
  unfold Rect
  rw [Int.sub_add_cancel,show j-w.c+2*(w.c:Int)=j+w.c by omega]
  exact ⟨x,l,r,z⟩

theorem uSupport (s : w.Zone) (y : Int) (T : w.Z y)
    (U : w.Z (y+w.a+w.c-w.b)) (R : w.Z (y+w.c-w.a)) :
    w.Z (y-w.a-w.c) ∧ w.Z (y+w.c-w.b-w.b) ∧ ¬w.Z (y-2*w.a-w.b) := by
  have := w.ha
  have := w.hb
  have := w.hc
  have N := w.nonnegZ T
  have m : w.Mix w.c w.b := .inr ⟨rfl,rfl⟩
  have G := s
  unfold Zone Narrow at G
  have A : w.a ≤ y := by
    apply Classical.byContradiction
    intro x
    have r := w.shortZ (t:=y+w.a+w.c-w.b) U
    have p : w.Z (y+w.c-w.a-w.b) := by
      rw [w.zLaw (by omega)]
      exact ⟨fun z => by have := w.nonnegZ z;omega,fun z => by have := w.nonnegZ z;omega,
        fun z => by have := w.nonnegZ z;omega⟩
    exact w.zEx R (by omega) p
  have L := w.backPair s m A T U
  have l := w.nonnegZ L
  have B := w.zBack (i:=y+w.c-w.b) (by omega) (w.zEx U (by omega))
  have b := (B.resolve_left (w.zEx R (by omega))).resolve_right (w.zEx T (by omega))
  refine ⟨L,b,?_⟩
  intro S
  have D := w.zBack (i:=y+w.c-w.a-w.b) (by omega) (w.zEx R (by omega))
  exact D.elim (w.zEx S (by omega)) (fun h => h.elim (w.zEx b (by omega)) (w.zEx S (by omega)))

theorem uTwo (s : w.Zone) (y : Int) :
    w.Z y → w.Z (y+w.a+w.c-w.b) → w.Z (y+w.c-w.a) → w.Z (y-2*w.a) := by
  have := w.ha
  have := w.hb
  have := w.hc
  suffices ∀ n : Nat, ∀ i : Int, i < n →
      w.Z i → w.Z (i+w.a+w.c-w.b) → w.Z (i+w.c-w.a) → w.Z (i-2*w.a) from
    this (y.toNat+1) y (by omega)
  intro n
  induction n with
  | zero => intro i hi g;have := w.nonnegZ g;omega
  | succ n ih =>
    intro i hi T U R
    obtain ⟨L,B,E⟩ := w.uSupport s i T U R
    have h := w.nonnegZ L
    apply Classical.byContradiction
    intro j
    have F := w.zBack (i:=i-2*w.a) (by omega) j
    have X := F.resolve_right (fun r => r.elim E (w.zEx L (by omega)))
    have C := w.zBack (i:=i+w.c-2*w.a) (by omega) (w.zEx R (by omega))
    have j' : ¬w.Z (i+w.c-2*w.a-w.c) := by rwa [show i+w.c-2*w.a-w.c=i-2*w.a by omega]
    have Y := (C.resolve_left (w.zEx X (by omega))).resolve_right j'
    by_cases b : w.Z (i-w.a-w.b)
    · have Z := ih (i-w.a-w.b) (by omega) b
        (by rwa [show i-w.a-w.b+w.a+w.c-w.b=i+w.c-w.b-w.b by omega])
        (by rwa [show i-w.a-w.b+w.c-w.a=i+w.c-2*w.a-w.b by omega])
      exact w.zEx Z (by omega) X
    have D := w.zBack (i:=i-w.a-w.b) (by omega) b
    have S := (D.resolve_left (by rwa [show i-w.a-w.b-w.a=i-2*w.a-w.b by omega])).resolve_right
      (w.zEx L (by omega))
    have k := w.nonnegZ S
    have W := w.zBack (i:=i-2*w.a-w.b) (by omega) E
    have V := (W.resolve_left (w.zEx X (by omega))).resolve_left (w.zEx S (by omega))
    apply w.noAxis s (i-2*w.a-w.b) _ _ _ V
    · rwa [show i-2*w.a-w.b+w.a-w.b=i-w.a-w.b-w.b by omega]
    · rwa [show i-2*w.a-w.b+w.b-w.a=i-2*w.a-w.a by omega]
    · rwa [show i-2*w.a-w.b+w.c=i+w.c-2*w.a-w.b by omega]

end Wedge.Play
