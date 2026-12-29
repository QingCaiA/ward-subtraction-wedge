import Rect

namespace Wedge.Play
variable (w : Play)

theorem forwardTwo (size : w.Narrow) {q : Nat} (ab : Period w.O q (w.a+w.b))
    (n : Nat) (hn : q ≤ n) :
    w.O n ↔ ¬w.O (n+w.a) ∧ ¬w.O (n+w.b) := by
  have := w.ha
  have := w.hb
  have := w.hc
  unfold Narrow at size
  refine ⟨fun z => ⟨w.lawO.push n z,w.lawO.rot.push n z⟩,?_⟩
  rintro ⟨u,v⟩
  apply Classical.byContradiction
  intro nz
  have h : w.O (n+w.c) := Classical.byContradiction fun x =>
    w.future (by omega) ab n hn ⟨nz,u,v,x⟩
  let j := n+(w.a+w.b)
  have a : ¬w.O (j-w.a) := by rw [show j-w.a=n+w.b by unfold j;omega];exact v
  have b : ¬w.O (j-w.b) := by rw [show j-w.b=n+w.a by unfold j;omega];exact u
  have y : ¬w.O j := by unfold j;rw [ab _ hn];exact nz
  have z : w.O (j-w.c) := by
    rcases (w.lawO j).mp y with e|e|e
    · exact False.elim (a e.2)
    · exact False.elim (b e.2)
    · exact e.2
  have zz : w.O (j+w.c) := by
    rw [show j+w.c=n+w.c+(w.a+w.b) by unfold j;omega,ab _ (by omega)];exact h
  have e : ¬w.O (j+w.a) := by
    rw [show j+w.a=n+w.a+(w.a+w.b) by unfold j;omega,ab _ (by omega)];exact u
  have f : ¬w.O (j+w.b) := by
    rw [show j+w.b=n+w.b+(w.a+w.b) by unfold j;omega,ab _ (by omega)];exact v
  have c : w.c ≤ j := by unfold j;omega
  have l : w.O (j+w.a-w.b) := by
    have t := (w.lawO _).mp e
    have x := w.lawO.push _ z
    rw [Nat.add_sub_cancel,show j+w.a-w.c=j-w.c+w.a by omega] at t
    grind only
  have r : w.O (j+w.b-w.a) := by
    have t := (w.lawO _).mp f
    have x := w.lawO.rot.push _ z
    rw [Nat.add_sub_cancel,show j+w.b-w.c=j-w.c+w.b by omega] at t
    grind only
  apply (w.noRect size ((j:Int)-w.c)).2
  have L (i : Nat) (o : w.O i) : w.Z i := by unfold Z;rw [w.tag];exact o
  unfold Rect
  rw [← Int.ofNat_sub c,show (↑(j-w.c):Int)+w.c+w.a-w.b=↑(j+w.a-w.b) by omega,
    show (↑(j-w.c):Int)+w.c+w.b-w.a=↑(j+w.b-w.a) by omega,
    show (↑(j-w.c):Int)+2*(w.c:Int)=↑(j+w.c) by omega]
  exact ⟨L _ z,L _ l,L _ r,L _ zz⟩

theorem twoTest (size : w.Narrow) (q : Nat) :
    Period w.O q (w.a+w.b) ↔
    ∀ n, q ≤ n → (w.O n ↔ ¬w.O (n+w.a) ∧ ¬w.O (n+w.b)) := by
  refine ⟨fun per => w.forwardTwo size per,?_⟩
  intro law n hn
  have h := w.ha
  have k := w.hb
  have l := w.hc
  apply propext
  constructor
  · intro z
    have e := (w.lawO (n+(w.a+w.b)))
    rw [show n+(w.a+w.b)-w.a=n+w.b by omega,show n+(w.a+w.b)-w.b=n+w.a by omega] at e
    apply (law n hn).mpr
    grind only
  · intro z
    have s := w.lawO.splitPair n z
    rw [s]
    rintro ⟨_,m⟩
    have x := law (n+w.a+w.b) (by omega)
    have y := w.lawO.rot.rot.push _ m
    unfold Narrow at size
    rw [Nat.sub_add_cancel (by omega)] at y
    have a := law (n+w.b) (by omega)
    have b := law (n+w.a) (by omega)
    have N := (law n hn).mp z
    rw [show n+w.b+w.a=n+w.a+w.b by omega] at a
    rw [Nat.add_assoc] at x a b
    grind only
end Wedge.Play
