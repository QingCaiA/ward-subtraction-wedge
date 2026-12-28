import Blocks

namespace Wedge.Play
variable (w : Play)

def hue (o : Bool) (x : Nat) := if o then if x = 0 then 1 else 0 else x

def label (o : Bool) (s : w.Board) :=
  digits (fun j => hue o (w.readCell s j)) 4 w.c

def bits := 2*w.c

noncomputable def front (o : Bool) := mass w.advance (w.label o) w.bits w.seed
noncomputable def stable := leap w.advance w.bits w.seed
noncomputable def back (o : Bool) := mass w.advance (w.label o) w.bits w.stable

noncomputable def candidate := w.back true
noncomputable def onset (o : Bool) := w.front o - w.candidate

theorem cellBound (o : Bool) (s : w.Board) (j : Nat) : hue o (w.readCell s j) < 4 := by
  have e : w.readCell s j < 4 := by
    unfold readCell
    split
    · exact Fin.isLt _
    · omega
  unfold hue;split
  · split <;> omega
  · exact e

theorem codeBound (o : Bool) (i : Nat) : w.label o (w.path i) < 2^w.bits := by
  unfold bits label
  rw [Nat.pow_mul]
  exact digits_lt _ _ _ (w.cellBound o _)

theorem labelEq (o : Bool) (n d : Nat) :
    w.label o (w.path (n+d)) = w.label o (w.path n) ↔
    echo (fun k => hue o (w.S k)) w.c n d := by
  constructor
  · intro h i lo hi
    have e := digits_eq _ _ _ _ (w.cellBound o _) (w.cellBound o _) h (i-n) (by omega)
    rw [w.pathRead _ _ (by omega),w.pathRead _ _ (by omega),show n+d+(i-n)=i+d by omega,
      show n+(i-n)=i by omega] at e
    exact e
  intro h
  unfold label
  suffices (fun j => hue o (w.readCell (w.path (n+d)) j)) =
      (fun j => hue o (w.readCell (w.path n) j)) by rw [this]
  funext j
  by_cases t : j < w.c
  · rw [w.pathRead _ _ t,w.pathRead _ _ t,show n+d+j=n+j+d by omega]
    exact h _ (by omega) (by omega)
  simp [readCell,t]

theorem signatureO {p q Q : Nat} (e : Exact w.a w.b w.c p q Q) :
    Signature (fun i => w.label true (w.path i)) q p := by
  intro i d hd
  have l := (e.2 i d hd).1
  change Period w.O i d ↔ _ at l
  change w.label true (w.path (i+d)) = w.label true (w.path i) ↔ _
  rw [w.labelEq, and_comm,← l]
  have u (n : Nat) :
      hue true (w.S (n+d)) = hue true (w.S n) ↔ w.O (n+d) = w.O n := by
    change hue true (w.S (n+d)) = hue true (w.S n) ↔ (w.S (n+d)=0) = (w.S n=0)
    simp only [hue,ite_true]
    by_cases x : w.S n=0 <;> by_cases y : w.S (n+d)=0 <;> simp [x,y]
  constructor
  · intro h
    exact loss_extend w.ha w.hb w.hc (fun j a b => (u j).mp (h j a b))
  exact fun h j a _ => (u j).mpr (h j a)

theorem signatureG {p q Q : Nat} (e : Exact w.a w.b w.c p q Q) :
    Signature (fun i => w.label false (w.path i)) Q p := by
  intro i d hd
  change w.label false (w.path (i+d)) = w.label false (w.path i) ↔ _
  rw [w.labelEq,and_comm,← (e.2 i d hd).2]
  exact full_shift _ _ _ _ _ w.ha w.hb w.hc

theorem project (s : w.Zone) {p q Q : Nat} (e : Exact w.a w.b w.c p q Q) :
    w.back true = p ∧ w.back false = p ∧ w.front true = q+p ∧ w.front false = Q+p ∧
    w.candidate = p ∧ w.onset true = q ∧ w.onset false = Q ∧ Q+p ≤ 2^w.bits := by
  have g := w.signatureG e
  obtain ⟨a,b⟩ := masses w.advance w.path w.orbitStep _ (w.signatureO e) e.1 (w.codeBound true)
  obtain ⟨c,d⟩ := masses w.advance w.path w.orbitStep _ g e.1 (w.codeBound false)
  have f := capacity g (w.codeBound false)
  unfold onset candidate front back stable
  rw [w.fromSeed s,a,b,c,d]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by omega,by omega,f⟩

end Wedge.Play
