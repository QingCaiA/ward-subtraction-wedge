import Project

namespace Wedge.Play
variable (w : Play)

def readMore (x : w.Board) (n : Nat) : w.Board :=
  Nat.rec x (fun _ y => w.advance y) n

def signal (x : w.Board) (d : Nat) := w.readCell (w.readMore x d) 0 = 0

def clearPair (x : w.Board) (D e : Nat) : Prop :=
  ∀ i, i < w.c+e → ¬ (w.signal x i ∧ w.signal x (i+(D-e)))

theorem signalPath (n d : Nat) :
    w.signal (w.path n) d ↔ w.O (n+d) := by
  have := w.hc
  have e : w.readMore (w.path n) d = w.path (n+d) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      change w.advance (w.readMore (w.path n) d) = _
      rw [ih,w.orbitStep,Nat.add_assoc]
  unfold signal
  rw [e,w.pathRead _ _ (by omega),Nat.add_zero]
  rfl

theorem pairScan {l m e p q n : Nat} (L : MoveLaw w.O l m e)
    (s : e < l+m) (k : 0 < p) (per : Period w.O q p) (late : q ≤ n) :
    w.clearPair (w.path n) (l+m) e ↔ Period w.O n (l+m) := by
  have pos : 0 < l+m := by omega
  unfold clearPair
  simp only [w.signalPath]
  constructor
  · intro h
    apply loss_extend w.ha w.hb w.hc
    intro i a b
    apply propext
    constructor
    · intro z
      apply Classical.byContradiction
      intro x
      have u := L.noDefect (by omega) k (per.later (by omega : q ≤ i))
      have y : w.O (i+e) := Classical.byContradiction fun v => u ⟨z,x,v⟩
      apply h (i+e-n) (by omega)
      rwa [show n+(i+e-n)=i+e by omega,show n+(i+e-n+(l+m-e))=i+(l+m) by omega,
        and_iff_right y]
    · intro z
      apply (L.splitPair _ z).mpr
      rintro ⟨_,y⟩
      apply h (i-n) (by omega)
      rw [show n+(i-n)=i by omega,show n+(i-n+(l+m-e))=i+(l+m)-e by omega]
      exact ⟨z,y⟩
  · rintro t i _ ⟨x,y⟩
    have u := (L.splitPair _ x).mp ((Iff.of_eq (t (n+i) (by omega))).mpr x)
    exact u ⟨by omega,by rwa [show n+i+(l+m)-e=n+(i+(l+m-e)) by omega]⟩

def sumTest (x : w.Board) (d : Nat) : Prop :=
  ∀ i, i < w.c → w.signal x (i+d) = w.signal x i

theorem lateTest {p q Q : Nat} (e : Exact w.a w.b w.c p q Q) {n d : Nat}
    (hn : q ≤ n) (hd : 0 < d) : w.sumTest (w.path n) d ↔ p ∣ d := by
  have T : Period w.O n d ↔ p ∣ d := by rw [(show Period w.O n d ↔ _ from (e.2 n d hd).1), and_iff_left hn]
  unfold sumTest
  simp only [w.signalPath]
  rw [← T]
  constructor
  · intro H
    apply loss_extend w.ha w.hb w.hc
    intro i a b
    have r := H (i-n) (by omega)
    rw [show n+(i-n+d)=i+d by omega,show n+(i-n)=i by omega] at r
    exact r
  · intro r i _
    rw [← Nat.add_assoc,r _ (by omega)]

theorem threeScans (s : w.Zone) {p q Q : Nat} (e : Exact w.a w.b w.c p q Q)
    {n : Nat} (hn : q ≤ n) :
    (w.clearPair (w.path n) (w.a+w.b) w.c ↔ p ∣ w.a+w.b) ∧
    (w.clearPair (w.path n) (w.a+w.c) w.b ↔ p ∣ w.a+w.c) ∧
    (w.clearPair (w.path n) (w.b+w.c) w.a ↔ p ∣ w.b+w.c) := by
  have := w.ha
  have := w.hb
  have := w.hc
  unfold Zone Narrow at s
  have per : Period w.O q p := ((e.2 q p e.1).1).mpr ⟨Nat.dvd_refl _,Nat.le_refl _⟩
  have eq (d : Nat) (hd : 0 < d) : Period w.O n d ↔ p ∣ d := by
    change Period (loss w.a w.b w.c) n d ↔ _
    rw [(e.2 n d hd).1,and_iff_left hn]
  exact ⟨(w.pairScan w.lawO (by omega) e.1 per hn).trans (eq _ (by omega)),
    (w.pairScan w.lawO.rot.rot.swap (by omega) e.1 per hn).trans (eq _ (by omega)),
    (w.pairScan w.lawO.rot (by omega) e.1 per hn).trans (eq _ (by omega))⟩

end Wedge.Play
