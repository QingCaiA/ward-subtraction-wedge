import WindowBands

namespace Wedge.Param
open Lift Lift.Merge

variable (w : Param)

def base := w.k*w.H
def lit (i : Nat) := w.play.O (w.base+i)
def pattern (i : Nat) := (w.P-1-i)%w.W<w.x
def portal (i : Nat) := (w.x≤i ∧ i<w.r-w.x) ∨ (w.r≤i ∧ i<w.W)
def notch (i : Nat) := w.r-w.x≤i ∧ i<w.x
def seedAt (i : Nat) := if i<w.x then w.base+i-w.b else w.base+i
def anchor (i : Nat) := w.portal i ∨ w.notch i
def depth := min w.x (w.r-w.x)
def shiftView : View := ⟨w.play,w.W,by
  change w.W≤w.a
  have := w.geometry
  have := w.zone.1.1.2
  change 2*(w.c-w.b)<w.a at this
  omega⟩
def blink (i : Nat) := w.shiftView.diff (w.base+i)

theorem baseLarge : w.W≤w.base := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.hy
  have := Nat.le_mul_of_pos_left w.H (by have := w.hk;omega : 0<w.k)
  unfold base
  omega

theorem atStart (i : Nat) (h : i<w.W) :
    w.pattern i ↔ w.r-w.x≤i ∧ i<w.r := by
  have := w.size
  have := w.hr
  have := w.ht
  have := w.hy
  have t := w.strip w.L (w.P-1-i) w.multiple
  unfold pattern
  by_cases e : i<w.r
  · rw [t.1 (by omega) (by omega)]
    omega
  rw [t.2 (by omega) (by omega)]
  omega

theorem repeats (i : Nat) (l : w.W≤i) (h : i<w.P) : w.pattern (i-w.W) ↔ w.pattern i := by
  unfold pattern
  rw [show w.P-1-(i-w.W)=w.P-1-i+w.W by omega,Nat.add_mod_right]

theorem lastStrip (i : Nat) (h : i<w.W) :
    w.pattern (w.a+i-w.W) ↔ i<w.x := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.hy
  unfold pattern
  rw [show w.P-1-(w.a+i-w.W)=w.W+w.x-1-i by omega]
  by_cases e : w.x≤i
  · rw [Nat.mod_eq_of_lt (by omega : w.W+w.x-1-i<w.W)]
    omega
  rw [show w.W+w.x-1-i=w.x-1-i+w.W by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : w.x-1-i<w.W)]
  omega

theorem stripA (i : Nat) (h : i<w.a) : w.lit i ↔ ¬w.pattern i := by
  have := w.geometry
  have := w.size
  have := w.ht
  have := w.hr
  have := w.hx
  have t := w.strip w.L (w.P-1-i) w.multiple
  change nim w.a w.b w.c (w.k*w.H+i)=0 ↔ _
  rw [w.atA (t:=w.P-1-i) (by omega)]
  unfold flashA growA gap U pattern
  grind (splits := 35) -ring only

theorem stripB (i : Nat) (h : i<w.P) :
    w.lit (w.a+i) ↔ w.x≤i ∧ w.pattern i := by
  have := w.geometry
  have := w.size
  have := w.ht
  have := w.hr
  have := w.hy
  change nim w.a w.b w.c (w.k*w.H+(w.a+i))=0 ↔ _
  by_cases f : i<w.x
  · rw [w.atA (t:=w.x-1-i) (by omega),w.atStart _ (by omega)]
    unfold flashA growA gap
    grind (splits := 20) -ring only
  rw [w.atB (t:=w.P+w.x-1-i) (by omega) (by omega)]
  unfold flashB gap V pattern
  rw [show w.P+w.x-1-i-w.x=w.P-1-i by omega]
  grind (splits := 20) -ring only

theorem stripC (i : Nat) (h : i<w.W) :
    w.lit (w.b+i) ↔ w.x≤i ∧ w.pattern i := by
  have := w.geometry
  have := w.size
  have := w.ht
  have := w.hr
  have := w.hy
  change nim w.a w.b w.c (w.k*w.H+(w.b+i))=0 ↔ _
  by_cases f : i<w.x
  · rw [w.atB (t:=w.x-1-i) (by omega) (by omega),w.atStart _ h]
    unfold flashB gap
    grind (splits := 20) -ring only
  rw [w.atC (t:=w.P+w.y-1-i) (by omega) (by omega)]
  unfold flashC Z pattern
  rw [show w.P+w.y-1-i-w.y=w.P-1-i by omega]
  grind (splits := 20) -ring only

theorem beforeBase (i : Nat) (h : i<w.W) :
    w.play.O (w.base+i-w.W) ↔ i<w.x := by
  have := w.geometry
  have := w.size
  have := w.hk
  have := w.ht
  have := w.hr
  have := w.hy
  have := w.hx
  have e : w.k*w.H=(w.k-1)*w.H+w.H := by
    rw [← Nat.succ_mul,show (w.k-1).succ=w.k by omega]
  change nim w.a w.b w.c (w.k*w.H+i-w.W)=0 ↔ _
  rw [w.formula _ (by rw [Nat.succ_mul];omega),e,
    show (w.k-1)*w.H+w.H+i-w.W=(w.k-1)*w.H+(w.H+i-w.W) by omega,w.read_word _ _ (by omega)]
  have roweq : w.row (w.k-1)=w.seam := by unfold row;grind only
  rw [roweq]
  unfold readRow block
  rw [ite_eq_right (by omega),ite_eq_right (by omega),
    show w.H-1-(w.H+i-w.W)=w.W-1-i by omega]
  unfold seam seamC growC Z
  simp only
  rw [Nat.mod_eq_of_lt (by omega : w.W-1-i-w.y<w.W)]
  unfold gap
  grind (splits := 40) -ring only

theorem notchLinks {i : Nat} (z : w.notch i) :
    w.b≤w.base ∧ w.shiftView.diff (w.base+i-w.b) ∧
    w.shiftView.diff (w.base+i-w.b+w.a) := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.ht
  have := w.hx
  have := w.hy
  have := w.hk
  unfold notch at z
  have e : w.k*w.H=(w.k-1)*w.H+w.H := by
    rw [← Nat.succ_mul,show (w.k-1).succ=w.k by omega]
  have step (j : Nat) (l : w.P≤j) (h : j<2*w.P) :
      w.play.O ((w.k-1)*w.H+j) ↔ w.growB (w.L-w.W) (2*w.P-1-j)=0 := by
    change nim w.a w.b w.c ((w.k-1)*w.H+j)=0 ↔ _
    rw [w.formula _ (by rw [Nat.succ_mul,e];omega),w.read_word _ _ (by omega)]
    have roweq : w.row (w.k-1)=w.seam := by unfold row;grind only
    rw [roweq]
    unfold readRow block
    rw [ite_eq_right (by omega),ite_eq_left h]
    rfl
  have at0 : w.play.O (w.base+i-w.b) := by
    unfold base
    rw [e,show (w.k-1)*w.H+w.H+i-w.b=(w.k-1)*w.H+(w.a+w.W+i) by omega,
      step _ (by omega) (by omega)]
    unfold growB V
    have hd : w.W ∣ w.L-w.W := Nat.dvd_sub w.multiple (Nat.dvd_refl _)
    have := (w.strip _ (2*w.P-1-(w.a+w.W+i)-w.x) hd).1 (by omega) (by omega)
    grind (splits := 20) -ring only
  have old1 : w.play.O (w.base+i-w.b+w.a-w.W) := by
    unfold base
    rw [e,show (w.k-1)*w.H+w.H+i-w.b+w.a-w.W=(w.k-1)*w.H+(2*w.a+i) by omega,
      step _ (by omega) (by omega)]
    unfold growB V
    rw [Nat.mod_eq_of_lt (by omega : 2*w.P-1-(2*w.a+i)-w.x<w.W)]
    grind (splits := 20) -ring only
  have old0 : ¬w.play.O (w.base+i-w.b-w.W) := by
    intro g
    apply w.play.lawO.push _ g
    rwa [show w.base+i-w.b-w.W+w.play.a=w.base+i-w.b+w.a-w.W by
      change w.base+i-w.b-w.W+w.a=_;unfold base;omega]
  have nb : w.b≤w.base := by unfold base;omega
  have ls : w.W≤w.base+i-w.b+w.a := by omega
  refine ⟨nb,?_,?_⟩
  · change w.play.O _ ≠ (w.W≤_ ∧ w.play.O _)
    intro f
    exact old0 ((Iff.of_eq f).mp at0).2
  change w.play.O _ ≠ (w.W≤_ ∧ w.play.O _)
  intro f
  exact w.play.lawO.push _ at0 ((Iff.of_eq f).mpr ⟨ls,old1⟩)

end Wedge.Param
