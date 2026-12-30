import TipCount

namespace Wedge.Play
open Road
def outer (g : Play) := Link g.O g.c g.a g.b
variable {g : Play} {n : Nat}

theorem outerZ (z : g.Zone) : g.outer n ↔ g.mark g.c g.a g.b n := by
  have := g.ha
  unfold Zone Narrow at z
  unfold outer Link mark
  rw [show (↑n:Int)+g.a+g.b-g.c=↑(n+(g.a+g.b-g.c)) by omega]
  simp only [Lift.nowZ]

theorem outerBack (z : g.Zone) (h : g.outer n) (l : g.c≤n) :
    ∃ i, i<n ∧ g.outer i ∧ Step g.O g.c g.a g.b i n ∧
      (n=i+(g.c+g.a) ∨ n=i+(g.c+g.b)) := by
  have := g.ha
  have := g.hb
  have := g.hc
  have m := g.threeParents (t:=n) (d:=g.c) (e:=g.a) (f:=g.b)
    (.inl ⟨rfl,rfl,rfl⟩) (by omega) ((outerZ z).mp h)
  rcases m with u|u|⟨_,r⟩
  · have := g.nonnegZ u.1
    have e : n=n-(g.c+g.a)+(g.c+g.a) := by omega
    refine ⟨_,by omega,(outerZ z).mpr ?_,⟨h,.inl e⟩,.inl e⟩
    rwa [show (↑(n-(g.c+g.a)):Int)=n-g.c-g.a by omega]
  · have := g.nonnegZ u.1
    have e : n=n-(g.c+g.b)+(g.c+g.b) := by omega
    refine ⟨_,by omega,(outerZ z).mpr ?_,⟨h,.inr (.inl e)⟩,.inr e⟩
    rwa [show (↑(n-(g.c+g.b)):Int)=n-g.c-g.b by omega]
  exact False.elim ((g.noRect z.1 _).2 r)

end Wedge.Play

namespace Wedge.Param
open Road

variable (w : Param)

def sourceC (i : Nat) := w.x≤i ∧ i<w.W ∧ (i<w.r-w.x ∨ w.r≤i)
def classC := Nat.gcd (w.a+w.c) (w.b+w.c)

theorem initialOuter (n : Nat) (h : w.play.outer n) (l : n<w.c) : n<w.W := by
  obtain ⟨ha,hb,hc,_,hx,hw,_,_⟩ := w.geometry
  have hh := w.zone.1.1.2
  change 2*(w.c-w.b)<w.a at hh
  have := w.hy
  have := w.size
  obtain ⟨u,v⟩ := h
  change loss w.a w.b w.c n at u
  change loss w.a w.b w.c (n+(w.a+w.b-w.c)) at v
  have a := Ledger.firstLoss (law ha (by omega) hc) hb hc hh (by omega)
  rw [a _ (by omega)] at u v
  omega

theorem outerFirst (i : Nat) (l : i<w.x) : ¬w.play.outer (i+(w.c+w.a)) := by
  obtain ⟨ha,hb,hc,_,hx,hw,_,_⟩ := w.geometry
  have hh := w.zone.1.1.2
  change 2*(w.c-w.b)<w.a at hh
  have := w.hy
  have := w.size
  intro t
  have y := t.2
  change loss w.a w.b w.c (i+(w.c+w.a)+(w.a+w.b-w.c)) at y
  rw [Ledger.firstLoss (law ha (by omega) hc) hb hc hh (by omega) _ (by omega)] at y
  omega

theorem outerSide (j i : Nat) (h : j+1<w.k) (l : i<w.r) :
    ¬w.play.outer (j*w.H+i+(w.c+w.b)) := by
  have := w.geometry
  have := w.size
  have := w.hy
  have := w.ht
  have lt := Nat.mul_le_mul_right w.H (show j+1≤w.k by omega)
  have eq : j*w.H+i+(w.c+w.b)=(j+1)*w.H+(w.P+i) := by
    rw [Nat.succ_mul];omega
  intro a
  have z := a.1
  change nim w.a w.b w.c _=0 at z
  rw [eq,w.formula _ (by rw [Nat.succ_mul w.k];omega),w.read_word _ _ (by omega)] at z
  unfold readRow block at z
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at z
  have zero (m : Nat) (b : m+w.W≤w.L) : w.growB m (2*w.P-1-(w.P+i))≠0 := by
    unfold growB
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    decide
  have lm : (j+1)*w.W+w.W≤w.L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w.W h
  unfold row at z
  split at z
  · exact zero _ lm z
  exact zero (w.L-w.W) (by omega) z

theorem outerFlash (i : Nat) (lo : w.r-w.x≤i) (hi : i<w.r) :
    ¬w.play.outer (w.base+i) ∧ ¬w.play.outer (w.base+(w.P+i)) := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.ht
  have := w.hy
  have x := (w.atStart i (by omega)).mpr ⟨lo,hi⟩
  have v : ¬w.pattern (w.x+i) := by
    have z : w.P-1-(w.x+i)=w.L-w.W+(w.W+w.r-1-w.x-i) := by omega
    have t := (w.strip (w.L-w.W) (w.P-1-(w.x+i))
      (Nat.dvd_sub w.multiple (Nat.dvd_refl _))).1
    unfold pattern
    rw [t (by omega) (by omega)]
    omega
  refine ⟨fun g => (w.stripA i (by omega)).mp g.1 x,?_⟩
  intro g
  have z := g.1
  rw [show w.P+i=w.a+(w.x+i) by omega] at z
  exact v ((w.stripB (w.x+i) (by omega)).mp z).2

end Wedge.Param
