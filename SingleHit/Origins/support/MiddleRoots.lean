import MarkRoad

namespace Wedge.Play
open Road

def central (g : Play) := Link g.O g.b g.a g.c

variable {g : Play} {n : Nat}

theorem centralZ :
    g.central n ↔ g.mark g.b g.a g.c n := by
  have := g.ha
  have := g.hb
  have := g.hc
  unfold central Link mark
  rw [show (↑n:Int)+g.a+g.c-g.b=↑(n+(g.a+g.c-g.b)) by omega]
  simp only [Lift.nowZ]

theorem centralBack (z : g.Zone) (h : g.central n) (l : g.b≤n) :
    ∃ i, i<n ∧ g.central i ∧ Step g.O g.b g.a g.c i n ∧
      (n=i+(g.b+g.a) ∨ n=i+(g.b+g.c) ∨ (n=i+2*g.b ∧ g.middle4 i)) := by
  have := g.ha
  have := g.hb
  have := g.hc
  have m := g.threeParents (t:=n) (d:=g.b) (e:=g.a) (f:=g.c)
    (.inr (.inl ⟨rfl,rfl,rfl⟩)) (by omega) (centralZ.mp h)
  rcases m with u|u|⟨u,r⟩
  · have := g.nonnegZ u.1
    have e : n=n-(g.b+g.a)+(g.b+g.a) := by omega
    refine ⟨_,by omega,centralZ.mpr ?_,⟨h,.inl e⟩,.inl e⟩
    rwa [show (↑(n-(g.b+g.a)):Int)=n-g.b-g.a by omega]
  · have := g.nonnegZ u.1
    have e : n=n-(g.b+g.c)+(g.b+g.c) := by omega
    refine ⟨_,by omega,centralZ.mpr ?_,⟨h,.inr (.inl e)⟩,.inr (.inl e)⟩
    rwa [show (↑(n-(g.b+g.c)):Int)=n-g.b-g.c by omega]
  have := g.nonnegZ u.1
  let i := n-2*g.b
  have ei : (i:Int)=n-2*(g.b:Int) := by unfold i;omega
  have e : n=i+2*g.b := by omega
  have t : g.middle4 i := (middleInt z).mpr (by rwa [ei])
  have z1 := z
  unfold Zone Narrow at z1
  refine ⟨i,by omega,centralZ.mpr (by rwa [ei]),⟨h,.inr (.inr ⟨e,?_,?_⟩)⟩,.inr (.inr ⟨e,t⟩)⟩
  · intro a
    apply g.lawO.rot.rot.push _ t.1.2.1
    rw [show i+(g.a+g.b-g.c)+g.c=i+(g.b+g.a) by omega]
    exact a.1
  intro a
  apply g.lawO.push _ t.1.2.2
  rw [show i+(g.b+g.c-g.a)+g.a=i+(g.b+g.c) by omega]
  exact a.1

end Wedge.Play

namespace Wedge.Param
open Road

variable (w : Param)

def track (j i : Nat) := j*(w.a+w.b)+(w.a-w.W)+i

theorem initTrack (n : Nat) (m : w.play.central n) (l : n<w.b) :
    ∃ i, i<w.x ∧ n=w.track 0 i := by
  obtain ⟨ha,hb,hc,_,hx,hw,_,_⟩ := w.geometry
  have hh := w.zone.1.1.2
  change 2*(w.c-w.b)<w.a at hh
  have := w.hy
  have := w.size
  obtain ⟨u,v⟩ := m
  change loss w.a w.b w.c n at u
  change loss w.a w.b w.c (n+(w.a+w.c-w.b)) at v
  have h := Ledger.firstLoss (law ha (by omega) hc) hb hc hh (by omega)
  rw [h _ (by omega)] at u v
  refine ⟨n-(w.a-w.W),by omega,?_⟩
  unfold track
  rw [Nat.zero_mul]
  omega

theorem trackEq (j i : Nat) (l : j<w.k) :
    w.track j i=j*w.H+(w.a-(j+1)*w.W+i) := by
  have z : w.H=w.a+w.b+w.W := by have := w.geometry;omega
  have k := Nat.mul_le_mul_right w.W (show j+1≤w.k by omega)
  have t : w.k*w.W+w.r=w.P := w.eq.symm
  have := w.hr
  have := w.geometry
  rw [z,Nat.mul_add,Nat.succ_mul] at *
  unfold track
  omega

theorem trackLast (i : Nat) :
    w.track (w.k-1) i=(w.k-1)*w.H+(w.r-w.x+i) := by
  have := w.hk
  have := w.hr
  have := w.geometry
  have : w.P=w.k*w.W+w.r := w.eq
  rw [w.trackEq _ _ (by omega),Nat.sub_add_cancel (by omega : 1≤w.k)]
  omega

theorem trackNoSquare (j i : Nat) (l : j+1<w.k) (h : i<w.x) :
    ¬w.play.middle4 (w.track j i) := by
  intro m
  have g := Play.middlePhase w.zone.1 m
  change w.track j i%(w.a+w.c)<w.c-w.b at g
  have := w.geometry
  have := w.hr
  have k := Nat.mul_le_mul_right w.W (show j+1+1≤w.k by omega)
  have : w.P=w.k*w.W+w.r := w.eq
  rw [Nat.succ_mul (j+1)] at k
  rw [w.trackEq _ _ (by omega),← w.geometry.2.2.2.2.2.2.2, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (by omega)] at g
  omega

end Wedge.Param
