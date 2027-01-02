import Copies
namespace Wedge.Lift.Merge
open View
variable {g : View} {n m d e f : Nat}

theorem flipEdge (a : Dir g.game d) (x : g.diff n) (y : g.diff (n+d)) :
    g.game.O (n+d) ↔ ¬g.game.O n := by
  have s : g.side 0 g.gap := .inl ⟨rfl,rfl⟩
  have h := fun p => View.changeSide s.symm a p y
  have z := fun p => View.exclude (n:=n) (r:=0) a p
  rw [View.diffZ] at x
  have b (i : Nat) : g.Z i 0 ↔ g.game.O i := by unfold View.Z;rw [Int.natCast_zero,Int.sub_zero,nowZ]
  rw [← b,← b]
  grind only

theorem fillCross (s : Trio g.game d e f) (x : g.diff n) (y : g.diff m)
    (eq : n+f=m+d+e) (opp : g.game.O n ↔ ¬g.game.O m) : g.diff (n+f) := by
  obtain ⟨i,j,h,z,w⟩ := x.winner
  have t := View.sideZ h x z y opp
  have := DirMin s.three
  apply View.child h s.three z
  apply s.force (by unfold View.side at h;omega)
  · exact s.two.ex t (by omega)
  · exact s.one.ex t (by omega)
  rwa [show (↑(n+f):Int)-j-f=n-j by omega]

theorem fillFork (s : Trio g.game d e f) (x : g.diff n) (y : g.diff m)
    (eq : n+d=m+e) (z : g.diff (n+d)) : g.diff (n+d+f) := by
  obtain ⟨i,j,h,b,k⟩ := z.winner
  have u := View.sideZ h z b x ((flipEdge s.one x z))
  have v := View.sideZ h z b y (by rw [eq];exact flipEdge s.two y (eq ▸ z))
  have := DirMin s.three
  apply View.child h s.three b
  apply s.force (by unfold View.side at h;omega)
  · exact s.three.ex u (by omega)
  · exact s.three.ex v (by omega)
  rwa [show (↑(n+d+f):Int)-j-f=↑(n+d)-j by omega]

theorem onlyMiddle (sm : g.game.Narrow) (a : Dir g.game d) (x : g.diff n)
    (y : g.diff (n+d)) (z : g.diff (n+d+d)) (no : ¬g.bend n d) : d=g.game.b := by
  obtain ⟨i,j,h,k,_⟩ := x.winner
  have t := changeSide h a k y
  have r := changeSide h.symm a t z
  have B : g.game.Z ((n:Int)-i+2*d) := by
    rwa [show (n:Int)-i+2*d=↑(n+d+d)-i by omega]
  have aux (e f : Nat) (s : Trio g.game d e f) : g.game.Z ((n:Int)-i+d+e-f) := by
    have l := g.game.nonnegZ k
    apply Classical.byContradiction
    intro may
    have m : g.Z (n+d+e) i := by
      apply s.force (by omega)
      · exact s.two.ex k (by omega)
      · exact a.ex k (by omega)
      rwa [show (↑(n+d+e):Int)-i-f=n-i+d+e-f by omega]
    exact no ⟨e,s.two,s.de,child h.symm s.two t m⟩
  have := g.game.hb
  have := g.game.hc
  have s : Trio g.game g.game.a g.game.b g.game.c :=
    ⟨.inl rfl,.inr (.inl rfl),.inr (.inr rfl),by omega,by omega,by omega⟩
  rcases a with rfl|rfl|rfl
  · exact False.elim ((g.game.noRect sm _).1 ⟨k,aux _ _ s,aux _ _ s.rot.rot.swap,B⟩)
  · rfl
  exact False.elim ((g.game.noRect sm _).2 ⟨k,aux _ _ s.rot.rot,aux _ _ s.rot.swap,B⟩)

end Wedge.Lift.Merge
