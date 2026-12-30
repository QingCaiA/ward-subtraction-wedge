import ChangeGraph
namespace Wedge.Lift.Merge

variable {g : View} {P : Nat → Prop} {n m d e f : Nat}

def TurnsReach (g : View) (P : Nat → Prop) (n : Nat) :=
  ∀ d, Dir g.game d → g.diff (n+d) → g.bend n d → ToGoal g P (n+d)

def SideReach (g : View) (P : Nat → Prop) (n : Nat) :=
  ∀ d e f m, Trio g.game d e f → g.diff (n+d+e) → g.diff m →
    n+d+e=m+f → (g.game.O (n+d+e) ↔ g.game.O n) → ToGoal g P (n+d+e)

theorem throughSide (s : Trio g.game d e f) (z : g.diff (n+d+e))
    (a : g.diff m) (l : n+d+e=m+f)
    (k : g.diff (n+d)) (h : TurnsReach g P (n+d)) : ToGoal g P (n+d+e) := by
  have j := fillFork s.rot k a l z
  exact h e s.two z ⟨d,s.one,Ne.symm s.de,j⟩

theorem acrossSide (s : Trio g.game d e f) (z : g.diff (n+d+e))
    (k : g.diff (n+f)) (x : g.diff n) (eq : g.game.O (n+d+e) ↔ g.game.O n) :
    g.diff (n+d+e+f) ∧ (g.game.O (n+d+e+f) ↔ g.game.O (n+f)) := by
  have t := flipEdge s.three x k
  have l := fillCross s z k (by omega) (by grind only)
  exact ⟨l,by rw [flipEdge s.three z l,t,eq]⟩

theorem carrySide (s : Trio g.game d e f) (z : g.diff (n+d+e))
    (k : g.diff (n+f)) (x : g.diff n) (eq : g.game.O (n+d+e) ↔ g.game.O n)
    (h : SideReach g P (n+f)) : ToGoal g P (n+d+e) := by
  obtain ⟨v,l⟩ := acrossSide s z k x eq
  refine .back s.three v ?_
  rw [show n+d+e+f=n+f+d+e by omega] at v l ⊢
  exact h d e f _ s v z (by omega) l

theorem goalBase (b : Goal g P) (k : P n) : TurnsReach g P n :=
  fun _ a j _ => .here (b.closed k a j)

theorem sideBase (b : Goal g P) (x : g.diff n) (k : P n) : SideReach g P n := by
  intro d e f m s z a l eq
  obtain ⟨i,j,p,q,ne,y,t⟩ := b.turn k
  rcases s.all p with rfl|rfl|rfl
  · exact .here (b.closed (b.closed k p y) s.two z)
  · rw [show n+d+i=n+i+d by omega] at z ⊢
    exact .here (b.closed (b.closed k p y) s.one z)
  obtain ⟨v,_⟩ := acrossSide s z y x eq
  refine .back p v (.here ?_)
  have w := b.closed (b.closed k p y) q t
  rcases s.all q with rfl|rfl|rfl
  · rw [show n+j+e+i=n+i+j+e by omega] at v ⊢
    exact b.closed w s.two v
  · rw [show n+d+j+i=n+i+j+d by omega] at v ⊢
    exact b.closed w s.one v
  contradiction

theorem carry (t : ToGoal g P n) (b : Goal g P) (x : g.diff n) :
    TurnsReach g P n ∧ SideReach g P n := by
  induction t with
  | here k => exact ⟨goalBase b k,sideBase b x k⟩
  | @back n i p y r ih =>
    obtain ⟨h,l⟩ := ih y
    constructor
    · rintro d a j ⟨e,c,ne,z⟩
      obtain ⟨f,s⟩ := remaining a c ne
      rcases s.all p with rfl|rfl|rfl
      · exact r
      · have g1 := fillFork s y j (by omega) (by rwa [show n+i+d=n+d+i by omega])
        rw [show n+d+i=n+i+d by omega] at z
        have g2 := h d a z ⟨f,s.three,s.df,g1⟩
        rw [show n+i+d=n+d+i by omega] at g2 z
        exact .back c z g2
      exact .back c z (carrySide s z y x (by rw [flipEdge c j z,flipEdge a x j,Classical.not_not]) l)
    intro d e f m s z a v eq
    rcases s.all p with rfl|rfl|rfl
    · exact throughSide s z a v y h
    · rw [show n+d+i=n+i+d by omega] at v z ⊢
      exact throughSide s.swap z a v y h
    exact carrySide s z y x eq l

end Wedge.Lift.Merge
