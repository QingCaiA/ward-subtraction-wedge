import ClosedPair
namespace Wedge.Lift.Merge

variable {g : Play} {u v w q p n d : Nat}

/-- A single six-position witness gives the whole eventual shift group. -/
theorem forceShift (sm : g.Narrow) (s : Trio g u v w)
    (r : Period (jump g.O) (q+1) (u+v)) (l : q<n)
    (a : ClosedPair g.O u v w n) (z : Period (jump g.O) (q+1) d) : u+v ∣ d := by
  let z1 : View := ⟨g,1,g.ha⟩
  have j : z1.diff=jump g.O := rfl
  have r1 : Period z1.diff (q+1) (u+v) := by rwa [j]
  have a1 : Trap z1.diff u v w n := a
  have a2 : Trap z1.diff u v w (n+d) := translatePair z l a
  have eq := uniquePair (g:=z1) sm s r1 l (show q<n+d by omega) a1 a2 (by
    obtain ⟨i,x,y,h⟩ := toOrigin (g:=z1) (P:=PairClass q u v n) a1.1 (.here ⟨l,.inl rfl⟩)
    obtain ⟨m,b,_,f⟩ := toOrigin (g:=z1) (P:=PairClass q u v (n+d)) a2.1 (.here ⟨by omega,.inl rfl⟩)
    change i<1 at x
    change m<1 at b
    rw [show m=i by omega] at f
    exact ⟨_,y,h,f⟩)
  have k := Nat.dvd_sub (Nat.dvd_mul_left (u+v) ((n+d)/(u+v))) (Nat.dvd_mul_left (u+v) (n/(u+v)))
  have := Nat.div_add_mod' n (u+v)
  have := Nat.div_add_mod' (n+d) (u+v)
  rwa [show (n+d)/(u+v)*(u+v)-n/(u+v)*(u+v)=d by omega] at k

theorem shiftGroup (sm : g.Narrow) (s : Trio g u v w)
    (r : Period g.O q (u+v)) (l : q<n) (a : ClosedPair g.O u v w n) (k d : Nat) :
    (k≥q+1 → u+v ∣ d → Period (jump g.O) k d) ∧
    (Period (jump g.O) k d → u+v ∣ d) := by
  have := s.one.pos
  constructor
  · rintro h ⟨j,rfl⟩
    rw [Nat.mul_comm]
    exact ((jumpPer r).mul j).later h
  exact fun h => forceShift sm s (jumpPer r) l a ((jumpPer r).earlier (by omega) h)

theorem singleValue (sm : g.Narrow) (s : Trio g u v w) (h : Stage g.O p q)
    (r : p ∣ u+v) (l : q<n) (a : ClosedPair g.O u v w n) : p=u+v := by
  have := s.one.pos
  have t := (h.2 q (u+v) (by omega)).mpr ⟨r,Nat.le_refl _⟩
  exact Nat.dvd_antisymm r (forceShift sm s (jumpPer t) l a (jumpPer h.per))

theorem noOutlet (sm : g.Narrow) (s : Trio g u v w) (h : Stage g.O p q)
    (r : p ∣ u+v) (k : p<u+v) (l : q<n) (x : jump g.O n) (y : jump g.O (n+u)) :
    jump g.O (n+v) ∨ jump g.O (n+w) ∨ jump g.O (n+u+u) ∨ jump g.O (n+u+w) := by
  apply Classical.byContradiction
  intro f
  have a : ClosedPair g.O u v w n := by unfold ClosedPair Trap;grind only
  have := singleValue sm s h r l a
  omega

end Wedge.Lift.Merge

namespace Wedge.Single
open Lift Lift.Merge

def Witness (o : Nat → Prop) (q u v w : Nat) :=
  ∃ n, q<n ∧ ClosedPair o u v w n

def Found (a b c p q : Nat) :=
  let o := loss a b c
  (p ∣ a+b ∧ Witness o q a b c) ∨ (p ∣ a+c ∧ Witness o q a c b) ∨
  (p ∣ b+c ∧ Witness o q b c a)

variable {a b c p q Q : Nat}

theorem setup (h : region a b c) (e : Exact a b c p q Q) :
    ∃ g : Play, g.a=a ∧ g.b=b ∧ g.c=c ∧ g.Narrow ∧ Stage g.O p q := by
  obtain ⟨st,_,ha,hb,hc,_⟩ := Ledger.setup h e
  let g : Play := ⟨a,b,c,ha,hb,hc⟩
  refine ⟨g,rfl,rfl,rfl,?_,st⟩
  have x := (encode a b c h).zone.1.1
  obtain ⟨h1,h2,h3⟩ := recovered a b c h
  change (encode a b c h).c < 3*(encode a b c h).a ∧
    2*((encode a b c h).c-(encode a b c h).b)<(encode a b c h).a at x
  rwa [h1,h2,h3] at x

theorem three (h : region a b c) (e : Exact a b c p q Q) :
    let o := loss a b c
    (p ∣ a+b → Witness o q a b c → p=a+b) ∧
    (p ∣ a+c → Witness o q a c b → p=a+c) ∧
    (p ∣ b+c → Witness o q b c a → p=b+c) := by
  obtain ⟨g,rfl,rfl,rfl,sm,st⟩ := setup h e
  have ab := g.hb
  have bc := g.hc
  have s : Trio g g.a g.b g.c := ⟨.inl rfl,.inr (.inl rfl),.inr (.inr rfl),by omega,by omega,by omega⟩
  exact ⟨fun r ⟨_,l,t⟩ => singleValue sm s st r l t,
    fun r ⟨_,l,t⟩ => singleValue sm s.rot.rot.swap st r l t,
    fun r ⟨_,l,t⟩ => singleValue sm s.rot st r l t⟩

end Wedge.Single
