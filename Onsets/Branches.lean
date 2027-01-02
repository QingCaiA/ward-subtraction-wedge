import Intersect
namespace Wedge.Lift
namespace Merge

def Dir (p : Play) (d : Nat) := d=p.a ∨ d=p.b ∨ d=p.c
def wt (u d : Nat) : Int := if d=u then 1 else -1

structure Trio (p : Play) (d e f : Nat) : Prop where
  one : Dir p d
  two : Dir p e
  three : Dir p f
  de : d≠e
  df : d≠f
  ef : e≠f

variable {p : Play} {d e f n m u v w : Nat} {i j : Int}

theorem Dir.pos (h : Dir p d) : 0<d := by
  have := p.ha
  have := p.hb
  have := p.hc
  unfold Dir at h
  omega

theorem Dir.edge (h : Dir p d) (r : Order p.a p.b p.c u v w) :
    Edge u v w d (wt u d) := by
  unfold Edge wt
  split <;> unfold Dir Order at * <;> omega

theorem Dir.step (a : Dir p d) (r : Order p.a p.b p.c u v w)
    (x : X p.O u v w i n) (h : jump p.O (n+d)) : X p.O u v w (i+wt u d) (n+d) :=
  x.step (a.edge r) h

theorem wt_unit (u d : Nat) : wt u d=1 ∨ wt u d= -1 := by
  unfold wt
  split <;> omega

theorem fromEdge (r : Order p.a p.b p.c u v w) (h : Edge u v w d i) :
    Dir p d ∧ i=wt u d := by
  have := p.hb
  have := p.hc
  unfold Dir wt
  unfold Order at r
  unfold Edge at h
  split <;> omega

theorem remaining (a : Dir p d) (b : Dir p e) (k : d≠e) :
    ∃ f, Trio p d e f := by
  have := p.hb
  have := p.hc
  by_cases h : d≠p.a ∧ e≠p.a
  · exact ⟨p.a,a,b,.inl rfl,k,h.1,h.2⟩
  by_cases j : d≠p.b ∧ e≠p.b
  · exact ⟨p.b,a,b,.inr (.inl rfl),k,j.1,j.2⟩
  exact ⟨p.c,a,b,.inr (.inr rfl),k,by omega,by omega⟩

theorem Trio.swap (s : Trio p d e f) : Trio p e d f :=
  ⟨s.two,s.one,s.three,Ne.symm s.de,s.ef,s.df⟩

theorem Trio.rot (s : Trio p d e f) : Trio p e f d :=
  ⟨s.two,s.three,s.one,s.ef,Ne.symm s.de,Ne.symm s.df⟩

theorem Trio.all (s : Trio p d e f) (k : Dir p m) : m=d ∨ m=e ∨ m=f := by
  obtain ⟨a,b,c,_,_,_⟩ := s
  unfold Dir at *
  omega

theorem Trio.force (s : Trio p d e f) {t : Int} (l : 0≤t)
    (a : ¬p.Z (t-d)) (b : ¬p.Z (t-e)) (c : ¬p.Z (t-f)) : p.Z t := by
  have z (m : Nat) (h : Dir p m) : ¬p.Z (t-m) := by
    rcases s.all h with rfl|rfl|rfl <;> assumption
  exact (p.zLaw l).mpr ⟨z _ (.inl rfl),z _ (.inr (.inl rfl)),z _ (.inr (.inr rfl))⟩

theorem Dir.ex (a : Dir p d) {t r : Int} (x : p.Z t) (k : r=t+d) : ¬p.Z r :=
  p.zEx x (by unfold Dir at a;omega)

theorem stepByLoss (r : Order p.a p.b p.c u v w) (x : X p.O u v w i n)
    (a : Dir p d) (z : p.Z ((↑(n+d):Int)-offset (i+1))) : jump p.O (n+d) := by
  have h := (x.shade (orderedBoard r)).1
  have k : ¬p.Z ((↑(n+d):Int)-offset i) := a.ex h (by omega)
  unfold offset at z k
  unfold jump
  by_cases h1 : i%2=0
  · rw [h1,Int.sub_zero,nowZ] at k
    rw [show (i+1)%2=1 by omega,oldZ] at z
    exact fun he => k (he.symm ▸ z)
  rw [show i%2=1 by omega,oldZ] at k
  rw [show (i+1)%2=0 by omega,Int.sub_zero,nowZ] at z
  exact fun he => k (he ▸ z)

theorem lossByStep (r : Order p.a p.b p.c u v w) (x : X p.O u v w i n)
    (a : Dir p d) (z : p.Z ((↑(n+d):Int)-offset i)) : False :=
  a.ex (x.shade (orderedBoard r)).1 (by omega) z

theorem crossPair (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (x : X p.O u v w i n) (y : X p.O u v w j m)
    (h : n+f=m+d+e) (k : offset j=offset (i+1)) : jump p.O (n+f) := by
  have z := (y.shade (orderedBoard r)).1
  have g := (x.shade (orderedBoard r)).2
  have := s.three.pos
  apply stepByLoss r x s.three
  apply s.force (by unfold offset;omega)
  · exact s.two.ex z (by omega)
  · exact s.one.ex z (by omega)
  rwa [show (↑(n+f):Int)-offset (i+1)-f=n-offset (i+1) by omega]

theorem twoParents {l : Nat} {k : Int} (r : Order p.a p.b p.c u v w) (s : Trio p d e f)
    (x : X p.O u v w i n) (y : X p.O u v w j m) (z : X p.O u v w k l)
    (h : n=m+d) (h' : n=l+e) (a : offset j=offset (i+1)) (b : offset k=offset (i+1)) :
    jump p.O (n+f) := by
  have g := (x.shade (orderedBoard r)).2
  have := s.three.pos
  apply stepByLoss r x s.three
  apply s.force (by unfold offset;omega)
  · exact s.three.ex (y.shade (orderedBoard r)).1 (by omega)
  · exact s.three.ex (z.shade (orderedBoard r)).1 (by omega)
  rwa [show (↑(n+f):Int)-offset (i+1)-f=n-offset (i+1) by omega]

def Bend (p : Play) (n d : Nat) := ∃ e, Dir p e ∧ d≠e ∧ jump p.O (n+d+e)

theorem straight (r : Order p.a p.b p.c u v w) (small : p.Narrow)
    (x : X p.O u v w i n) (a : Dir p d)
    (jd : jump p.O (n+d)) (j2 : jump p.O (n+d+d)) (no : ¬Bend p n d) : d=p.b := by
  let t : Int := n-offset i
  have T : p.Z t := (x.shade (orderedBoard r)).1
  have z := a.step r (a.step r x jd) j2
  have U : p.Z (t+2*d) := by
    have h := (z.shade (orderedBoard r)).1
    rwa [show (↑(n+d+d):Int)-offset (i+wt u d+wt u d)=t+2*d by
      have := wt_unit u d;unfold t offset;omega] at h
  have aux (e f : Nat) (s : Trio p d e f) : p.Z (t+d+e-f) := by
    have m := a.step r x jd
    have bad : ¬p.Z (t+d+e) := by
      intro y
      have eq : (↑(n+d+e):Int)-offset (i+wt u d+1)=t+d+e := by
        have := wt_unit u d;unfold t offset;omega
      exact no ⟨e,s.two,s.de,stepByLoss r m s.two (by rwa [eq])⟩
    have nt := p.nonnegZ T
    exact Classical.byContradiction fun v1 => bad
      (s.force (by omega) (s.two.ex T (by omega)) (a.ex T (by omega)) v1)
  have := p.hb
  have := p.hc
  rcases a with rfl|rfl|rfl
  · have b : Trio p p.a p.b p.c :=
      ⟨.inl rfl,.inr (.inl rfl),.inr (.inr rfl),by omega,by omega,by omega⟩
    exact False.elim ((p.noRect small t).1 ⟨T,aux _ _ b,aux _ _ b.rot.rot.swap,U⟩)
  · rfl
  have b : Trio p p.c p.a p.b :=
    ⟨.inr (.inr rfl),.inl rfl,.inr (.inl rfl),by omega,by omega,by omega⟩
  exact False.elim ((p.noRect small t).2 ⟨T,aux _ _ b,aux _ _ b.rot.rot.swap,U⟩)

end Merge
end Wedge.Lift
