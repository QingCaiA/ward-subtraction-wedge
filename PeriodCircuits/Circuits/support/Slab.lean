import EveryTurn
namespace Wedge.Lift.Merge

/-- T is the heap immediately before the window. -/
inductive Hit (p : Play) (u T L : Nat) : Nat → Int → Int → Prop where
  | stop {n i} : T<n → n≤T+L → Hit p u T L n i i
  | step {n d i z} : Dir p d → jump p.O (n+d) →
      Hit p u T L (n+d) (i+wt u d) z → Hit p u T L n i z

def Near (p : Play) (u T L : Nat) (R : Int) (n : Nat) (i : Int) (m : Nat) (j : Int) :=
  ∃ z z', Hit p u T L n i z ∧ Hit p u T L m j z' ∧ z≤z'+R ∧ z'≤z+R

def radius (p : Play) (u : Nat) : Int := if u=p.a then 2 else 3

variable {p : Play} {u v w n m d e f T L : Nat} {i j k z R : Int}

theorem Dir.le (g : Dir p d) : d≤p.c := by
  have := p.hb
  have := p.hc
  unfold Dir at g
  omega

theorem Hit.good (h : Hit p u T L n i z) : Good p u T n i := by
  induction h with
  | stop l _ => exact ⟨_,.stop l⟩
  | step a h _ ih => exact Good.back a h ih

theorem Hit.limit (h : Hit p u T L n i z) : n≤T+L := by
  induction h with
  | stop _ l => exact l
  | step => omega

theorem Near.flip (g : Near p u T L R n i m j) :
    Near p u T L R m j n i ∧ n≤T+L ∧ m≤T+L := by
  obtain ⟨_,_,x,y,a,b⟩ := g
  exact ⟨⟨_,_,y,x,b,a⟩,x.limit,y.limit⟩

theorem Good.bounded (g : Good p u T n i) (l : n≤T+L) (wide : p.c≤L) :
    ∃ z, Hit p u T L n i z := by
  obtain ⟨_,h⟩ := g
  induction h with
  | stop t => exact ⟨_,.stop t l⟩
  | @step n d j _ a h _ ih =>
    by_cases t : T<n
    · exact ⟨_,.stop t l⟩
    have := a.le
    obtain ⟨_,z⟩ := ih (by omega)
    exact ⟨_,.step a h z⟩

theorem Hit.root (r : Order p.a p.b p.c u v w) (x : X p.O u v w i n)
    (h : Hit p u T L n i z) : Hit p u T L 0 0 z := by
  induction x with
  | root => exact h
  | @step m d j l _ a e ih =>
    obtain ⟨h1,rfl⟩ := fromEdge r a
    exact ih (.step h1 e h)

theorem ofSlice (r : Order p.a p.b p.c u v w) (x : Slice p.O u v w (T+1) L i) :
    Hit p u T L 0 0 i := by
  obtain ⟨_,a,b,y⟩ := x
  exact Hit.root r y (.stop a (by omega))

theorem narrowGeom (p : Play) (h : p.Zone) : p.c<p.a+p.b ∧ p.c<2*p.b := by
  have := p.hb
  unfold Play.Zone Play.Narrow at h
  omega

theorem twoWide (h : p.Zone) (a : Dir p d) (b : Dir p e) (ne : d≠e) :
    p.c<d+e := by
  have := narrowGeom p h
  have := p.hb
  have := p.hc
  unfold Dir at a b
  omega

theorem width (r : Order p.a p.b p.c u v w) : p.a+p.c≤u+w ∧ p.c≤u+w := by
  have := p.hb
  unfold Order at r
  omega

theorem radMin (p : Play) (u : Nat) : 2≤radius p u := by unfold radius;split <;> omega

theorem bendDist
    (k : d≠e ∨ d=p.b ∧ e=p.b) (ne : f≠p.a) (u : Nat) (i : Int) :
    i+wt u d+wt u e≤i+wt u f+radius p u ∧ i+wt u f≤i+wt u d+wt u e+radius p u := by
  have := p.hb
  have := p.hc
  have := wt_unit u d
  have := wt_unit u e
  have := wt_unit u f
  unfold radius
  split
  · unfold wt
    split <;> split <;> split <;> omega
  omega

theorem directWindow (r : Order p.a p.b p.c u v w) (x : X p.O u v w i n)
    (a : Dir p d) (c : Dir p f) (ne : d≠f)
    (l : n+d≤T) (j1 : jump p.O (n+d)) (j2 : jump p.O (n+d+f)) (j3 : jump p.O (n+f))
    (g : Good p u T (n+f) (i+wt u f)) (wide : p.c≤L) (k : 0≤R) :
    Near p u T L R (n+d) (i+wt u d) (n+f) (i+wt u f) := by
  obtain ⟨e,s⟩ := remaining a c ne
  have y := a.step r x j1
  have z := c.step r x j3
  have t := c.step r y j2
  have := wt_unit u d
  have := wt_unit u f
  have j4 := twoParents r s t z y (by omega) rfl (by unfold offset;omega) (by unfold offset;omega)
  have n1 : n+d+f=n+f+d := by omega
  have i1 : i+wt u d+wt u f=i+wt u f+wt u d := by omega
  rw [n1] at j4 j2
  have r1 := anyCut r z T g _ a j2 ⟨e,s.three,s.df,j4⟩
  have := c.le
  obtain ⟨m,h⟩ := r1.bounded (by omega) wide
  have h1 := Hit.step a j2 h
  rw [← n1,← i1] at h
  rw [← n1] at j2
  exact ⟨m,m,.step c j2 h,h1,by omega,by omega⟩

end Wedge.Lift.Merge
