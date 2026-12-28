import Opening
namespace Wedge.Ledger

noncomputable def charge (o : Nat → Prop) (u v w n : Nat) : Int :=
  (total (defect o (u+v) w) 0 n : Int) + total (defect o (u+w) v) 0 n -
    total (defect o (v+w) u) 0 n

theorem tally {o : Nat → Prop} {u v w : Nat} (h : MoveLaw o u v w) (n : Nat) :
    charge o u v w n = J o u v w n-J o u v w 0 := by
  induction n with
  | zero => simp [charge,total];rfl
  | succ n ih =>
    unfold charge at *
    rw [add,add,add]
    simp only [Nat.zero_add]
    have := (rise h n).1;omega

def Quota (o : Nat → Prop) (p q u v w : Nat) (cap : Int) :=
  ∀ n, 0 ≤ charge o u v w n ∧ charge o u v w n ≤ cap ∧
    (charge o u v w n=cap ↔ p ∣ u+v ∧ p ∣ u+w ∧ q ≤ n)

theorem pay {o : Nat → Prop} {u v w p q : Nat} (h : Stage o p q) (a : Triangle o q u v w)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w) {cap : Int} (e : cap=u-J o u v w 0) :
    Quota o p q u v w cap := by
  intro n
  rw [tally a.law,e]
  have := mono a.law (Nat.zero_le n)
  have := full h a pu pv pw n
  omega

theorem setup {a b c p q Q : Nat} (h : region a b c) (ex : Exact a b c p q Q) :
    Stage (loss a b c) p q ∧ Triangle (loss a b c) q a b c ∧ 0<a ∧ a<b ∧ b<c ∧ 2*(c-b)<a := by
  let w := (encode a b c h).play
  have z := (encode a b c h).zone.1
  have d : w.a=a ∧ w.b=b ∧ w.c=c := recovered _ _ _ h
  have stage : Stage (loss a b c) p q := ⟨ex.1,fun i j k => (ex.2 i j k).1⟩
  have t : Period w.O q p := by unfold Play.O;rw [d.1,d.2.1,d.2.2];exact stage.per
  have m := w.triangle z ex.1 t
  unfold Play.O at m
  rw [d.1,d.2.1,d.2.2] at m
  have := w.ha
  have := w.hb
  have := w.hc
  have := (show w.Narrow from z.1).2
  exact ⟨stage,m,by omega,by omega,by omega,by omega⟩

theorem quotas {a b c p q Q : Nat} (h : region a b c) (ex : Exact a b c p q Q) :
    let x : Int := ↑(b-2*a)
    let W : Int := ↑(c-b)
    Quota (loss a b c) p q a b c (W+x) ∧
    Quota (loss a b c) p q b a c (a+W-2*x) ∧
    Quota (loss a b c) p q c a b a := by
  intro x W
  obtain ⟨s,t,A,B,C,r⟩ := setup h ex
  obtain ⟨f,g,k⟩ := initial t.law h.1 C r h.2.2.1
  have := h.1
  unfold x W
  exact ⟨pay s t A (by omega) (by omega) (by unfold J;omega),
    pay s t.swap (by omega) A (by omega) (by unfold J;rw [Nat.add_comm b a];omega),
    pay s t.rot.rot (by omega) A (by omega) (by unfold J;rw [Nat.add_comm c a,Nat.add_comm c b];omega)⟩

theorem stop {a b c p q Q : Nat} (h : region a b c) (ex : Exact a b c p q Q) (n : Nat) :
    let o := loss a b c
    q ≤ n ↔ ∀ i, n ≤ i → defect o (a+c) b i=0 ∧ defect o (b+c) a i=0 := by
  intro o
  obtain ⟨s,t,A,B,C,r⟩ := setup h ex
  constructor
  · intro l i u
    have m := s.per.later (show q ≤ i by omega)
    have y := t.rot.rot.law.swap.noDefect t.te s.1 m
    have z := t.rot.law.noDefect t.td s.1 m
    unfold o
    simp [defect,bit,y,z]
  intro k
  apply Classical.byContradiction
  intro bad
  have lim : ∀ i, n ≤ i → ¬Hole o i a b c := by
    rintro i l ⟨g,f,u,v⟩
    obtain ⟨j,m⟩ := k _ l
    have y : ¬o (i+(a+c)) := fun b =>
      Nat.zero_ne_one (j.symm.trans ((iffHole t.rot.rot.law.swap i).mpr ⟨⟨g,f,v,u⟩,b⟩))
    have z : ¬o (i+(b+c)) := fun b =>
      Nat.zero_ne_one (m.symm.trans ((iffHole t.rot.law i).mpr ⟨⟨g,u,v,f⟩,b⟩))
    rcases (t.law i).mp g with e|e|e
    · exact y (t.law.two _ g f u v e).2
    · exact z (t.law.rot.two _ g u v f e).1
    · exact y (by rw [Nat.add_comm a c];exact (t.law.rot.rot.two _ g v f u e).1)
  exact bad (((s.2 n p s.1).mp ((t.law.reverse A B C s.1 s.per).mpr lim)).2)

end Wedge.Ledger
