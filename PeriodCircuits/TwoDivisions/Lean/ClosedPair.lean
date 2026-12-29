import SpreadTail
namespace Wedge.Lift.Merge

/-- Two adjacent changes, with no exits except alternation along u and v. -/
def Trap (j : Nat → Prop) (u v w n : Nat) :=
  j n ∧ j (n+u) ∧ ¬j (n+v) ∧ ¬j (n+w) ∧
  ¬j (n+u+u) ∧ ¬j (n+u+w)

def ClosedPair (o : Nat → Prop) := Trap (jump o)

def PairClass (q u v t n : Nat) :=
  q<n ∧ ((n%(u+v)=t%(u+v)) ∨ (n%(u+v)=(t+u)%(u+v)))

variable {g : View} {o : Nat → Prop} {n m d u v w q S t p : Nat}

theorem tailResidue (r : Period o (q+1) S) (l : q<n) (k : q<m) (e : n%S=m%S) :
    o n = o m := by
  apply periodEq r l k
  have z := Int.dvd_sub (Int.ofNat_dvd.mpr (Nat.dvd_mul_left S (n/S)))
    (Int.ofNat_dvd.mpr (Nat.dvd_mul_left S (m/S)))
  have := Nat.div_add_mod' n S
  have := Nat.div_add_mod' m S
  rwa [show (↑(n/S*S):Int)-↑(m/S*S)=(n:Int)-m by omega] at z

theorem plusMod (d : Nat) (e : n%S=m%S) : (n+d)%S=(m+d)%S := by
  rw [Nat.add_mod n d,Nat.add_mod m d,e]

theorem pcPer (q u v t : Nat) : Period (PairClass q u v t) (q+1) (u+v) := by
  intro n l
  unfold PairClass
  rw [Nat.add_mod_right,and_iff_right (by omega : q<n+(u+v)),and_iff_right (show q<n from l)]

theorem pcFirst (s : Trio g.game u v w) (r : Period (g.diff) (q+1) (u+v))
    (l : q<t) (a : Trap g.diff u v w t) (k : q<n) (e : n%(u+v)=t%(u+v)) :
    g.diff (n+u) ∧ (∀ d, Dir g.game d → g.diff (n+d) → d=u) ∧
    (n+u)%(u+v)=(t+u)%(u+v) := by
  have h (d : Nat) := tailResidue r (show q<n+d by omega) (by omega : q<t+d) (plusMod d e)
  refine ⟨by rw [h];exact a.2.1,?_,plusMod _ e⟩
  intro d b j
  rw [h] at j
  rcases s.all b with rfl|rfl|rfl
  · rfl
  · exact False.elim (a.2.2.1 j)
  exact False.elim (a.2.2.2.1 j)

theorem pcSecond (s : Trio g.game u v w) (r : Period (g.diff) (q+1) (u+v))
    (l : q<t) (a : Trap g.diff u v w t) (k : q<n) (e : n%(u+v)=(t+u)%(u+v)) :
    g.diff (n+v) ∧ (∀ d, Dir g.game d → g.diff (n+d) → d=v) ∧
    (n+v)%(u+v)=t%(u+v) := by
  have h (d : Nat) := tailResidue r (show q<n+d by omega) (by omega : q<t+u+d) (plusMod d e)
  refine ⟨by rw [h,Nat.add_assoc,r _ l];exact a.1,?_,by rw [plusMod v e,Nat.add_assoc,Nat.add_mod_right]⟩
  intro d b j
  rw [h] at j
  rcases s.all b with rfl|rfl|rfl
  · exact False.elim (a.2.2.2.2.1 j)
  · rfl
  exact False.elim (a.2.2.2.2.2 j)

theorem pcGoal (s : Trio g.game u v w) (r : Period (g.diff) (q+1) (u+v))
    (l : q<t) (a : Trap g.diff u v w t) : Goal g (PairClass q u v t) := by
  constructor
  · rintro n d ⟨k,e|e⟩ b j
    · obtain ⟨_,f,y⟩ := pcFirst s r l a k e
      rw [f d b j]
      exact ⟨by omega,.inr y⟩
    obtain ⟨_,f,y⟩ := pcSecond s r l a k e
    rw [f d b j]
    exact ⟨by omega,.inl y⟩
  rintro n ⟨k,e|e⟩
  · obtain ⟨j,_,f⟩ := pcFirst s r l a k e
    exact ⟨u,v,s.one,s.two,s.de,j,(pcSecond s r l a (by omega) f).1⟩
  obtain ⟨j,_,f⟩ := pcSecond s r l a k e
  exact ⟨v,u,s.two,s.one,Ne.symm s.de,j,(pcFirst s r l a (by omega) f).1⟩

theorem uniquePair (sm : g.game.Narrow) (s : Trio g.game u v w)
    (r : Period (g.diff) (q+1) (u+v)) (l : q<t) (k : q<m)
    (a : Trap g.diff u v w t) (b : Trap g.diff u v w m)
    (orig : ∃ i, g.diff i ∧ ToGoal g (PairClass q u v t) i ∧ ToGoal g (PairClass q u v m) i) :
    t%(u+v)=m%(u+v) := by
  have f := pcGoal s r l a
  have h := pcGoal s r k b
  obtain ⟨i,⟨j,z⟩,_,y⟩ := commonGoal f h sm orig (spreadAll s f r (pcPer _ _ _ _))
  rcases z with z|z <;> rcases y with y|y
  · exact z.symm.trans y
  · exact False.elim (s.de ((pcSecond s r k b j y).2.1 _ s.one (pcFirst s r l a j z).1))
  · exact False.elim (s.de ((pcSecond s r l a j z).2.1 _ s.one (pcFirst s r k b j y).1))
  exact (pcSecond s r l a j z).2.2.symm.trans (pcSecond s r k b j y).2.2

theorem translatePair (r : Period (jump o) (q+1) p) (l : q<n)
    (a : ClosedPair o u v w n) : ClosedPair o u v w (n+p) := by
  have h (j : Nat) : jump o (n+p+j) = jump o (n+j) := by
    rw [show n+p+j=n+j+p by omega,r _ (by omega)]
  unfold ClosedPair Trap at *
  rwa [r _ l,Nat.add_assoc (n+p) u u,Nat.add_assoc (n+p) u w,h,h,h,h,h,
    ← Nat.add_assoc,← Nat.add_assoc]

end Wedge.Lift.Merge
