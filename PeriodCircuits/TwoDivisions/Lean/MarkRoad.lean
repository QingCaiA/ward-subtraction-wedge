import FiveCheck

namespace Wedge.Road
open Single Lift Lift.Merge

/-- In the third case neither ordinary continuation may be available. -/
def Step (o : Nat → Prop) (d e f n j : Nat) : Prop :=
  Link o d e f j ∧
  (j=n+(d+e) ∨ j=n+(d+f) ∨
    (j=n+2*d ∧ ¬Link o d e f (n+(d+e)) ∧ ¬Link o d e f (n+(d+f))))

inductive Route (o : Nat → Prop) (d e f : Nat) : Nat → Nat → Prop where
  | here {n} : Route o d e f n n
  | next {n m i} : Step o d e f n m → Route o d e f m i → Route o d e f n i

/-- The last mark of a run in the d+f direction, after the outcome onset. -/
def Tip (o : Nat → Prop) (d e f q n : Nat) : Prop :=
  q≤n ∧ Link o d e f n ∧ ¬Link o d e f (n+(d+f))

variable {o : Nat → Prop} {d e f n m i j t l p q K : Nat}

theorem linkSwap : Link o d e f n ↔ Link o d f e n := by
  unfold Link
  rw [Nat.add_comm e f]

theorem stepSwap : Step o d e f n j ↔ Step o d f e n j := by
  simp only [Step, linkSwap (e:=e) (f:=f)]
  grind only

theorem Route.swap (r : Route o d e f n m) : Route o d f e n m := by
  induction r with
  | here => exact .here
  | next a _ ih => exact .next (stepSwap.mp a) ih

theorem Route.later (r : Route o d e f n i) (s : Step o d e f i m) :
    Route o d e f n m := by
  induction r with
  | here => exact .next s .here
  | next a _ ih => exact .next a (ih s)

theorem Route.residue (r : Route o d e f n i) (a : K ∣ d) (b : K ∣ e) (c : K ∣ f) :
    i%K=n%K := by
  induction r with
  | here => rfl
  | @next n m i s _ ih =>
    have v : ∃ u, m=n+K*u := by
      rcases s.2 with h|h|⟨h,_⟩
      · obtain ⟨u,eq⟩ := Nat.dvd_add a b
        exact ⟨_,by rw [h,eq]⟩
      · obtain ⟨u,eq⟩ := Nat.dvd_add a c
        exact ⟨_,by rw [h,eq]⟩
      obtain ⟨u,eq⟩ := Nat.dvd_mul_left_of_dvd a 2
      exact ⟨_,by rw [h,eq]⟩
    obtain ⟨u,z⟩ := v
    rw [ih,z,Nat.add_mul_mod_self_left]

theorem square (h : MoveLaw o d e f) (a : Link o d e f (n+(d+e)))
    (b : Link o d e f (n+(d+f))) : Link o d e f (n+(d+e)+(d+f)) := by
  have z (x : Nat) (y : o (x+(d+e))) (k : o (x+(d+f))) : o (x+(d+e)+(d+f)) := by
    apply (h.swap.rot.splitPair _ y).mpr
    rintro ⟨_,l⟩
    exact h.push _ k (by rwa [show x+(d+e)+(d+f)-e=x+(d+f)+d by omega] at l)
  refine ⟨z _ a.1 b.1,?_⟩
  rw [show n+(d+e)+(d+f)+(e+f-d)=n+(e+f-d)+(d+e)+(d+f) by omega]
  exact z _ (by rw [Nat.add_right_comm];exact a.2) (by rw [Nat.add_right_comm];exact b.2)

theorem diamond (h : MoveLaw o d e f)
    (s : Step o d e f n m) (r : Step o d e f n j) :
    m=j ∨ ∃ t, Step o d e f m t ∧ Step o d e f j t := by
  have aux {x y} (a : Link o d e f x) (b : Link o d e f y)
      (i : x=n+(d+e)) (k : y=n+(d+f)) :
      ∃ t, Step o d e f x t ∧ Step o d e f y t := by
    subst x y
    have u := square h a b
    exact ⟨_,⟨u,.inr (.inl rfl)⟩,u,.inl (by omega)⟩
  obtain ⟨a,x⟩ := s
  obtain ⟨b,y⟩ := r
  rcases x with rfl|rfl|⟨rfl,g,k⟩ <;> rcases y with rfl|rfl|⟨rfl,l,t⟩
  · exact .inl rfl
  · exact .inr (aux a b rfl rfl)
  · exact False.elim (l a)
  · obtain ⟨i,u,v⟩ := aux b a rfl rfl
    exact .inr ⟨i,v,u⟩
  · exact .inl rfl
  · exact False.elim (t a)
  · exact False.elim (g b)
  · exact False.elim (k b)
  exact .inl rfl

theorem pushAcross (h : MoveLaw o d e f) (r : Route o d e f n i) (a : Step o d e f n m) :
    Route o d e f m i ∨ ∃ j, Step o d e f i j ∧ Route o d e f m j := by
  induction r generalizing m with
  | here => exact .inr ⟨_,a,.here⟩
  | next b t ih =>
    rcases diamond h b a with rfl|⟨_,x,y⟩
    · exact .inl t
    rcases ih x with z|⟨i,v,z⟩
    · exact .inl (.next y z)
    exact .inr ⟨_,v,.next y z⟩

theorem join (h : MoveLaw o d e f) (r : Route o d e f n i) (s : Route o d e f n j) :
    ∃ t, Route o d e f i t ∧ Route o d e f j t := by
  induction s generalizing i with
  | here => exact ⟨_,.here,r⟩
  | next a _ ih =>
    rcases pushAcross h r a with u|⟨m,b,u⟩
    · exact ih u
    obtain ⟨t,x,y⟩ := ih u
    exact ⟨t,.next b x,y⟩

theorem linkShift (h : Period o q p) (l : q≤n) :
    Link o d e f (n+p) ↔ Link o d e f n := by
  unfold Link
  rw [h _ l, Nat.add_right_comm n p, h _ (by omega)]

theorem tipShift (h : Period o q p) (x : Tip o d e f q n) : Tip o d e f q (n+p) := by
  refine ⟨by have := x.1;omega,(linkShift h x.1).mpr x.2.1,?_⟩
  rw [Nat.add_right_comm n p,linkShift h (by have := x.1;omega)]
  exact x.2.2

theorem tipRun (h : Period o q (d+e)) (x : Tip o d e f q n)
    (r : Route o d e f n i) : i%(d+e)=n%(d+e) := by
  induction r with
  | here => rfl
  | next a _ ih =>
    have b := tipShift h x
    rcases a.2 with rfl|rfl|⟨_,k,_⟩
    · rw [ih b,Nat.add_mod_right]
    · exact False.elim (x.2.2 a.1)
    exact False.elim (k b.2.1)

theorem sameTip (h : MoveLaw o d e f) (per : Period o q (d+e))
    (x : Tip o d e f q i) (y : Tip o d e f q j)
    (r : Route o d e f n i) (s : Route o d e f n j) :
    i%(d+e)=j%(d+e) := by
  obtain ⟨_,a,b⟩ := join h r s
  exact (tipRun per x a).symm.trans (tipRun per y b)

theorem hasTip (h : Only o p q e d f) (N : Nat) :
    ∃ n, N≤n ∧ Tip o d e f q n := by
  obtain ⟨t,l,r⟩ := (h.both (N+q) (by omega)).1
  have m : Link o d e f t := ⟨r.1,redLink h r⟩
  apply Classical.byContradiction
  intro bad
  have keep (j : Nat) : Link o d e f (t+j*(d+f)) := by
    induction j with
    | zero => simpa using m
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact Classical.byContradiction (fun z => bad ⟨_,by omega,by omega,ih,z⟩)
  exact h.noColumn (by omega : q≤t) (fun j => (keep j).1)

end Wedge.Road
