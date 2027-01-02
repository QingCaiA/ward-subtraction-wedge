import OnePeriod
namespace Wedge.Lift.Merge

theorem cap (n m : Nat) (f : Nat → Nat) (b : ∀ i, i<n → f i<m)
    (inj : ∀ i j, i<n → j<n → f i=f j → i=j) : n≤m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    have bn := b n (by omega)
    cases m with
    | zero => omega
    | succ m =>
      let g (i : Nat) := if f i=m then f n else f i
      have u (i : Nat) (l : i<n) : f i≠f n := fun z => by
        have := inj i n (by omega) (by omega) z
        omega
      have v (i : Nat) (l : i<n) : g i<m := by
        have := u i l
        have := b i (by omega)
        unfold g
        split <;> omega
      have w (i j : Nat) (l : i<n) (k : j<n) (e : g i=g j) : i=j := by
        have := u i l
        have := u j k
        apply inj _ _ (by omega) (by omega)
        unfold g at e
        split at e <;> split at e <;> omega
      exact Nat.succ_le_succ (ih m g v w)

variable {g : View} {P : Nat → Prop} {r n m p q u v w K t : Nat}

theorem residueOrigin (D : ∀ d, Dir g.game d → K ∣ d)
    (x : g.diff n) (t : ToGoal g P n) :
    ∃ i, i<g.gap ∧ i%K=n%K ∧ g.diff i ∧ ToGoal g P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<g.gap
    · exact ⟨_,l,rfl,x,t⟩
    obtain ⟨j,d,rfl,a,y⟩ := View.predecessor x (by omega)
    have := a.pos
    obtain ⟨i,h,k,z,v⟩ := ih j (by omega) y (.back a x t)
    obtain ⟨m,rfl⟩ := D d a
    exact ⟨i,h,by rw [Nat.add_mul_mod_self_left];exact k,z,v⟩

theorem translateTrap {j : Nat → Prop} (r : Period j (q+1) p) (l : q<n)
    (a : Trap j u v w n) : Trap j u v w (n+p) := by
  have h (i : Nat) : j (n+p+i) = j (n+i) := by
    rw [show n+p+i=n+i+p by omega,r _ (by omega)]
  unfold Trap at *
  rwa [r _ l,Nat.add_assoc (n+p) u u,Nat.add_assoc (n+p) u w,h,h,h,h,h,
    ← Nat.add_assoc,← Nat.add_assoc]

theorem boundTrap (sm : g.game.Narrow) (s : Trio g.game u v w)
    (r : Period g.diff (q+1) (u+v)) (l : q<t) (x : Trap g.diff u v w t)
    (D : ∀ d, Dir g.game d → K ∣ d) (K0 : 0<K)
    (f : Nat → Nat) (b : ∀ i, i<n → q<f i ∧ Trap g.diff u v w (f i) ∧ (f i)%K=t%K)
    (inj : ∀ i j, i<n → j<n → (f i)%(u+v)=(f j)%(u+v) → i=j)
    (size : g.gap≤m*K) : n≤m := by
  let T (a i : Nat) := i<g.gap ∧ i%K=t%K ∧ g.diff i ∧ ToGoal g (PairClass q u v a) i
  have z (a : Nat) (j : q<a) (y : Trap g.diff u v w a) (k : a%K=t%K) : ∃ i, T a i := by
    obtain ⟨i,c,h,e,v⟩ := residueOrigin D y.1 (P:=PairClass q u v a) (.here ⟨j,.inl rfl⟩)
    exact ⟨_,c,h.trans k,e,v⟩
  have y (i : Nat) : ∃ j, T (if i<n then f i else t) j := by
    split
    next h => exact z _ (b i h).1 (b i h).2.1 (b i h).2.2
    exact z _ l x rfl
  let R (i : Nat) := Classical.choose (y i)
  have ok (i : Nat) (c : i<n) : T (f i) (R i) := by
    have a : T (if i<n then f i else t) (R i) := Classical.choose_spec (y i)
    rwa [ite_eq_left c] at a
  apply cap n m (fun i => R i/K)
  · intro i c
    exact (Nat.div_lt_iff_lt_mul K0).mpr (Nat.lt_of_lt_of_le (ok i c).1 size)
  intro i j a c eq
  have e : R i=R j := by
    change R i/K=R j/K at eq
    have y1 := Nat.div_add_mod' (R i) K
    rw [eq,(ok i a).2.1,← (ok j c).2.1,Nat.div_add_mod'] at y1
    exact y1.symm
  have z1 := (ok i a).2.2.2
  rw [e] at z1
  exact inj i j a c (uniquePair sm s r (b i a).1 (b j c).1 (b i a).2.1 (b j c).2.1
    ⟨_,(ok j c).2.2.1,z1,(ok j c).2.2.2⟩)

end Wedge.Lift.Merge
