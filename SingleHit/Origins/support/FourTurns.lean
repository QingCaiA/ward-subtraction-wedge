import Faithful
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

/-- If the average is integral, a nonperiod forces a single loop to cross
both adjacent thresholds in both directions. -/
theorem fourTurns (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (ph : 0<h) (mean : n*r=(r+t)*h)
    (miss : ¬p ∣ span (u+w) (v+w) n h) :
    (∃ i, TR o q u w (span (u+w) (v+w) n h) i) ∧
    (∃ i, RT o q u w (span (u+w) (v+w) n (h-1)) i) ∧
    (∃ i, RT o q u w (span (u+w) (v+w) n h) i) ∧
    (∃ i, TR o q u w (span (u+w) (v+w) n (h+1)) i) := by
  let l := span (u+w) (v+w) n h
  obtain ⟨i,k,y,bad⟩ : ∃ i, q≤i ∧ Red o u w i ∧ ¬ Red o u w (i+l) := by
    apply Classical.byContradiction
    intro no
    exact miss (faithful s l (fun i k z => Classical.byContradiction (fun f => no ⟨i,k,z,f⟩)))
  obtain ⟨f,eq,a⟩ := startTrail s k (.inl y)
  obtain ⟨N,z,b⟩ := loopFrom s a
  have eq1 : n*total z 0 N=N*h := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<r+t by have := c.pos s;omega)
    rw [Nat.mul_assoc,← c.slope s b,Nat.mul_left_comm n N,mean,Nat.mul_assoc,Nat.mul_comm (r+t)]
  have no : ¬∀ i, total z i n=h := by
    intro all
    have flip : z 0=z n := by
      have x := slide z 0 n
      rw [all,all,Nat.zero_add n] at x
      omega
    have u := b.color 0
    rw [eq] at u
    have r1 : z 0=1 := (u.resolve_left (fun x => unique s y x.2)).1
    have r2 := ((b.color n).resolve_left (by omega)).2
    have v : f n=i+l := by
      have g := b.distance 0 n
      rw [Nat.zero_add,eq,all] at g
      exact g
    exact bad (v ▸ r2)
  have both := fun x => no (equalForced b.per b.pos b.bit eq1 x ph)
  have x1 (j : Nat) (X : ∃ i, total z (i+1) n=j ∧ z i=0 ∧ z (i+n)=1) :
      ∃ i, TR o q u w (span (u+w) (v+w) n j) i := by
    obtain ⟨m,d1,e,d2⟩ := X
    refine ⟨f m,b.late m,((b.color m).resolve_right (by omega)).2,?_⟩
    rw [← d1,← b.distance]
    exact ((b.color (m+n)).resolve_left (by omega)).2
  have x2 (j : Nat) (X : ∃ i, total z (i+1) n=j ∧ z i=1 ∧ z (i+n)=0) :
      ∃ i, RT o q u w (span (u+w) (v+w) n j) i := by
    obtain ⟨m,d1,e,d2⟩ := X
    refine ⟨f m,b.late m,((b.color m).resolve_left (by omega)).2,?_⟩
    rw [← d1,← b.distance]
    exact ((b.color (m+n)).resolve_right (by omega)).2
  exact ⟨x1 _ (Classical.byContradiction fun x => both (.inl x)),
    x2 _ (Classical.byContradiction fun x => both (.inr (.inl x))),
    x2 _ (Classical.byContradiction fun x => both (.inr (.inr (.inl x)))),
    x1 _ (Classical.byContradiction fun x => both (.inr (.inr (.inr x))))⟩

theorem twoOpposite (s : Only o p q u v w) (dp : p ∣ d)
    (x : TR o q u w l i) (y : RT o q u w l j) :
    Many d 2 (Encounter o q u w l) := by
  have e : i%d≠j%d := by
    intro eq
    have e1 : i%p=j%p := by rw [← Nat.mod_mod_of_dvd i dp,← Nat.mod_mod_of_dvd j dp,eq]
    exact unique s ((same s x.1 y.1 e1).1.mpr y.2.1) x.2.1
  refine ⟨fun n => if n=0 then i else j,?_,?_⟩
  · intro n _
    dsimp only
    split
    · exact .inr x
    exact .inl y
  intro a b t k v
  dsimp only at v
  split at v <;> split at v <;> omega

variable {g : Play}
theorem integerMargins (s : SoloCase g p q u v w m)
    (c : Census g.O p q u v w d r t) (ph : 0<h) (mean : n*r=(r+t)*h)
    (miss : ¬p ∣ span (u+w) (v+w) n h) :
    Margin p (min g.a (2*m)) (span (u+w) (v+w) n h) ∧
    Margin p (m*scale g.a g.b g.c) (span (u+w) (v+w) n (h-1)) ∧
    Margin p (m*scale g.a g.b g.c) (span (u+w) (v+w) n (h+1)) := by
  obtain ⟨⟨i,x⟩,⟨j,y⟩,⟨k,u1⟩,⟨l,v1⟩⟩ := fourTurns s.only c ph mean miss
  have dv (a : Nat) : scale g.a g.b g.c ∣ span (u+w) (v+w) n a :=
    Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_add (dirDiv s.trio.two) (dirDiv s.trio.three)) _)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_add (dirDiv s.trio.one) (dirDiv s.trio.three)) _)
  exact ⟨bothWays s (Nat.dvd_refl p) s.only.stage.1 s.ratio
      (twoOpposite s.only (Nat.dvd_refl p) x u1),
    Walk.meet s y.1 (dv _) (.inl y.2), Walk.meet s v1.1 (dv _) (.inr v1.2)⟩

end Wedge.Circuit
