import ScalingLaw
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

/-- Red detector periods recover the original outcome period. -/
theorem faithful (s : Only o p q u v w) (d : Nat)
    (keep : ∀ n, q≤n → Red o u w n → Red o u w (n+d)) : p ∣ d := by
  by_cases y : d=0
  · rw [y];exact Nat.dvd_zero _
  have rper : Period (Red o u w) q p := by
    intro n l
    exact propext (redMod s.stage.per (by omega) l (Nat.add_mod_right _ _))
  have h := Period.stepClosed s.stage.1 rper keep
  apply ((s.stage.2 q d (by omega)).mp _).1
  intro n l
  have neg : ¬ (o n ≠ o (n+d)) := by
    intro bad
    have one (i : Nat) :
        (bit (o (n+i*(u+w))):Int)-bit (o (n+i*(u+w)+d))=
          (bit (o n):Int)-bit (o (n+d)) := by
      induction i with
      | zero => rw [Nat.zero_mul,Nat.add_zero]
      | succ i ih =>
        let a := n+i*(u+w)
        have k : q≤a := by unfold a;omega
        have m := gradient s k
        have b := gradient s (show q≤a+d by omega)
        unfold red at m b
        rw [h _ k,Nat.add_right_comm a d v,h _ (by omega),Nat.add_right_comm a d (u+w)] at b
        rw [Nat.succ_mul,← Nat.add_assoc n]
        change (bit (o (a+(u+w))):Int)-bit (o (a+(u+w)+d))=_
        change (bit (o a):Int)-bit (o (a+d))=_ at ih
        omega
    by_cases z : o n
    · apply s.swap.noColumn l
      intro i
      have := one i
      unfold bit at this
      grind -ring only
    apply s.swap.noColumn (show q≤n+d by omega)
    intro i
    rw [Nat.add_right_comm]
    have := one i
    unfold bit at this
    grind -ring only
  exact (Classical.byContradiction neg).symm

theorem color_iff (s : Only o p q u v w) (d : Nat) :
    Period (Red o u w) q d ↔ p ∣ d := by
  constructor
  · exact fun r => faithful s d (fun _ l x => by rw [r _ l];exact x)
  rintro ⟨i,rfl⟩
  rw [Nat.mul_comm]
  exact Period.mul (p:=p) (fun n l => propext (redMod s.stage.per (by omega) l
    (Nat.add_mod_right n p))) i

theorem equalForced (per : Period z 0 N) (pos : 0<N) (c : ∀ i, z i≤1)
    (mean : n*total z 0 N=N*h)
    (no : ¬ (∃ i, total z (i+1) n=h ∧ z i=0 ∧ z (i+n)=1) ∨
          ¬ (∃ i, total z (i+1) n=h-1 ∧ z i=1 ∧ z (i+n)=0) ∨
          ¬ (∃ i, total z (i+1) n=h ∧ z i=1 ∧ z (i+n)=0) ∨
          ¬ (∃ i, total z (i+1) n=h+1 ∧ z i=0 ∧ z (i+n)=1))
    (ph : 0<h) : ∀ i, total z i n=h := by
  let y (i : Nat) := total z i n
  have p0 : Period y 0 N := by
    intro i _
    exact total_eq _ _ _ _ (per.later (by omega))
  have g : total y 0 N=N*h := (avg per n).trans mean
  have down (j : Nat) (no1 : ¬ (∃ i, total z (i+1) n=j ∧ z i=1 ∧ z (i+n)=0) ∨
      ¬ (∃ i, total z (i+1) n=j+1 ∧ z i=0 ∧ z (i+n)=1)) :
      (∀ i, y i≤j) ∨ (∀ i, j<y i) := by
    have low : Period (fun i => y i≤j) 0 N := by intro i b;dsimp only;rw [p0 i b]
    have high : Period (fun i => j<y i) 0 N := by intro i b;dsimp only;rw [p0 i b]
    rcases no1 with a|a
    · by_cases e : ∃ i, j<y i
      · right
        apply everywhere high pos _ e
        intro i b
        by_cases t : j<y (i+1)
        · exact t
        have := slide z i n
        have := c i
        unfold y at *
        exact False.elim (a ⟨i,by omega,by omega,by omega⟩)
      left
      exact fun i => Nat.le_of_not_lt (fun k => e ⟨_,k⟩)
    by_cases e : ∃ i, y i≤j
    · left
      apply everywhere low pos _ e
      intro i b
      by_cases t : y (i+1)≤j
      · exact t
      have := slide z i n
      have := c (i+n)
      unfold y at *
      exact False.elim (a ⟨i,by omega,by omega,by omega⟩)
    right
    exact fun i => Nat.lt_of_not_ge (fun k => e ⟨_,k⟩)
  obtain ⟨m,e⟩ := wholeWindow per pos c mean
  change y (m+1)=h at e
  have dir : (∀ i, h≤y i) ∨ (∀ i, y i≤h) := by
    rcases no with a|a|a
    · left
      have u := down (h-1) (.inr (by rwa [Nat.sub_add_cancel ph]))
      rcases u with k|k
      · have := k (m+1);omega
      exact fun i => by have := k i;omega
    · left
      rcases down (h-1) (.inl a) with k|k
      · have := k (m+1);omega
      exact fun i => by have := k i;omega
    right
    exact (down h a).resolve_right (fun k => by have := k (m+1);omega)
  intro i
  change y i=h
  have t : total y i N=N*h := by simpa only [Nat.zero_add,g] using rotate p0 i
  rw [show N=N-1+1 by omega] at t
  have j : total y i (N-1+1) = y i + total (fun u => y (i+1+u)) 0 (N-1) := by
    suffices ∀ k, total y i (k+1)=y i+total (fun u => y (i+1+u)) 0 k from this _
    intro k
    induction k with
    | zero => change 0+y (i+0)=y i+0;rw [Nat.add_zero,Nat.zero_add,Nat.add_zero]
    | succ k ih => rw [add,ih,add,Nat.zero_add,Nat.add_right_comm i 1 k,Nat.add_assoc,Nat.add_assoc i]
  rw [j,Nat.succ_mul] at t
  rcases dir with b|b
  · have := leSum (z:=fun u => y (i+1+u)) (fun _ => b _) (N-1)
    have := b i
    omega
  have := sumLe (z:=fun u => y (i+1+u)) (fun _ => b _) (N-1)
  have := b i
  omega
end Wedge.Circuit
