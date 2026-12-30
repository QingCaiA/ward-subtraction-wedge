import Orbit

namespace Wedge.Play
variable (w : Play)

theorem ceiling (tri : w.c ≤ w.a+w.b) {q p : Nat} (hp : 0 < p) (per : Period w.O q p)
    (m : Nat) (hm : 0 < m) (hmul : p ∣ m*w.a) :
    Period w.S (q+w.b+(m-2)*w.a) p := by
  intro n hn
  let i := n-(m-2)*w.a
  have e : i+(m-2)*w.a=n := by unfold i;omega
  have g : q+w.b ≤ i := by omega
  apply Classical.byContradiction
  intro bad
  have b : w.Bad p (i+(m-2)*w.a) := by rw [e];exact bad
  obtain ⟨z,run⟩ := (w.chain tri hp per i g (m-2)).mp b
  have := w.hb
  have t := w.mismatchHigh per (by omega) z
  obtain ⟨j,lo,hi,u⟩ := w.firstHit per m hm hmul i (by omega) t
  exact run j lo (by omega) u

def Gate (q p m s : Nat) :=
  q+w.a ≤ s ∧
  (∀ i, q+w.a ≤ i → i < q+w.b → w.Bad p i → i < s) ∧
  (∀ i, q+w.b ≤ i → i < q+w.b+w.a → w.Bad p i →
    ∃ j, 0 < j ∧ j+2 ≤ m ∧ w.O (i+j*w.a) ∧ i+(j-1)*w.a < s)

theorem gate (tri : w.c ≤ w.a+w.b) {q p : Nat} (hp : 0 < p) (per : Period w.O q p)
    (m : Nat) (hm : 0 < m) (hmul : p ∣ m*w.a) (s : Nat) (hs : q+w.a ≤ s) :
    Period w.S s p ↔ w.Gate q p m s := by
  have a := w.ha
  have b := w.hb
  constructor
  · intro g
    refine ⟨hs,?_,?_⟩
    · intro i _ _ bad
      exact Nat.lt_of_not_ge fun h => bad (g _ h)
    intro i lo _ bad
    have t := w.mismatchHigh per (by omega) bad
    obtain ⟨j,u,v,e⟩ := w.firstHit per m hm hmul i (by omega) t
    suffices ∀ k, 0 < k → k+2 ≤ m → w.O (i+k*w.a) →
        ∃ l, 0 < l ∧ l+2 ≤ m ∧ w.O (i+l*w.a) ∧ i+(l-1)*w.a < s from this j u v e
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x y z
      by_cases small : i+(k-1)*w.a < s
      · exact ⟨k,x,y,z,small⟩
      have eq := g (i+(k-1)*w.a) (by omega)
      by_cases earlier : ∃ l, 0 < l ∧ l ≤ k-1 ∧ w.O (i+l*w.a)
      · obtain ⟨l,f,h,h'⟩ := earlier
        exact ih l (by omega) f (by omega) h'
      exact False.elim (((w.chain tri hp per i lo (k-1)).mpr
        ⟨bad,fun l f h h' => earlier ⟨l,f,h,h'⟩⟩) eq)
  · rintro ⟨_,initial,bound⟩ n hn
    apply Classical.byContradiction
    intro g
    by_cases e : n < q+w.b
    · have := initial n (by omega) e g
      omega
    let r := (n-(q+w.b))%w.a
    let k := (n-(q+w.b))/w.a
    let i := q+w.b+r
    have hr : r < w.a := Nat.mod_lt _ a
    have hi : i+k*w.a = n := by
      have u : r+k*w.a=n-(q+w.b) := by
        unfold r k
        rw [Nat.mul_comm,Nat.mod_add_div]
      unfold i;omega
    have h₀ : q+w.b ≤ i := by unfold i;omega
    have bad : w.Bad p (i+k*w.a) := by rw [hi]; exact g
    obtain ⟨h,run⟩ := (w.chain tri hp per i h₀ k).mp bad
    obtain ⟨j,u,_,z,le⟩ := bound i h₀ (by unfold i;omega) h
    by_cases t : j ≤ k
    · exact run j u t z
    have := Nat.mul_le_mul_right w.a (show k ≤ j-1 by omega)
    omega

end Wedge.Play
