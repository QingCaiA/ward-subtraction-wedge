import FiveMain

namespace Wedge.Five
open Single Stretch Lift Lift.Merge.Refine
variable {a b c p q Q u v w m : Nat}

theorem clearWindows (h : region a b c) (e : Exact a b c p q Q)
    (r : Order a b c u v w) (s L : Nat) (wide : b+c≤L)
    (cut : s≤(b-a)/(c-b)*(a+c)+b ∨ q<s ∨ (u=b ∧ q+a<s+b)) :
    Mesh 2 (Slice (loss a b c) u v w s L) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,⟨j,t,lo,bound,early,_,ab,other⟩,_⟩ := atWindow h e r s L wide bad
  have z := h.1
  have y := h.2.2.2.2
  have := Nat.div_add_mod' (b-a) (c-b)
  have le : (b-a)/(c-b) ≤ j := by
    apply Nat.le_of_not_gt
    intro f
    have g := Nat.mul_le_mul_right (c-b) (show j+1≤(b-a)/(c-b) by omega)
    rw [Nat.succ_mul] at g
    omega
  have := Nat.mul_le_mul_right (a+c) le
  by_cases e1 : u=b
  · have := ab e1;omega
  have := other e1;omega

theorem scaledOne (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (low : u=a ∨ v=a) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w)
    (bound : width a b c < 2*scale a b c) :
    p=u+v ∧ Exact a b c (u+v) q Q := by
  apply onNarrow h e arr low hit x y
  intro m hi le
  have := Nat.mul_le_mul_right (scale a b c) (show 2≤m by omega)
  omega

theorem sizeChecked (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) (eq : u+v=m*p) :
    let g := scale a b c
    m*g≤(u+w)%p ∧ (u+w)%p+m*g≤p ∧
    m*g≤(v+w)%p ∧ (v+w)%p+m*g≤p ∧ (u+w)%p≠(v+w)%p ∧
    2*(m*g)<p ∧ 2*(m*m)*g<u+v ∧ m*g≤a ∧
    (u=a ∨ v=a → m*g≤(c-b)-2*min (b-2*a) ((b-a)%(c-b)-(b-2*a))) := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨h1,h2⟩,⟨h3,h4⟩,h5⟩ := Single.necessary h e arr hit x y eq
  exact ⟨h1,h2,h3,h4,h5⟩

theorem checked (a b c : Nat) (h : region a b c) :
    let g := (encode a b c h).play
    let p := g.scanP
    let q := g.scanO
    let Q := g.scanG
    (0<p ∧ ∀ s d, 0<d →
      (Period (loss a b c) s d ↔ p ∣ d ∧ q≤s) ∧
      (Period (nim a b c) s d ↔ p ∣ d ∧ Q≤s)) ∧
    (p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c) ∧
    (∀ u v w, Arrangement a b c u v w → p ∣ u+v → ¬p ∣ u+w → ¬p ∣ v+w →
      Survives a b c u v w p ((u+v)/p) ∧
      (Safe a b c u v w → p=u+v ∧ Exact a b c (u+v) q Q)) ∧
    ((∃ n, q≤n ∧ loss a b c n ∧ loss a b c (n+(a+b-c)) ∧ loss a b c (n+(b+c-a))) →
      p=a+c ∧ ¬Multiple a b c p ∧ p=hitGcd a b c p ∧ Exact a b c (a+c) q Q) ∧
    (Multiple a b c p ∨ CapTest a b c p ∨ ShortTriple a b c q →
      p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) ∧
    (∀ u v w, Order a b c u v w → ∀ s L, b+c≤L → ¬Mesh 2 (Slice (loss a b c) u v w s L) →
      u≠a ∧ Band a b c u s q ∧ ∃ n, n+b<s ∧ s≤n+b+a ∧ BlockedB (loss a b c) a b c n) ∧
    (p ∣ a+b → Q=q+a ∧ ∀ n, q+a≤n → nim a b c n≤2) :=
  ordinary a b c h

end Wedge.Five
