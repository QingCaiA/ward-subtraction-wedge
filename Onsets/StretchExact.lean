import StretchSG
namespace Wedge.Stretch
open Lift

def Sharp {α : Sort _} (x : Nat → α) (q p : Nat) :=
  Period x q p ∧ 0<q ∧ x (q-1+p) ≠ x (q-1)

variable {f : Nat → Nat} {α : Sort _} {x y : Nat → α} {o z : Nat → Prop}
  {q Q p P i n a b c : Nat}

theorem Blocks.atBase (h : ScaleMap f) (u : Blocks x y f) (n : Nat) :
    y (f n)=x n := u n _ (Nat.le_refl _) (h.inc _ _ (by omega))

theorem Blocks.prev (h : ScaleMap f) (u : Blocks x y f) (l : 0<n) :
    y (f n-1)=x (n-1) := by
  have j := h.inc (n-1) n (by omega)
  exact u _ _ (by omega) (by rw [Nat.sub_add_cancel l];omega)

theorem Blocks.atChange (h : ScaleMap f) (u : Blocks o z f) (n : Nat) :
    jump z (f n) ↔ jump o n := by
  unfold jump old
  rw [u.atBase h]
  by_cases k : 0<n
  · have := h.inc _ _ k
    rw [u.prev h k,and_iff_right k,and_iff_right (by omega : 0<f n)]
  simp [show n=0 by omega,h.zero]

theorem Blocks.only (h : ScaleMap f) (u : Blocks o z f) (j : jump z i) :
    ∃ n, i=f n ∧ jump o n := by
  obtain ⟨n,l,r⟩ := h.locate i
  by_cases e : i=f n
  · exact ⟨_,e,(u.atChange h n).mp (e ▸ j)⟩
  exact False.elim (j (by rw [old,and_iff_right (by omega : 0<i),u _ _ l r,
    u n (i-1) (by omega) (by omega)]))

theorem Blocks.transport (h : ScaleMap f) (u : Blocks x y f) (step : ∀ n, f (n+p)=f n+P)
    (r : Sharp x q p) : Sharp y (f q) P := by
  obtain ⟨a,b,c⟩ := r
  have := h.inc _ _ b
  refine ⟨?_,by omega,?_⟩
  · intro i l
    obtain ⟨n,y1,y2⟩ := h.locate i
    have le : q≤n := by have := h.mono (n+1) q;omega
    rw [u n i y1 y2,u (n+p) (i+P) (by rw [step];omega)
      (by rw [show n+p+1=n+1+p by omega,step];omega),a _ le]
  rw [show f q-1+P=f (q+p)-1 by rw [step];omega,u.prev h (by omega : 0<q+p),
    u.prev h b,show q+p-1=q-1+p by omega]
  exact c

theorem exactFrom (h : region a b c) (p0 : 0<p)
    (r : Sharp (loss a b c) q p) (s : Sharp (nim a b c) Q p)
    (minim : ∀ d, 0<d → Period (loss a b c) q d → p≤d) :
    Exact a b c p q Q := by
  obtain ⟨T,e⟩ := (allInputs a b c h).1
  have h₁ := ((e _ _ p0).1).mp r.1
  have h₂ := ((e _ _ p0).2).mp s.1
  have z := Nat.le_of_dvd p0 h₁.1
  have j := minim _ T (((e q _ T).1).mpr ⟨Nat.dvd_refl _,h₁.2⟩)
  have E := Nat.le_antisymm z j
  rw [E] at e h₁ h₂
  have m (t : Nat) (k : t<q) (f : ∀ i d, 0<d → (Period (loss a b c) i d ↔ p ∣ d ∧ t≤i)) :
      False := r.2.2 (((f (q-1) p p0).mpr ⟨Nat.dvd_refl _,by omega⟩) _ (Nat.le_refl _))
  have n (t : Nat) (k : t<Q) (f : ∀ i d, 0<d → (Period (nim a b c) i d ↔ p ∣ d ∧ t≤i)) :
      False := s.2.2 (((f (Q-1) p p0).mpr ⟨Nat.dvd_refl _,by omega⟩) _ (Nat.le_refl _))
  have F := Nat.le_antisymm h₁.2 (Nat.le_of_not_gt (fun k => m _ k (fun _ _ t => (e _ _ t).1)))
  have G := Nat.le_antisymm h₂.2 (Nat.le_of_not_gt (fun k => n _ k (fun _ _ t => (e _ _ t).2)))
  rw [F,G] at e
  exact ⟨p0,e⟩

end Wedge.Stretch
