import Horizon
namespace Wedge

open Classical in
noncomputable def selectFirst (P : Nat → Prop) (K : Nat) : Nat :=
  Nat.rec 0 (fun i x => if P x then x else i+1) K

theorem selectSpec (P : Nat → Prop) {m K : Nat} (l : m ≤ K) (h : P m)
    (f : ∀ i, P i → m ≤ i) : selectFirst P K = m := by
  have a (k : Nat) (e : k ≤ m) : selectFirst P k = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      open Classical in
        change (if P (selectFirst P k) then selectFirst P k else k+1) = _
      rw [ih (by omega),ite_eq_right (fun p => by have := f _ p;omega)]
  induction l with
  | refl => exact a m (Nat.le_refl _)
  | @step k _ ih =>
    open Classical in
      change (if P (selectFirst P k) then selectFirst P k else k+1) = _
    rw [ih,ite_eq_left h]

open Classical in
noncomputable def boundary {α : Sort _} (f : Nat → α) (d K : Nat) : Nat :=
  Nat.rec 0 (fun i x => if f (i+d) = f i then x else i+1) K

theorem boundaryTest {α : Sort _} (f : Nat → α) (d K s : Nat) :
    boundary f d K ≤ s ↔ ∀ i, s ≤ i → i < K → f (i+d) = f i := by
  induction K with
  | zero => change 0 ≤ s ↔ _;simp
  | succ K ih =>
    open Classical in
      change (if f (K+d) = f K then boundary f d K else K+1) ≤ s ↔ _
    split
    · rw [ih]
      constructor
      · intro u i a b
        by_cases t : i=K
        · rwa [t]
        exact u _ a (by omega)
      · exact fun u i a b => u i a (by omega)
    · rename_i h
      exact ⟨fun a i b c => False.elim (by omega),
        fun u => Classical.byContradiction fun e => h (u K (by omega) (by omega))⟩

theorem boundaryExact {α : Sort _} {f : Nat → α} {d s K : Nat}
    (e : ∀ i, Period f i d ↔ s ≤ i) (l : s ≤ K) : boundary f d K = s := by
  have a := (e s).mpr (Nat.le_refl _)
  apply Nat.le_antisymm
  · exact (boundaryTest _ _ _ _).mpr (fun i b _ => a i b)
  · apply (e _).mp
    intro i b
    by_cases k : i < K
    · exact (boundaryTest _ _ _ _).mp (Nat.le_refl _) i b k
    · exact a _ (by omega)

namespace Play
variable (w : Play)

def upperG := w.horizon+w.b+(w.b+w.c)*w.a
noncomputable def scanP := selectFirst (fun d => 0 < d ∧ echo w.O w.c w.horizon d) (w.b+w.c)
noncomputable def scanO := boundary w.O w.scanP w.horizon
noncomputable def scanG := boundary w.S w.scanP w.upperG

theorem boundedAnswer {p q Q : Nat} (s : w.Zone) (ex : Exact w.a w.b w.c p q Q) :
    p ≤ w.b+w.c ∧ q ≤ w.horizon ∧ Q ≤ w.upperG ∧
    w.scanP=p ∧ w.scanO=q ∧ w.scanG=Q := by
  have := w.ha
  have := w.hb
  have := w.hc
  have k := s
  unfold Zone Narrow at k
  have l : p ≤ w.b+w.c := by
    rcases w.cover s ex with a|a|a
    · have := Nat.le_of_dvd (by omega : 0 < w.a+w.b) a;omega
    · have := Nat.le_of_dvd (by omega : 0 < w.a+w.c) a;omega
    · exact Nat.le_of_dvd (by omega) a
  have m := w.cubic s ex
  have po (i : Nat) : Period w.O i p ↔ q ≤ i := by
    change Period (loss w.a w.b w.c) i p ↔ _
    rw [(ex.2 i p ex.1).1,and_iff_right (Nat.dvd_refl _)]
  have pg (i : Nat) : Period w.S i p ↔ Q ≤ i := by
    change Period (nim w.a w.b w.c) i p ↔ _
    rw [(ex.2 i p ex.1).2,and_iff_right (Nat.dvd_refl _)]
  have u := w.ceiling (by omega) ex.1 ((po q).mpr (Nat.le_refl _)) p ex.1 (Nat.dvd_mul_right _ _)
  have n : Q ≤ w.upperG := by
    have := (pg _).mp u
    have := Nat.mul_le_mul_right w.a (show p-2 ≤ w.b+w.c by omega)
    unfold upperG;omega
  have r : w.scanP=p := by
    apply selectSpec _ l
    · exact ⟨ex.1,fun i hi _ => (po _).mpr m i hi⟩
    · rintro d ⟨a,b⟩
      exact Nat.le_of_dvd a (((ex.2 _ _ a).1).mp (loss_extend w.ha w.hb w.hc b)).1
  refine ⟨l,m,n,r,?_,?_⟩
  · unfold scanO
    rw [r];exact boundaryExact po m
  · unfold scanG
    rw [r];exact boundaryExact pg n

theorem oneBlank {p q Q : Nat} (s : w.Zone) (ex : Exact w.a w.b w.c p q Q) :
    w.clear (w.a+w.b) w.c w.horizon (w.b+w.c) ∨
    w.clear (w.a+w.c) w.b w.horizon (w.b+w.c) ∨
    w.clear (w.b+w.c) w.a w.horizon (w.a+w.c) := by
  have m := w.cubic s ex
  obtain ⟨A,H,B⟩ := w.threeWindows s ex
  rcases w.cover s ex with a|h|b
  · exact .inl (A.2.2 a _ m)
  · exact .inr (.inl (H.2.2 h _ m))
  · exact .inr (.inr (B.2.2 b _ m))

end Play
end Wedge

