import Parents
namespace Wedge.Play
variable (w : Play)

def clear (D d n L : Nat) : Prop :=
  ∀ i : Nat, n ≤ i → i < n+L → ¬ (w.O i ∧ w.O (i+D-d))

def Criterion (p q D d L : Nat) : Prop :=
  (p ∣ D ↔ ∃ n, w.clear D d n L) ∧
  (∀ n, w.clear D d n L → (∀ i, n ≤ i → ¬(w.O i ∧ w.O (i+D-d))) ∧ p ∣ D ∧ q ≤ n+w.c) ∧
  (p ∣ D → ∀ n, q ≤ n → w.clear D d n L)

theorem markNat {d e f : Nat} (tri : d ≤ e+f) (i : Nat) :
    w.mark d e f i ↔ (w.O i ∧ w.O (i+(e+f)-d)) := by
  unfold mark Z
  rw [show (i:Int)+e+f-d=↑(i+(e+f)-d) by omega,w.tag,w.tag];rfl

theorem backward (s : w.Zone) {d e f i : Int} (h : w.Face d e f) (lo : d ≤ i) (m : w.mark d e f i) :
    ∃ j : Int, i-(d+f) ≤ j ∧ j < i ∧ w.mark d e f j := by
  have := w.ha
  have := w.hb
  have := w.hc
  rcases w.threeParents h lo m with u|v|⟨t,R⟩
  · exact ⟨_,by unfold Face at h;omega,by unfold Face at h;omega,u⟩
  · exact ⟨_,by omega,by unfold Face at h;omega,v⟩
  · rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact False.elim ((w.noRect s.1 _).2 R)
    · exact ⟨_,by omega,by omega,t⟩
    · exact False.elim ((w.noRect s.1 _).1 R)

theorem persistentBlank (s : w.Zone) {d e f n L : Nat} (h : w.Face d e f)
    (len : L = d + f) (tri : d ≤ e+f) (b : w.clear (e+f) d n L) :
    ∀ i : Nat, n ≤ i → ¬(w.O i ∧ w.O (i+(e+f)-d)) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro lo x
    by_cases u : i < n+L
    · exact b _ lo u x
    obtain ⟨j,a,c,g⟩ := w.backward s h (by omega) ((w.markNat tri i).mpr x)
    apply ih j.toNat (by omega) (by omega)
    apply (w.markNat tri _).mp
    rwa [show (↑j.toNat:Int)=j by omega]

theorem liftPeriod {D d n e f : Nat} (L : MoveLaw w.O e f d) (eq : D=e+f)
    (clearance : ∀ i : Nat, n ≤ i → ¬(w.O i ∧ w.O (i+D-d))) :
    Period w.O (n+w.c) D := by
  have := w.ha
  have := w.hb
  have := w.hc
  subst D
  have lift (i : Nat) (lo : n ≤ i) (z : w.O i) : w.O (i+(e+f)) :=
    (L.splitPair i z).mpr (fun u => clearance i lo ⟨z,u.2⟩)
  intro i lo
  apply propext
  refine ⟨?_,lift i (by omega)⟩
  intro z
  apply Classical.byContradiction
  intro r
  have B (l : Nat) (hd : l ≤ w.c) (u : w.O (i-l)) :
      w.O (i+(e+f)-l) := by
    rw [show i+(e+f)-l=i-l+(e+f) by omega]
    exact lift _ (by omega) u
  apply ((w.lawO _).mpr _) z
  rcases (w.lawO _).mp r with k|k|k
  · exact .inl ⟨by omega,B _ (by omega) k.2⟩
  · exact .inr (.inl ⟨by omega,B _ (by omega) k.2⟩)
  · exact .inr (.inr ⟨by omega,B _ (by omega) k.2⟩)

theorem entryTest (s : w.Zone) {d e f p q Q L : Nat} (h : w.Face d e f)
    (len : L = d + f) (tri : d ≤ e+f)
    (law : MoveLaw w.O e f d) (ex : Exact w.a w.b w.c p q Q) :
    w.Criterion p q (e+f) d L := by
  have := w.ha
  have := w.hb
  have := w.hc
  have pos : 0 < e+f := by unfold Face at h;omega
  have before (n : Nat) (b : w.clear (e+f) d n L) :=
    ((ex.2 _ _ pos).1).mp (w.liftPeriod law rfl (w.persistentBlank s h len tri b))
  have after (div : p ∣ e+f) (n : Nat) (lo : q ≤ n) : w.clear (e+f) d n L := by
    have per : Period w.O q (e+f) := ((ex.2 q _ pos).1).mpr ⟨div,Nat.le_refl _⟩
    rintro i k _ ⟨x,y⟩
    exact (law.splitPair _ x).mp ((Iff.of_eq (per _ (by omega))).mpr x) ⟨by omega,y⟩
  exact ⟨⟨fun g => ⟨q,after g _ (Nat.le_refl _)⟩,fun ⟨n,b⟩ => (before n b).1⟩,
    fun n b => ⟨w.persistentBlank s h len tri b,before n b⟩,after⟩

theorem threeWindows {p q Q : Nat} (s : w.Zone) (ex : Exact w.a w.b w.c p q Q) :
    w.Criterion p q (w.a+w.b) w.c (w.b+w.c) ∧
    w.Criterion p q (w.a+w.c) w.b (w.b+w.c) ∧
    w.Criterion p q (w.b+w.c) w.a (w.a+w.c) := by
  have := w.ha
  have := w.hb
  have := w.hc
  have g := s
  unfold Zone Narrow at g
  exact ⟨w.entryTest s (.inl ⟨rfl,rfl,rfl⟩) (by omega) (by omega) w.lawO ex,
    w.entryTest s (.inr (.inl ⟨rfl,rfl,rfl⟩)) (by omega) (by omega) w.lawO.rot.rot.swap ex,
    w.entryTest s (.inr (.inr ⟨rfl,rfl,rfl⟩)) (by omega) (by omega) w.lawO.rot ex⟩

end Wedge.Play

