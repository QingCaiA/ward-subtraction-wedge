import Collision

namespace Wedge

namespace Play
variable (w : Play)

theorem parameters (s : w.Zone) (g : w.Positive) (l : w.b ≤ w.cut) :
    Exact w.a w.b w.c w.candidate (w.onset true) (w.onset false) ∧
    (w.clearPair w.stable (w.a+w.b) w.c ↔ w.candidate ∣ w.a+w.b) ∧
    (w.clearPair w.stable (w.a+w.c) w.b ↔ w.candidate ∣ w.a+w.c) ∧
    (w.clearPair w.stable (w.b+w.c) w.a ↔ w.candidate ∣ w.b+w.c) ∧
    (w.candidate ∣ w.a+w.b → w.onset false = w.onset true+w.a ∧
      ∀ n, w.onset true+w.a ≤ n → w.S n ≤ 2) ∧
    (w.candidate ∣ w.a+w.b ↔ ∃ n, w.blankA n) ∧
    (∀ n, w.blankA n → w.candidate ∣ w.a+w.b ∧ w.onset true ≤ n+w.c) ∧
    (∀ d, 0 < d → (w.sumTest w.stable d ↔ w.candidate ∣ d)) := by
  have := w.ha
  have := w.hb
  have := w.hc
  have t : w.c ≤ w.a+w.b := by have z := s;unfold Zone Narrow at z;omega
  have k := w.classify g t (by omega)
  have e := k.2.2.2.2
  obtain ⟨_,_,_,_,m,u,v,b⟩ := w.project s e
  have y : w.stable = w.path (2^w.bits) := by
    unfold stable
    rw [w.fromSeed s,leap_spec w.advance w.path w.orbitStep,Nat.zero_add]
  have lo : w.cut ≤ 2^w.bits := by have := k.2.1;omega
  rw [m,u,v,y]
  obtain ⟨A,H,B⟩ := w.threeScans s e lo
  obtain ⟨j,r,_⟩ := w.earlyBranch s e
  refine ⟨e,A,H,B,?_,j,r,fun _ hd => w.lateTest e lo hd⟩
  intro h
  obtain ⟨a,_,b'⟩ := w.exactSum s g l h
  exact ⟨a,b'⟩

end Play

theorem allInputs (a b c : Nat) (h : region a b c) :
    let w := (encode a b c h).play
    Exact a b c w.candidate (w.onset true) (w.onset false) ∧
    (w.clearPair w.stable (a+b) c ↔ w.candidate ∣ a+b) ∧
    (w.clearPair w.stable (a+c) b ↔ w.candidate ∣ a+c) ∧
    (w.clearPair w.stable (b+c) a ↔ w.candidate ∣ b+c) ∧
    (w.candidate ∣ a+b → w.onset false = w.onset true+a ∧
      ∀ n, w.onset true+a ≤ n → nim a b c n ≤ 2) ∧
    (w.candidate ∣ a+b ↔ ∃ n, w.blankA n) ∧
    (∀ n, w.blankA n → w.candidate ∣ a+b ∧ w.onset true ≤ n+c) ∧
    (∀ d, 0 < d → (w.sumTest w.stable d ↔ w.candidate ∣ d)) := by
  intro w
  have z := (encode a b c h).zone
  have e := w.parameters z.1 (encode a b c h).preconditions.1 z.2
  have r : w.a=a ∧ w.b=b ∧ w.c=c := recovered a b c h
  unfold Play.S at e
  rwa [r.1,r.2.1,r.2.2] at e

theorem dividesAB (a b c p q Q : Nat) (h : region a b c)
    (e : Exact a b c p q Q) (d : p ∣ a+b) :
    Q = q+a ∧ (∀ n, q+a ≤ n → nim a b c n ≤ 2) ∧
    (∀ s t, 0 < t → (Period (nim a b c) s t ↔ p ∣ t ∧ q+a ≤ s)) := by
  let w := (encode a b c h).play
  have r : w.a=a ∧ w.b=b ∧ w.c=c := recovered a b c h
  have g : Exact w.a w.b w.c p q Q := by rwa [r.1,r.2.1,r.2.2]
  obtain ⟨_,_,_,_,m,u,v,_⟩ := w.project (encode a b c h).zone.1 g
  have k := (allInputs a b c h).2.2.2.2.1
  change w.candidate ∣ a+b → w.onset false = w.onset true+a ∧
    ∀ n, w.onset true+a ≤ n → nim a b c n ≤ 2 at k
  rw [m,u,v] at k
  obtain ⟨y,z⟩ := k d
  refine ⟨y,z,fun i j pos => ?_⟩
  rw [← y]
  exact (e.2 i j pos).2

end Wedge
