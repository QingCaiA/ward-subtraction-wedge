import Density
namespace Wedge.Ledger
variable {o : Nat → Prop} {p q u v w : Nat}

theorem terminalCap (h : Stage o p q) (a : Triangle o q u v w)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w) :
    J o u v w q ≤ u ∧ (J o u v w q = u ↔ p ∣ u+v ∧ p ∣ u+w) := by
  have A := average h a.rot.rot
  have B := average h a.swap
  have C := average h a
  have s := coverMass h a
  let R := (2*(Z o p q:Int)+M o p q (v+w) u)
  let V := (v:Int)*M o p q (u+w) v
  let W := (w:Int)*M o p q (u+v) w
  have eq : (p:Int)*J o u v w q+V+W=(u:Int)*R := by
    unfold J V W R
    rw [Int.mul_sub,Int.mul_add]
    rw [Int.mul_add,Int.mul_left_comm (u:Int) 2]
    rw [Int.add_mul] at A B C
    omega
  have cap : (u:Int)*R ≤ (p:Int)*u := by
    rw [Int.mul_comm (p:Int)]
    exact Int.mul_le_mul_of_nonneg_left (by unfold R;omega) (Int.natCast_nonneg _)
  have l : 0 ≤ V := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have r : 0 ≤ W := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have pos : (0:Int)<p := by have := h.1;omega
  constructor
  · exact Int.le_of_mul_le_mul_left (by omega : (p:Int)*J o u v w q ≤ (p:Int)*u) pos
  constructor
  · intro e
    have vs : V=0 := by rw [e] at eq;omega
    have ws : W=0 := by rw [e] at eq;omega
    constructor
    · apply (noMarks h a.rot.rot pu).mp
      unfold W at ws
      have := Int.eq_of_mul_eq_mul_left (show (w:Int) ≠ 0 by omega) (ws.trans (Int.mul_zero _).symm)
      omega
    · apply (noMarks h a.swap pu).mp
      unfold V at vs
      have := Int.eq_of_mul_eq_mul_left (show (v:Int) ≠ 0 by omega) (vs.trans (Int.mul_zero _).symm)
      omega
  · rintro ⟨m,n⟩
    have E : R=p := by
      have := s.2 ((h.2 _ _ (by omega : 0<u+v)).mpr ⟨m,Nat.le_refl _⟩)
        ((h.2 _ _ (by omega : 0<u+w)).mpr ⟨n,Nat.le_refl _⟩)
      unfold R;omega
    have vs : V=0 := by unfold V;rw [(noMarks h a.swap pu).mpr n];simp
    have ws : W=0 := by unfold W;rw [(noMarks h a.rot.rot pu).mpr m];simp
    rw [vs,ws,E,Int.add_zero,Int.add_zero,Int.mul_comm (u:Int)] at eq
    exact Int.eq_of_mul_eq_mul_left (by omega : (p:Int) ≠ 0) eq

theorem lastHit (h : Stage o p q) (a : Triangle o q u v w) (pu : 0 < u) (pv : 0 < v) (pw : 0 < w)
    (hit : p ∣ u+v) {j : Nat} (b : q=j+1) :
    defect o (u+v) w j=1 := by
  have per := (h.2 q _ (by omega : 0<u+v)).mpr ⟨hit,Nat.le_refl _⟩
  have x : o (j+(u+v)) ≠ o j := by
    intro g
    have y : Period o j (u+v) := by
      intro n l
      by_cases e : n=j
      · rwa [e]
      exact per n (by omega)
    have := ((h.2 _ _ (by omega : 0<u+v)).mp y).2
    omega
  have A := a.law.push j
  have B := a.law.rot.push j
  have C := a.law.rot.rot.push j
  have s : o (j+(u+v)) ↔ ¬o (j+u) ∧ ¬o (j+v) ∧ ¬o (j+w) := by
    have t := a.law.right _ (a.back (j+(u+v)) (by omega))
    rw [show j+(u+v)+u=j+u+(u+v) by omega,per (j+u) (by omega),
      show j+(u+v)+v=j+v+(u+v) by omega,per (j+v) (by omega),
      show j+(u+v)+w=j+w+(u+v) by omega,per (j+w) (by omega)] at t
    exact t
  have z : ¬o j := fun m => x (propext (iff_of_true (s.mpr ⟨A m,B m,C m⟩) m))
  have y : o (j+(u+v)) := Classical.byContradiction (fun k => x (propext (iff_of_false k z)))
  exact (iffHole a.law j).mpr ⟨⟨z,s.mp y⟩,y⟩

theorem full (h : Stage o p q) (a : Triangle o q u v w)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w) (n : Nat) :
    J o u v w n ≤ u ∧ (J o u v w n = u ↔ p ∣ u+v ∧ p ∣ u+w ∧ q ≤ n) := by
  have cap := terminalCap h a pu pv pw
  by_cases l : q ≤ n
  · have t : J o u v w n=J o u v w q := by
      unfold J
      rw [terminal h a.rot.rot l,terminal h a.swap l,terminal h a l]
    rw [t,and_iff_left l]
    exact cap
  have m := mono a.law (show n ≤ q by omega)
  refine ⟨by omega,?_,?_⟩
  · intro e
    obtain ⟨d,f⟩ := cap.2.mp (by omega)
    have b : q=q-1+1 := by omega
    have g := (rise a.law (q-1)).1
    rw [← b,lastHit h a pu pv pw d b,lastHit h a.rot.rot.swap pu pw pv f b] at g
    have u₁ : defect o (v+w) u (q-1) ≤ 1 := smallBit _
    have y := mono a.law (show n ≤ q-1 by omega)
    omega
  · rintro ⟨_,_,z⟩;omega

end Wedge.Ledger
