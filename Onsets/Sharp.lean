import WindowResult
namespace Wedge.Lift
open Necklace

variable {a b c u v w n p q Q : Nat} {i j : Int}

theorem X.counts (x : X o u v w i n) :
    ∃ r s t : Nat, n=r*u+s*v+t*w ∧ i=(r:Int)-s-t := by
  induction x with
  | root => exact ⟨0,0,0,by simp,by simp⟩
  | @step n d j k _ e _ ih =>
    obtain ⟨r,s,t,h,h1⟩ := ih
    rcases e with ⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨r+1,s,t,by rw [Nat.succ_mul];omega,by omega⟩
    · exact ⟨r,s+1,t,by rw [Nat.succ_mul];omega,by omega⟩
    exact ⟨r,s,t+1,by rw [Nat.succ_mul];omega,by omega⟩

theorem zeroAB (h : region a b c) (x : X o b a c 0 n) (lo : 1≤n) (hi : n≤b+c) :
    n=a+b ∨ n=b+c := by
  obtain ⟨_,_,_,hb,hc,w⟩ := Ledger.setup h (allInputs a b c h).1
  obtain ⟨r,s,t,eq,g⟩ := x.counts
  have u := Nat.mul_le_mul_left t (by omega : a≤c)
  have v := Nat.mul_le_mul_right a (show r≤s+t by omega)
  rw [Nat.add_mul] at v
  have f : r≤1 := by
    by_cases l : 2≤r
    · have k := Nat.mul_le_mul_right a l
      have k1 := Nat.mul_le_mul_right b l
      omega
    omega
  rcases (show (r=0 ∧ s=0 ∧ t=0) ∨ (r=1 ∧ s=1 ∧ t=0) ∨ (r=1 ∧ s=0 ∧ t=1) by omega)
    with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp at eq <;> omega

theorem firstAB (h : region a b c) :
    let o := loss a b c
    let Y := Slice o b a c 1 (b+c)
    Y (-1) ∧ Y 1 ∧ ¬Y 0 ∧ ¬Mesh 1 Y := by
  intro o Y
  obtain ⟨_,t,ha,hb,hc,w⟩ := Ledger.setup h (allInputs a b c h).1
  have hb1 := h.1
  have hc1 := h.2.2.1
  have z := Ledger.firstLoss t.law hb1 hc w hc1
  have ja : jump o a := by
    unfold jump old o
    intro eq
    have hh := (Iff.of_eq eq).mpr
    rw [z _ (by omega),z _ (by omega)] at hh
    omega
  have jb : jump o b := by
    unfold jump old o
    intro eq
    have hh := (Iff.of_eq eq).mpr
    rw [z _ (by omega),z _ (by omega)] at hh
    omega
  have v : o (b+c-a) := (z _ (by omega)).mpr (by omega)
  have bad : ¬o (b+c) := by
    have e := t.law.push _ v
    rwa [Nat.sub_add_cancel (by omega)] at e
  have x : Y (-1) := by
    have g : X o b a c 0 0 := .root
    exact ⟨a,ha,by omega,by simpa using g.step (d:=a) (e:= -1) (.inr ⟨.inl rfl,rfl⟩) (by simpa using ja)⟩
  have y : Y 1 := by
    have g : X o b a c 0 0 := .root
    exact ⟨b,by omega,by omega,by simpa using g.step (d:=b) (e:=1) (.inl ⟨rfl,rfl⟩) (by simpa using jb)⟩
  have no : ¬Y 0 := by
    rintro ⟨n,l,k,e⟩
    have q := e.changed (show Board o b a c from ⟨t.swap.law,by omega,ha,by omega⟩)
    rcases zeroAB h e l (by omega) with rfl|rfl
    · unfold jump old o at q
      apply q
      apply propext
      rw [z _ (by omega),z _ (by omega)]
      omega
    unfold jump old o at q
    apply q
    apply propext
    rw [z (b+c-1) (by omega)]
    exact iff_of_false bad (by omega)
  refine ⟨x,y,no,?_⟩
  intro f
  obtain ⟨k,r,g,l,m⟩ := f _ _ x y (by omega)
  exact no (by rwa [show k=0 by omega] at r)

end Wedge.Lift
