import FanArc

namespace Wedge.Fan
variable {f : Fan} {j i m l : Nat}

def start (f : Fan) := if f.s=0 then (f.T-1)*f.H+f.c+f.W else f.onset

theorem flat (s : f.s=0) (h : f.T≤m) (l : i<f.W) :
    (f.U m i ↔ f.band f.T i) ∧ (f.B m i ↔ f.band f.T i) ∧ (f.D m i ↔ f.band f.T i) := by
  unfold B U D first second trim
  rw [bandMax h (by omega : i<f.W+f.x)]
  grind -ring only

theorem flatV (s : f.s=0) (h : f.T≤j) (l : i<f.W+f.x) :
    f.V j i ↔ f.V f.T i := by
  unfold V first
  rw [bandMax h (by omega : i-f.x<f.W+f.x)]
  grind -ring only

theorem flatSteady (s : f.s=0) (l : f.T-1≤j) (hi : i<f.H)
    (edge : f.T≤j ∨ f.c+f.W≤i) :
    f.O ((j+1)*f.H+i)=f.O (j*f.H+i) := by
  have := f.geo
  apply propext
  by_cases r : i<f.a
  · obtain ⟨m,v,h,rfl⟩ := locate r
    rw [f.atA _ h,f.atA _ h,(flat s (by omega : f.T≤j+1+m) h.1).1,
      (flat s (by omega : f.T≤j+m) h.1).1]
  by_cases r1 : i<2*f.a
  · obtain ⟨m,v,h,u⟩ := locate (by omega : i-f.a<f.a)
    rw [show i=f.a+(m*f.W+v) by omega,← Nat.add_assoc,← Nat.add_assoc (j*f.H),f.atB _ h,
      f.atB _ h,(flat s (by omega : f.T≤j+1+m) h.1).2.1,(flat s (by omega : f.T≤j+m) h.1).2.1]
  by_cases r2 : i<f.c
  · have u : i-2*f.a<f.W+f.x := by omega
    rw [show i=2*f.a+(i-2*f.a) by omega,← Nat.add_assoc,← Nat.add_assoc (j*f.H),
      (f.rowLaw _).rim _ u,(f.rowLaw _).rim _ u,flatV s (by omega : f.T≤j+1) u,flatV s (by omega : f.T≤j) u]
  obtain ⟨m,v,h,u⟩ := locate (by omega : i-f.c<f.a)
  have t : f.T≤j+m := by
    by_cases g : m=0
    · rw [g,Nat.zero_mul] at u;have := h.1;omega
    omega
  rw [show i=f.c+(m*f.W+v) by omega,← Nat.add_assoc,← Nat.add_assoc (j*f.H),
    f.atD _ h,f.atD _ h,(flat s (by omega : f.T≤j+1+m) h.1).2.2,(flat s t h.1).2.2]

theorem sharp (f : Fan) : Stretch.Sharp f.O f.start f.H := by
  have := f.geo
  unfold start
  split
  next s =>
    refine ⟨?_,by omega,?_⟩
    · intro n lo
      let m := n/f.H
      let i := n%f.H
      have r : i<f.H := Nat.mod_lt _ (by omega)
      have e : m*f.H+i=n := Nat.div_add_mod' _ _
      have l : f.T-1≤m := by
        by_cases k : f.T-1≤m
        · exact k
        have g := Nat.mul_le_mul_right f.H (by omega : m+1≤f.T-1)
        rw [Nat.succ_mul] at g
        omega
      have u : f.T≤m ∨ f.c+f.W≤i := by
        by_cases k : f.T≤m
        · exact .inl k
        rw [show f.T-1=m by omega] at lo
        omega
      rw [show n+f.H=(m+1)*f.H+i by rw [Nat.succ_mul];omega,← e]
      exact flatSteady s l r u
    let v := f.W-1
    have k : f.cell 0 v := firstCell (by unfold v;omega)
    have neg : ¬f.D (f.T-1+0) v := by
      rintro (⟨n,_,a,t,_⟩|q)
      · have h : f.h≤n := by
          by_cases u : n<f.h
          · have g := Nat.mul_le_mul_right f.r (by omega : n+1≤f.h)
            rw [Nat.succ_mul] at g;unfold v at t;omega
          omega
        have := Nat.mul_le_mul_right f.k h;omega
      unfold first at q;omega
    have pos : f.D (f.T-1+1+0) v := by
      left
      unfold v
      exact ⟨f.h,by omega,by omega,by omega,by omega⟩
    rw [show (f.T-1)*f.H+f.c+f.W-1+f.H=(f.T-1+1)*f.H+f.c+(0*f.W+v) by
          rw [Nat.succ_mul,Nat.zero_mul];unfold v;omega,
        show (f.T-1)*f.H+f.c+f.W-1=(f.T-1)*f.H+f.c+(0*f.W+v) by
          rw [Nat.zero_mul];unfold v;omega]
    exact fun e => neg ((f.atD _ k).mp (e ▸ (f.atD _ k).mpr pos))
  next s => exact f.exactStart (by omega)

theorem startLe (f : Fan) : f.start≤f.endRow*f.H := by
  have := f.geo
  have a := Nat.succ_mul (f.endRow-1) f.H
  rw [show (f.endRow-1).succ=f.endRow by omega] at a
  have b := Nat.mul_le_mul_right f.H (by omega : f.T-1≤f.endRow-1)
  unfold start onset
  split <;> omega

end Wedge.Fan

