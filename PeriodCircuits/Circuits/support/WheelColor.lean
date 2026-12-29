import WheelFamily
namespace Wedge.Wheel
variable (f : Wheel)
noncomputable def G := nim f.a f.b f.c
def high (n : Nat) := ¬f.O n ∧ ¬f.O (n-f.a)
def rule (n : Nat) := f.high n → (f.G n=3 ↔ ¬f.O (n-2*f.a))

theorem pair1 (n : Nat) (l : f.a≤n) : f.G n=1 ↔ f.O (n-f.a) := by
  have := f.geo
  have y := pairing (by omega : 0<f.a) (by omega : f.a<f.b) (by omega : f.b<f.c) (n-f.a)
  rw [Nat.sub_add_cancel l] at y
  exact y

theorem rule3 (n : Nat) (l : f.c≤n) (h : f.high n) :
    f.G n=3 ↔ f.G (n-f.a)=2 ∨ f.G (n-f.a)=1 ∧ f.G (n-f.b)=2 := by
  let p := (encode _ _ _ f.reg).play
  have a : p.a=f.a ∧ p.b=f.b ∧ p.c=f.c := recovered _ _ _ f.reg
  have g : p.S=f.G := by unfold Play.S;rw [a.1,a.2.1,a.2.2];rfl
  have := f.geo
  have k : p.High n := by
    unfold Play.High
    rw [g]
    have t : f.G n≠0 := h.1
    have v := mt (f.pair1 n (by omega)).mp h.2
    omega
  have t := p.color (by omega) k
  rwa [g,a.1,a.2.1] at t


def Bad (n : Nat) := f.G (n+f.H) ≠ f.G n

theorem sync {n q : Nat} (per : Period f.O q f.H) (l : q+f.a≤n) :
    (f.G (n+f.H)=0 ↔ f.G n=0) ∧ (f.G (n+f.H)=1 ↔ f.G n=1) ∧
    (f.high (n+f.H) ↔ f.high n) := by
  have a := per n (by omega)
  have b := per (n-f.a) (by omega)
  refine ⟨Iff.of_eq a,?_,?_⟩
  · rw [f.pair1 _ (by omega),f.pair1 _ (by omega),show n+f.H-f.a=n-f.a+f.H by omega,b]
  rw [high,high,a,show n+f.H-f.a=n-f.a+f.H by omega,b]

theorem highBad {n q : Nat} (per : Period f.O q f.H) (l : q+f.a≤n) (x : f.Bad n) :
    f.high n := by
  have h := f.geo
  obtain ⟨a,b,_⟩ := f.sync per l
  unfold Bad at x
  exact ⟨show f.G n≠0 by omega,mt (f.pair1 n (by omega)).mpr (by omega)⟩

theorem compare3 {n q : Nat} (per : Period f.O q f.H) (l : q+f.a≤n) 
    (h : f.high n) :
    f.Bad n ↔ (f.G n=3 ↔ f.G (n+f.H)≠3) := by
  have := f.geo
  obtain ⟨a,b,_⟩ := f.sync per l
  have z : f.G n≠0 := h.1
  have y := mt (f.pair1 n (by omega)).mp h.2
  have r : f.G n≤3 := (normalSG _ _ _ _).1
  have s : f.G (n+f.H)≤3 := (normalSG _ _ _ _).1
  unfold Bad
  omega

theorem relay {n q : Nat} (per : Period f.O q f.H) (l : q+f.b≤n)
    (b : f.Bad (n+f.a)) : f.Bad n ∧ ¬f.O (n+f.a) := by
  let p : Play := ⟨f.a,f.b,f.c,by have := f.geo;omega,by have := f.geo;omega,by have := f.geo;omega⟩
  have := f.geo
  exact (p.transmit (by change f.c≤f.a+f.b;omega) (by omega : 0<f.H) per _ l).mp b

end Wedge.Wheel
