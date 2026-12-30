import RippleMark
import OrbitOrder
import PhaseTogether
namespace Wedge.Ripple
open Road Circuit
set_option maxHeartbeats 1800000

def wheel (f : Ripple) : Wheel := ⟨f.a,f.b,f.c,f.domain.1⟩

theorem conflict (f : Ripple) : ¬f.wheel.Clear := by
  have := f.geo
  have u : f.wheel.W=f.W := by change f.c-f.b=_;omega
  have x : f.wheel.x=4 := by change f.b-2*f.a=_;omega
  have z : f.wheel.r=6 := by
    unfold Wheel.r
    rw [u]
    exact f.domain.2.2
  rintro ⟨P,g⟩
  have walk (i : Nat) (v : i≤f.h) : P ((6*i+5)%f.W) := by
    induction i with
    | zero =>
      rw [Nat.mod_eq_of_lt (by omega : 6*0+5<f.W)]
      exact g.seed _ (by omega) (by omega)
    | succ i ih =>
      have r := ih (by omega)
      rw [Nat.mod_eq_of_lt (by omega : 6*i+5<f.W)] at r
      have y := g.step _ (by omega) (by omega) r
      rwa [show 6*i+5+f.wheel.r=6*(i+1)+5 by omega,u] at y
  have y := walk f.h (Nat.le_refl _)
  rw [show 6*f.h+5=f.W by rfl,Nat.mod_self] at y
  apply g.apart _ (by omega) y
  rw [Nat.mod_eq_of_lt (by omega)]
  exact g.seed _ (by omega) (by omega)

theorem exactH (f : Ripple) : ∃ Q, Exact f.a f.b f.c f.H f.start Q ∧
    Once f.a f.b f.c f.H f.H ∧ f.H=hitGcd f.a f.b f.c f.H := by
  have := f.geo
  have e := (finiteClassification f.a f.b f.c f.domain.1).1
  have h := primitive e
  have r := (onset e).2
  rw [h,r] at e
  have v := Stretch.named f.domain.1 e (.inr (.inl rfl))
  obtain ⟨a,_,b⟩ := v.2.2.2.2
  exact ⟨_,e,.inr (.inl ⟨rfl,Nat.dvd_refl _,mt a.mp (by omega),mt b.mp (by omega)⟩),v.2.2.2.1⟩

theorem scaled (f : Ripple) {g : Nat} (gp : 0<g) :
    region (g*f.a) (g*f.b) (g*f.c) ∧
    ∃ Q, Exact f.a f.b f.c f.H f.start Q ∧
      Exact (g*f.a) (g*f.b) (g*f.c) (g*f.H) (g*f.start) (g*Q) ∧
      Once (g*f.a) (g*f.b) (g*f.c) (g*f.H) (g*f.H) ∧
      g*f.H=hitGcd (g*f.a) (g*f.b) (g*f.c) (g*f.H) := by
  obtain ⟨Q,e,_⟩ := f.exactH
  have h := regionScale f.domain.1 gp
  have t := exactScale f.domain.1 e gp
  have z := Stretch.named h t (.inr (.inl (Nat.left_distrib g f.a f.c)))
  have := h.1;have := h.2.1
  obtain ⟨a,y,b⟩ := z.2.2.2.2
  have s : g*f.H=g*f.a+g*f.c := Nat.left_distrib _ _ _
  exact ⟨h,Q,e,t,.inr (.inl ⟨s,y.mpr s,mt a.mp (by omega),mt b.mp (by omega)⟩),z.2.2.2.1⟩

theorem noDivisor (f : Ripple) {d : Nat} (pos : 0<d) (lt : d<f.H) :
    ∀ n, ¬Period (loss f.a f.b f.c) n d ∧ ¬Period (nim f.a f.b f.c) n d := by
  obtain ⟨_,e,_⟩ := f.exactH
  have no : ¬f.H ∣ d := fun g => Nat.not_le_of_gt lt (Nat.le_of_dvd pos g)
  exact fun i => ⟨fun y => no (((e.2 _ _ pos).1.mp y).1),fun y => no (((e.2 _ _ pos).2.mp y).1)⟩

theorem givenFamily (k : Nat) (lo : 2≤k) :
    let a := 17*k+2
    let b := 34*k+8
    let c := 34*k+25
    let H := 51*k+27
    region a b c ∧ (∃ Q, Exact a b c H ((3*k+6)*H-4) Q ∧ Once a b c H H) ∧
    (∀ d, 0<d → d<H → ∀ i, ¬Period (loss a b c) i d ∧ ¬Period (nim a b c) i d) := by
  let f : Ripple := ⟨2,k,by decide,lo⟩
  have z := f.geo
  have r : f.h=2 := rfl
  have m : f.k=k := rfl
  rw [r,m] at z
  have y : f.W=17 := by omega
  rw [y,Nat.mul_comm k 17] at z
  have eq : f.H=51*k+27 := by omega
  have st : f.start=(3*k+6)*(51*k+27)-4 := by
    unfold start
    rw [eq,y,show f.last=3*k+6 by omega]
  obtain ⟨Q,e,t,_⟩ := f.exactH
  dsimp only
  rw [show 17*k+2=f.a by omega,show 34*k+8=f.b by omega,show 34*k+25=f.c by omega,← st,← eq]
  exact ⟨f.domain.1,⟨Q,e,t⟩,fun _ => f.noDivisor⟩

end Wedge.Ripple

