import WheelPeriod
namespace Wedge.Wheel

variable {f : Wheel} {d h p q Q : Nat}

def comb (f : Wheel) (h d i : Nat) := i<h*d ∧ i%d<f.x

theorem teeth (f : Wheel) (l : 2≤h) (s : 2*f.x≤d)
    (a : f.W=h*d+f.x) (b : f.r+d=f.W) : f.Guard (f.comb h d) := by
  have := f.geo
  have d0 : 0<d := by omega
  have y : (h-1)*d+d=h*d := by rw [← Nat.succ_mul,show (h-1).succ=h by omega]
  constructor
  · intro i u v
    have e : i=(h-1)*d+(i-(h-1)*d) := by omega
    refine ⟨by omega,?_⟩
    rw [e,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : i-(h-1)*d<d)]
    omega
  · rintro i k u ⟨z,r⟩
    have w := Nat.div_add_mod' i d
    have t : d≤i := by
      by_cases t : i<d
      · rw [Nat.mod_eq_of_lt t] at r;omega
      omega
    rw [show i+f.r=i-d+f.W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega,by rwa [← Nat.add_mod_right (i-d) d,Nat.sub_add_cancel t]⟩
  rintro i _ ⟨u,v⟩ c
  rw [Nat.mod_eq_of_lt (by omega : i+f.x<f.W)] at c
  have w := c.2
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%d+f.x<d)] at w
  omega

theorem toothPair (f : Wheel) (l : 2≤h) (s : 2*f.x≤d)
    (a : f.W=h*d+f.x) (b : f.r+d=f.W) : f.OpenPair := by
  have r := f.teeth l s a b
  have := f.geo
  have y := Nat.mul_le_mul_right d l
  have gap (i : Nat) (u : i<f.W) (m : h*d≤i ∨ f.x≤i%d) : ¬f.D f.a i := by
    intro z
    have w := r.cover z
    rw [Nat.mod_eq_of_lt u] at w
    unfold comb at w
    omega
  refine ⟨h*d-f.x,by omega,gap _ (by omega) (.inr ?_),gap _ (by omega) (.inl (by omega))⟩
  have k : (h-1)*d+d=h*d := by rw [← Nat.succ_mul,show (h-1).succ=h by omega]
  rw [show h*d-f.x=(h-1)*d+(d-f.x) by omega,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (by omega : d-f.x<d)]
  omega

theorem family (f : Wheel) (l : 2≤h) (s : 2*f.x≤d)
    (a : f.W=h*d+f.x) (b : f.r+d=f.W) (e : Exact f.a f.b f.c p q Q) :
    p=f.H ∧ Road.Once f.a f.b f.c p f.H :=
  (classify ⟨_,f.teeth l s a b⟩ e).2.1 (f.toothPair l s a b)

def contrast : Wheel := ⟨18,37,44,by unfold region;decide +kernel⟩

theorem legal : ∃ q Q, Exact 18 37 44 62 q Q ∧ Road.Once 18 37 44 62 62 ∧
    ∀ t, ¬Period (loss 18 37 44) t 31 ∧ ¬Period (nim 18 37 44) t 31 := by
  have e := (finiteClassification _ _ _ contrast.reg).1
  obtain ⟨_,_,_,k⟩ : ∃ p q Q, Exact 18 37 44 p q Q := ⟨_,_,_,e⟩
  obtain ⟨r,h1⟩ := contrast.family (h:=3) (d:=2) (by decide) (by decide) (by decide) (by decide) k
  rw [r] at k h1
  exact ⟨_,_,k,h1,fun t => ⟨fun x => (by decide : ¬62 ∣ 31)
    (((k.2 t 31 (by decide)).1).mp x).1,fun x => (by decide : ¬62 ∣ 31)
    (((k.2 t 31 (by decide)).2).mp x).1⟩⟩

end Wedge.Wheel
