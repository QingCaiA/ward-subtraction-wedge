import Barrier
import Masks

namespace Wedge

theorem minimumExists (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ i, P i → n ≤ i := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases x : ∃ i, i < n ∧ P i
    · obtain ⟨i,f,g⟩ := x
      exact ih i f g
    · exact ⟨n,hn,fun i hi => Nat.le_of_not_gt fun g => x ⟨i,g,hi⟩⟩

open Classical in
noncomputable def leastTrue (P : Nat → Prop) :=
  if h : ∃ n, P n then Classical.choose (minimumExists P h) else 0

theorem leastSpec (P : Nat → Prop) (h : ∃ n, P n) :
    P (leastTrue P) ∧ ∀ i, P i → leastTrue P ≤ i := by
  unfold leastTrue
  rw [dite_eq_left h]
  exact Classical.choose_spec (minimumExists P h)

namespace Play
variable (w : Play)

def boundO := limit w.a w.c
def clearFrom (s : Nat) := ∀ n, s ≤ n → n < w.boundO → ¬w.J n
noncomputable def cut := leastTrue w.clearFrom
def returnAt (d : Nat) := 0 < d ∧ echo w.O w.c w.cut d
noncomputable def cycle := leastTrue w.returnAt

def Positive := 2*w.a < w.c ∧ w.c < 3*w.a

theorem validCut (g : w.Positive) (s : Nat) :
    w.clearFrom s ↔ ∃ d, 0 < d ∧ Period w.O s d :=
  (finiteTest _ _ _ w.ha w.hb w.hc g.1 g.2 s).symm

theorem haveCut (g : w.Positive) :
    (∃ d, 0 < d ∧ Period w.O w.cut d) ∧
      ∀ s d, 0 < d → Period w.O s d → w.cut ≤ s := by
  have h := leastSpec w.clearFrom ⟨w.boundO,by intro n l u;omega⟩
  exact ⟨(w.validCut g _).mp h.1,
    fun s d hd hp => h.2 s ((w.validCut g _).mpr ⟨d,hd,hp⟩)⟩

theorem returnSpec (g : w.Positive) :
    0 < w.cycle ∧ w.cut+w.cycle ≤ w.boundO ∧ Period w.O w.cut w.cycle ∧
      ∀ s d, 0 < d → (Period w.O s d ↔ w.cycle ∣ d ∧ w.cut ≤ s) := by
  obtain ⟨⟨u,hu,pu⟩,minQ⟩ := w.haveCut g
  have lift (d : Nat) (hd : 0 < d) (h : Period w.O w.cut d) :
      w.returnAt d := ⟨hd,fun i hi _ => h i hi⟩
  have x := leastSpec w.returnAt ⟨u,lift u hu pu⟩
  have hp : 0 < w.cycle := x.1.1
  have p : Period w.O w.cut w.cycle := loss_extend w.ha w.hb w.hc x.1.2
  refine ⟨hp,?_,p,fun s d hd => ?_⟩
  · obtain ⟨n,d,e,f,v⟩ := finiteO _ _ _ w.ha w.hb w.hc g.1 g.2
    have a := minQ n d e v
    have b : w.cycle ≤ d := x.2 d (lift d e (p.earlier hp v))
    unfold boundO
    omega
  · constructor
    · intro y
      refine ⟨Nat.dvd_of_mod_eq_zero ?_,minQ s d hd y⟩
      by_cases z : 0 < d%w.cycle
      · have a : w.cycle ≤ d%w.cycle := x.2 _ (lift _ z (p.reduce hp y))
        exact False.elim (Nat.not_le_of_gt (Nat.mod_lt _ hp) a)
      omega
    · rintro ⟨⟨k,rfl⟩,le⟩
      rw [Nat.mul_comm]
      exact (p.mul k).later le

def width (p : Nat) := p / Nat.gcd w.a p

theorem widthReturn {p : Nat} (hp : 0 < p) :
    0 < w.width p ∧ p ∣ w.width p * w.a := by
  unfold width
  refine ⟨Nat.div_gcd_pos_of_pos_right _ hp,?_⟩
  have a := Nat.mul_div_cancel' (Nat.gcd_dvd_left w.a p)
  have b := Nat.div_mul_cancel (Nat.gcd_dvd_right w.a p)
  refine ⟨w.a/Nat.gcd w.a p,?_⟩
  conv => rhs; lhs; rw [← b]
  rw [Nat.mul_assoc,a]

end Play
end Wedge
