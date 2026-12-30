import OrbitLoss
namespace Wedge.Residue
open Ledger Single
set_option maxHeartbeats 1200000
variable {o : Nat → Prop} {p q u v w d k r n b j t S : Nat} {g : Nat → Nat}

open Circuit
variable {a b₀ c Q : Nat}

theorem bounds (h : region a b₀ c) (ex : Exact a b₀ c p q Q)
    (ord : Ordered a b₀ c u v w) (hit : p ∣ u+v) :
    w<u+v ∧ Nat.gcd p w≤a := by
  obtain ⟨_,_,ha,hb,hc,z⟩ := Ledger.setup h ex
  have x := h.1
  have y := h.2.2.1
  have t : Nat.gcd p w ∣ u+v := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hit
  have d := Nat.gcd_dvd_right p w
  rcases ord with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have := Nat.le_of_dvd (by omega : 0<u+v-w) (Nat.dvd_sub t d)
    omega
  · have := Nat.le_of_dvd (by omega : 0<2*w-(u+v)) (Nat.dvd_sub (Nat.dvd_mul_left_of_dvd d 2) t)
    omega
  exact ⟨by omega,Nat.le_of_dvd ha d⟩

theorem filled (h : region a b₀ c) (ex : Exact a b₀ c p q Q)
    (ord : Ordered a b₀ c u v w) (hit : p ∣ u+v) :
    ∀ n, q≤n → occupied (loss a b₀ c) w n := by
  obtain ⟨s,t,ha,hb,hc,_⟩ := Ledger.setup h ex
  obtain ⟨x,y⟩ := bounds h ex ord hit
  have z : Triangle (loss a b₀ c) q u v w := by
    rcases ord with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact t
    · exact t.rot.rot.swap
    exact t.rot
  apply allOrbits s z x hit
  intro i e
  exact Classical.byContradiction (fun r => by have := (t.law i).mp r;omega)

theorem order (h : region a b₀ c) (ex : Exact a b₀ c p q Q)
    (ord : Ordered a b₀ c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) : ¬p ∣ 2*w ∧ ¬p ∣ 3*w := by
  have g := getOnly h ex (by unfold Ordered at ord;unfold Stretch.Arrangement;omega :
    Stretch.Arrangement a b₀ c u v w) hit x y
  have k := g.pw
  constructor
  · obtain ⟨i,_,l,r,n⟩ := someGap g (filled h ex ord hit) 0
    intro e
    exact n (by rwa [(g.stage.2 _ _ (by omega : 0<2*w)).mpr ⟨e,Nat.le_refl _⟩ _ l])
  obtain ⟨i,_,l,r,n⟩ := someDouble g 0
  intro e
  apply g.tri.law.rot.rot.push _ n
  rw [show i+2*w+w=i+3*w by omega,(g.stage.2 _ _ (by omega : 0<3*w)).mpr ⟨e,Nat.le_refl _⟩ _ l]
  exact r

theorem higher (h : region a b₀ c) (ex : Exact a b₀ c p q Q)
    (ord : Ordered a b₀ c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) :
    ∀ d, 0<d → p ∣ d → ∀ j, 0<j → d ∣ j*w → 4≤j := by
  intro d _ z j l e
  obtain ⟨a1,a2⟩ := order h ex ord hit x y
  have g := Nat.dvd_trans z e
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ 4≤j by omega) with rfl|rfl|rfl|v1
  · rw [Nat.one_mul] at g
    exact False.elim (a1 (Nat.dvd_mul_left_of_dvd g 2))
  · exact False.elim (a1 g)
  · exact False.elim (a2 g)
  exact v1

theorem noShift (h : region a b₀ c) (ex : Exact a b₀ c p q Q)
    (ord : Ordered a b₀ c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) (dp : 0<d) (bad : d ∣ 2*w ∨ d ∣ 3*w) :
    ∀ n, ¬Period (loss a b₀ c) n d ∧ ¬Period (nim a b₀ c) n d := by
  obtain ⟨a1,a2⟩ := order h ex ord hit x y
  have no : ¬p ∣ d := fun z => bad.elim (fun g => a1 (Nat.dvd_trans z g))
    (fun g => a2 (Nat.dvd_trans z g))
  exact fun i => ⟨fun g => no (((ex.2 _ _ dp).1.mp g).1),fun g => no (((ex.2 _ _ dp).2.mp g).1)⟩

end Wedge.Residue

