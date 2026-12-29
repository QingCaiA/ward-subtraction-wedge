import Columns

namespace Wedge

theorem Period.euclid {α : Sort _} {o : Nat → α} {q u v : Nat}
    (a : Period o q u) (b : Period o q v) : Period o q (Nat.gcd u v) := by
  induction u using Nat.strongRecOn generalizing v with
  | ind u ih =>
    by_cases l : u=0
    · simpa [l] using b
    have pos : 0 < u := by omega
    rw [Nat.gcd_rec]
    exact ih _ (Nat.mod_lt _ pos) (a.reduce pos b) a

theorem Period.minus {α : Sort _} {o : Nat → α} {q u v : Nat}
    (a : Period o q (u+v)) (b : Period o q v) : Period o q u := by
  intro n l
  rw [← b (n+u) (by omega),Nat.add_assoc,a n l]

theorem Period.stepClosed {o : Nat → Prop} {q p d : Nat} (p0 : 0 < p)
    (per : Period o q p) (h : ∀ n, q ≤ n → o n → o (n+d)) : Period o q d := by
  have rep (k n : Nat) (l : q ≤ n) (a : o n) : o (n+k*d) := by
    induction k with
    | zero => simpa using a
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc];exact h _ (by omega) ih
  intro n l
  apply propext
  refine ⟨fun a => ?_,h n l⟩
  have b := rep (p-1) (n+d) (by omega) a
  rw [show n+d+(p-1)*d=n+d*p by
    rw [Nat.mul_comm d p,show p*d=(p-1+1)*d from congrArg (· * d) (by omega),Nat.succ_mul];omega,
    per.mul d _ l] at b
  exact b

theorem blockLaw {o : Nat → Prop} {d e f g : Nat} (h : MoveLaw o d e f)
    (pd : 0 < d) (pe : 0 < e) (pf : 0 < f) (hd : g ∣ d) (he : g ∣ e) (hf : g ∣ f)
    (n : Nat) (ng : g ∣ n) (r : Nat) (rl : r < g) : o (n+r) = o n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have step (s : Nat) (ps : 0 < s) (gs : g ∣ s) :
        (s ≤ n+r ∧ o (n+r-s)) = (s ≤ n ∧ o (n-s)) := by
      by_cases l : s ≤ n
      · rw [show n+r-s=n-s+r by omega,ih (n-s) (by omega) (Nat.dvd_sub ng gs),
          and_iff_right l,and_iff_right (by omega : s ≤ n+r)]
      have u := Nat.le_of_dvd (by omega : 0 < s-n) (Nat.dvd_sub gs ng)
      simp [l,show ¬s ≤ n+r by omega]
    apply propext
    rw [← Classical.not_not (a:=o (n+r)),← Classical.not_not (a:=o n)]
    apply not_congr
    rw [h,h,step d pd hd,step e pe he,step f pf hf]

def Quiet (o : Nat → Prop) (d e f t : Nat) : Prop :=
  ∀ i, ¬Link o d e f (t+i*(e+f))
def ReachQuiet (o : Nat → Prop) (d e f L t : Nat) : Prop :=
  ∃ i, Quiet o d e f (t+i*L)

namespace Triangle
variable {o : Nat → Prop} {q d e f p : Nat} (h : Triangle o q d e f)

theorem quietPeriod (per : Period o q p) : Period (Quiet o d e f) q p := by
  intro t l
  unfold Quiet Link
  apply propext
  apply forall_congr'
  intro i
  rw [show t+p+i*(e+f)=t+i*(e+f)+p by omega,per _ (by omega),
      show t+i*(e+f)+p+(e+f-d)=t+i*(e+f)+(e+f-d)+p by omega,per _ (by omega)]

include h

theorem quietStep (p0 : 0 < p) (per : Period o q p) : Period (Quiet o d e f) q d := by
  apply Period.stepClosed p0 (quietPeriod per)
  intro t l v i
  have eq : Period (fun j => o (t+j*(e+f))) 0 1 := by
    apply Period.stepClosed p0
    · intro j _
      dsimp
      rw [Nat.add_mul,← Nat.add_assoc,Nat.mul_comm p,per.mul _ _ (by omega)]
    · intro j _ a
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (h.along a).mpr (fun u => v j ⟨a,u⟩)
  have k := eq i (Nat.zero_le _)
  dsimp at k
  rw [Nat.succ_mul,← Nat.add_assoc] at k
  have := h.td
  rintro ⟨x,y⟩
  rw [show t+d+i*(e+f)+(e+f-d)=t+i*(e+f)+(e+f) by omega,k] at y
  exact h.law.push _ y (by rwa [show t+i*(e+f)+d=t+d+i*(e+f) by omega])

theorem quietGcd (p0 : 0 < p) (per : Period o q p) {L : Nat}
    (eq : L=d+e ∨ L=d+f) : Period (ReachQuiet o d e f L) q (Nat.gcd d (Nat.gcd e f)) := by
  have inherit (s : Nat) (hp : Period (Quiet o d e f) q s) :
      Period (ReachQuiet o d e f L) q s := by
    intro t l
    apply propext
    unfold ReachQuiet
    apply exists_congr
    intro i
    rw [show t+s+i*L=t+i*L+s by omega,hp _ (by omega)]
  have unit := inherit d (h.quietStep p0 per)
  have full := inherit p (quietPeriod per)
  have base : Period (ReachQuiet o d e f L) q (e+f) := by
    apply inherit
    apply Period.stepClosed p0 (quietPeriod per)
    intro t _ a i
    have b := a (i+1)
    rwa [Nat.succ_mul,show t+(i*(e+f)+(e+f))=t+(e+f)+i*(e+f) by omega] at b
  have side : Period (ReachQuiet o d e f L) q L := by
    apply Period.stepClosed p0 full
    intro t l a
    obtain ⟨i,v⟩ := a
    refine ⟨i+(p-1),?_⟩
    rw [Nat.add_mul,show t+L+(i*L+(p-1)*L)=t+i*L+L*p by
      rw [Nat.mul_comm L p,show p*L=(p-1+1)*L from congrArg (· * L) (by omega),Nat.succ_mul];omega,
      (quietPeriod per).mul L _ (by omega)]
    exact v
  apply unit.euclid
  rcases eq with eq|eq
  · have S : Period (ReachQuiet o d e f L) q (e+d) := by rwa [show e+d=L by omega]
    have E := S.minus unit
    have R : Period (ReachQuiet o d e f L) q (f+e) := by rwa [Nat.add_comm f e]
    exact E.euclid (R.minus E)
  · have S : Period (ReachQuiet o d e f L) q (f+d) := by rwa [show f+d=L by omega]
    have F := S.minus unit
    exact (base.minus F).euclid F

end Triangle
end Wedge

