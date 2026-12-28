import Quotas
namespace Wedge.Necklace
open Ledger

def Triple (f : Nat → Prop) (i : Nat) := f i ∧ ¬f (i+2)
def Gaps (f : Nat → Prop) :=
  ∀ i, ¬(f i ∧ f (i+1)) ∧ (f i ∨ f (i+1) ∨ f (i+2))

def First (f : Nat → Prop) (i k : Nat) :=
  0 < k ∧ Triple f (i+k) ∧ ∀ d, 0 < d → d < k → ¬Triple f (i+d)

def ReturnAt (f : Nat → Prop) (j i : Nat) :=
  Triple f i ∧ ∃ k, First f i k ∧ total (F f) i k=j

noncomputable def freq (f : Nat → Prop) (N j : Nat) :=
  total (F (ReturnAt f j)) 0 N

def Primitive (f : Nat → Prop) (N : Nat) :=
  ∀ d, 0 < d → (∀ j, d ∣ freq f N j) → d=1

theorem step {f : Nat → Prop} (g : Gaps f) {i : Nat} (z : f i) :
    ¬f (i+1) ∧ (f (i+2) ∨ (Triple f i ∧ f (i+3))) := by
  have a := g i
  have b := g (i+1)
  unfold Triple
  grind only

theorem identity {f : Nat → Prop} (g : Gaps f) {N : Nat} (p : Period f 0 N) :
    N = 2*Z f N 0 + Z (Triple f) N 0 := by
  have r (i : Nat) (_l : 0 ≤ i) :
      F f (i+1) + F f (i+2) + F (Triple f) i = 1 := by
    have := g i
    have := g (i+1)
    unfold F Triple bit
    grind -ring only
  have a (t : Nat) : total (fun i => F f (i+t)) 0 N=Z f N 0 := by
    have d (k : Nat) : total (fun i => F f (i+t)) 0 k = total (F f) (0+t) k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [add,add,ih,show 0+k+t=0+t+k by omega]
    have per : Period (F f) 0 N := fun i l => congrArg bit (p i l)
    exact (d N).trans (rotate per t)
  have e := constSum (k:=N) r
  rw [countSum,countSum,a,a,Nat.mul_one] at e
  unfold Z at *;omega

theorem next {f : Nat → Prop} {N : Nat} (p : Period f 0 N) (hp : 0 < N)
    {i : Nat} (x : Triple f i) : ∃ k, k ≤ N ∧ First f i k := by
  have seek (n : Nat) (l : 0<n) (h : Triple f (i+n)) : ∃ k, k ≤ n ∧ First f i k := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∃ d, 0 < d ∧ d < n ∧ Triple f (i+d)
      · obtain ⟨d,a,b,c⟩ := e
        obtain ⟨k,s,t⟩ := ih d b a c
        exact ⟨k,by omega,t⟩
      exact ⟨n,Nat.le_refl _,l,h,fun d a b g => e ⟨d,a,b,g⟩⟩
  apply seek N hp
  unfold Triple
  rw [p _ (by omega),show i+N+2=i+2+N by omega,p _ (by omega)]
  exact x

theorem returnPeriod {f : Nat → Prop} {P : Nat} (p : Period f 0 P) (j : Nat) :
    Period (F (ReturnAt f j)) 0 P := by
  have a (i : Nat) : Triple f (i+P)=Triple f i := by
    unfold Triple
    rw [p _ (by omega),show i+P+2=i+2+P by omega,p _ (by omega)]
  have b (i k : Nat) : First f (i+P) k=First f i k := by
    unfold First
    have t (d : Nat) : Triple f (i+P+d)=Triple f (i+d) := by rw [show i+P+d=i+d+P by omega,a]
    simp only [t]
  have per : Period (F f) 0 P := fun i l => congrArg bit (p i l)
  intro i l
  apply congrArg bit
  unfold ReturnAt
  simp only [a,b,total_eq _ i P _ (per.later l)]

theorem joinTotal (f : Nat → Nat) (k j : Nat) :
    total f 0 (k+j)=total f 0 k+total f k j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,add,add f k,ih,Nat.zero_add];omega

theorem copies {f : Nat → Nat} {P : Nat} (p : Period f 0 P) (k : Nat) :
    total f 0 (k*P) = k*total f 0 P := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.zero_mul];rfl
  | succ k ih =>
    have e := total_eq _ _ _ P (p.mul k)
    rw [Nat.zero_add] at e
    rw [Nat.succ_mul,Nat.succ_mul,joinTotal,ih,e]

theorem repeats {f : Nat → Prop} {P : Nat} (p : Period f 0 P) (k j : Nat) :
    freq f (k*P) j = k*freq f P j := copies (returnPeriod p j) k

end Wedge.Necklace
