import Saturation
namespace Wedge.Ledger
variable {o : Nat → Prop} {a b c : Nat}

theorem firstLoss (h : MoveLaw o a b c) (u : 2*a < b) (v : b < c)
    (l : 2*(c-b)<a) (x : 2*(b-2*a)<c-b) (n : Nat) (hi : n < b+c) :
    o n ↔ n<a ∨ (2*a ≤ n ∧ n<b) ∨ (a+c ≤ n ∧ n<2*a+b) ∨ (2*b ≤ n ∧ n<2*a+c) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [← Classical.not_not (a:=o n),h]
    by_cases g : n=0
    · subst n;omega
    rw [ih (n-a) (by omega) (by omega),ih (n-b) (by omega) (by omega),ih (n-c) (by omega) (by omega)]
    grind -ring only

theorem integrate {f g : Nat → Nat} {k : Nat}
    (eq : ∀ i, i < k → f i=g i) : total f 0 k = total g 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [add,add,ih (fun i l => eq i (by omega)),eq _ (by omega)]

noncomputable def spanBit (l u i : Nat) := bit (l ≤ i ∧ i < u)

theorem spanSum (l u k : Nat) : total (spanBit l u) 0 k = min k u-l := by
  induction k with
  | zero => simp [total];rfl
  | succ k ih =>
    rw [add,ih]
    unfold spanBit bit
    split <;> omega

set_option maxHeartbeats 3000000 in
theorem initial (h : MoveLaw o a b c) (u : 2*a < b) (v : b < c)
    (l : 2*(c-b)<a) (x : 2*(b-2*a)<c-b) :
    I o (a+b) c 0 = (a:Int)+(b-2*a:Nat)-(c-b:Nat) ∧ I o (a+c) b 0 = a ∧
    I o (b+c) a 0 = (a:Int)+2*(b-2*a:Nat) := by
  have z := firstLoss h u v l x
  have count (k : Nat) (lo : a+b ≤ k) (hi : k ≤ b+c) :
      total (F o) 0 k=a+(b-2*a)+(min k (2*a+b)-(a+c))+(min k (2*a+c)-2*b) := by
    rw [integrate (g:=fun i => spanBit 0 a i+spanBit (2*a) b i+
      spanBit (a+c) (2*a+b) i+spanBit (2*b) (2*a+c) i)]
    · rw [countSum,countSum,countSum,spanSum,spanSum,spanSum,spanSum];omega
    intro i p
    unfold F spanBit
    rw [z i (by omega)]
    unfold bit
    grind -ring only
  have A : total (cross o (a+b) c) 0 c=c-b := by
    rw [integrate (g:=spanBit 0 (c-b))]
    · rw [spanSum];omega
    intro i p
    unfold cross spanBit
    rw [z i (by omega),z _ (by omega)]
    apply congrArg bit;apply propext;grind -ring only
  have H : total (cross o (a+c) b) 0 b=b-2*a := by
    rw [integrate (g:=spanBit (a+b-c) (a+b-c+(b-2*a)))]
    · rw [spanSum];omega
    intro i p
    unfold cross spanBit
    rw [z i (by omega),z _ (by omega)]
    apply congrArg bit;apply propext;grind -ring only
  have B : total (cross o (b+c) a) 0 a=a-2*(b-2*a) := by
    rw [integrate (g:=fun i => spanBit 0 (3*a-c) i + spanBit (a+b-c) (3*a-b) i)]
    · rw [countSum,spanSum,spanSum];omega
    intro i p
    unfold cross spanBit
    rw [z i (by omega),z _ (by omega)]
    unfold bit
    grind -ring only
  unfold I
  rw [count _ (by omega) (by omega),count _ (by omega) (by omega),count _ (by omega) (by omega),A,H,B]
  omega

end Wedge.Ledger
