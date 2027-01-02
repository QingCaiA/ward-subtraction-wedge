import Periods

namespace Wedge

def Exact (a b c p q Q : Nat) : Prop :=
  0 < p ∧ ∀ s d, 0 < d →
    (Period (loss a b c) s d ↔ p ∣ d ∧ q ≤ s) ∧
    (Period (nim a b c) s d ↔ p ∣ d ∧ Q ≤ s)

theorem Period.reduce {α : Sort _} {f : Nat → α} {q p s d : Nat}
    (per : Period f q p) (hp : 0 < p) (other : Period f s d) : Period f q (d%p) := by
  intro n hn
  have t := per.mul (d/p) (n+d%p) (by omega)
  rw [Nat.mul_comm (d/p),Nat.add_assoc,Nat.mod_add_div,per.earlier hp other n hn] at t
  exact t.symm

theorem threshold {α : Sort _} {f : Nat → α} {q p s d : Nat}
    (per : Period f q p) (min : ∀ j, Period f q j → p ∣ j)
    (last : 0 < q → f (q-1+p) ≠ f (q-1)) (hp : 0 < p) (hd : 0 < d) :
    Period f s d ↔ p ∣ d ∧ q ≤ s := by
  constructor
  · intro h
    have u := min d (per.earlier hp h)
    refine ⟨u,?_⟩
    by_cases b : q ≤ s
    · exact b
    have e := per.mul (d/p) (q-1+p) (by omega)
    rw [Nat.div_mul_cancel u,show q-1+p+d=q-1+d+p by omega,per _ (by omega),h _ (by omega)] at e
    exact False.elim (last (by omega) e.symm)
  · rintro ⟨⟨k,rfl⟩,b⟩
    rw [Nat.mul_comm]
    exact (per.mul k).later b

namespace Masks

def hit (a b c x : Nat) := (x <<< a) ||| (x <<< b) ||| (x <<< c)
def win (x i t : Nat) := (x >>> i) % (2^t)

def test (a b c N x y z : Nat) : Bool :=
  let u := hit a b c x
  let v := hit a b c y
  let w := hit a b c z
  let m := 2^N-1
  decide (x = (m ^^^ (u &&& m)) ∧
    y = (u &&& (m ^^^ (v &&& m)) &&& m) ∧
    z = (u &&& v &&& (m ^^^ (w &&& m)) &&& m))

theorem bitHit (a b c x n : Nat) :
    (hit a b c x).testBit n = true ↔
      (a ≤ n ∧ x.testBit (n-a)) ∨ (b ≤ n ∧ x.testBit (n-b)) ∨ (c ≤ n ∧ x.testBit (n-c)) := by
  simp [hit,or_assoc]

theorem masks (a b c N x y z : Nat) (h : test a b c N x y z = true)
    (n : Nat) (hn : n < N) :
    (x.testBit n = true ↔ (hit a b c x).testBit n ≠ true) ∧
    (y.testBit n = true ↔ (hit a b c x).testBit n = true ∧ (hit a b c y).testBit n ≠ true) ∧
    (z.testBit n = true ↔ (hit a b c x).testBit n = true ∧ (hit a b c y).testBit n = true ∧
      (hit a b c z).testBit n ≠ true) := by
  simp only [test,decide_eq_true_eq] at h
  obtain ⟨u,v,w⟩ := h
  have U := congrArg (fun s : Nat => s.testBit n) u
  have V := congrArg (fun s : Nat => s.testBit n) v
  have W := congrArg (fun s : Nat => s.testBit n) w
  simp [hn] at U V W
  grind only

theorem certified (a b c N x y z : Nat) (ha : 0 < a) (hb : a < b) (hc : b < c)
    (h : test a b c N x y z = true) (n : Nat) (hn : n < N) :
    (x.testBit n = true ↔ nim a b c n = 0) ∧
    (y.testBit n = true ↔ nim a b c n = 1) ∧
    (z.testBit n = true ↔ nim a b c n = 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have aux (t i : Nat) (e : ∀ j, j < n → (t.testBit j = true ↔ nim a b c j = i)) :
        (hit a b c t).testBit n = true ↔ reachable a b c n i := by
      rw [bitHit]
      constructor
      · rintro (⟨u,v⟩|⟨u,v⟩|⟨u,v⟩)
        · exact ⟨a,by simp,ha,u,(e _ (by omega)).mp v⟩
        · exact ⟨b,by simp,by omega,u,(e _ (by omega)).mp v⟩
        · exact ⟨c,by simp,by omega,u,(e _ (by omega)).mp v⟩
      · rintro ⟨d,hd,p,q,l⟩
        have r := (e _ (by omega)).mpr l
        rcases hd with rfl|rfl|rfl <;> grind only
    have H := masks _ _ _ _ _ _ _ h n hn
    unfold Ne at H
    rw [aux x 0 (fun j t => (ih j t (by omega)).1),aux y 1 (fun j t => (ih j t (by omega)).2.1),
      aux z 2 (fun j t => (ih j t (by omega)).2.2)] at H
    obtain ⟨b₀,b₁,b₂⟩ := normalSG a b c n
    have g (m : Nat) (e : m < nim a b c n) := b₂ m e
    have k₀ := g 0
    have k₁ := g 1
    have k₂ := g 2
    grind (splits := 30) -ring only

theorem read (x i t j : Nat) (h : j < t) :
    (win x i t).testBit j = x.testBit (i+j) := by simp [win,h]

theorem same {x i d t : Nat} (e : win x i t = win x (i+d) t)
    (n : Nat) (hi : i ≤ n) (hl : n < i+t) : x.testBit (n+d) = x.testBit n := by
  have z := congrArg (fun s : Nat => s.testBit (n-i)) e
  rw [read _ _ _ _ (by omega),read _ _ _ _ (by omega),show i+d+(n-i)=n+d by omega,
    Nat.add_sub_cancel' hi] at z
  exact z.symm

end Masks
end Wedge
