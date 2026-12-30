import HalfTable

namespace Wedge.Half
open Road Single Lift Stretch
variable {a b c p q Q m d S j : Nat}

def supply (a b c : Nat) :=
  let W := c-b
  let x := b-2*a
  let r := (b-a)%W
  W-r+min (r-x) (2*(r-2*x))

theorem joint (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p (a+c)) (eq : a+c=m*p) (ne : p≠a+c) :
    2*(m*scale a b c)≤supply a b c := by
  let w := encode a b c h
  have z : w.a=a ∧ w.b=b ∧ w.c=c := recovered _ _ _ h
  have x : w.x=b-2*a := rfl
  have r : w.r=(b-a)%(c-b) := rfl
  have W : w.W=c-b := by rw [← z.2.2,← z.2.1,w.geometry.2.2.2.2.2.1]
  have k : p ∣ a+c ∧ ¬p ∣ a+b ∧ ¬p ∣ b+c := by
    obtain ⟨_,_,_,_,_,_⟩ := Ledger.setup h e
    have y := h.1
    have y := h.2.1
    rcases v with ⟨g,_⟩|⟨_,t⟩|⟨g,_⟩ <;> first | exact t | omega
  have s : SoloCase w.play p q w.a w.c w.b m := by
    rw [z.1,z.2.1,z.2.2]
    exact asCase h e (.inr (.inl ⟨rfl,rfl,rfl⟩)) k.1 k.2.1 (by rw [Nat.add_comm];exact k.2.2) eq
  have t := w.bothBound s (Q:=Q) (by rwa [z.1,z.2.1,z.2.2]) (by rwa [z.1,z.2.2])
  unfold Param.pool Param.unitG at t
  rw [W,x,r,z.1,z.2.1,z.2.2] at t
  exact t

def allowance (a b c S : Nat) :=
  if S=a+c then supply a b c else 2*narrowRoom a b c

theorem budget (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p S) (eq : S=m*p) (ne : p≠S) :
    2*(m*scale a b c)≤allowance a b c S := by
  unfold allowance
  split
  next x => rw [x] at v eq ne; exact joint h e v eq ne
  next x =>
    have u : S=a+b ∨ S=b+c := by unfold Once at v;omega
    exact Nat.mul_le_mul_left _ ((branchBounds h e v eq).2.1 u)

def Candidate (a b c S d j : Nat) :=
  Passes a b c d S j ∧ 2*(j*scale a b c)≤allowance a b c S ∧ ¬Inside a b c

theorem obstruction (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p S) (eq : S=m*p) (part : j ∣ m) (atom : PrimeIndex j) :
    Candidate a b c S (S/j) j := by
  have := e.1
  have hp := atom.1
  have pos : 0<m := by
    by_cases y : m=0
    · rw [y,Nat.zero_mul] at eq
      have := h.1;have := h.2.1;unfold Once at v;omega
    omega
  have le := Nat.le_of_dvd pos part
  have ne : p≠S := by have := Nat.mul_lt_mul_of_pos_right (by omega : 1<m) e.1;rw [Nat.one_mul] at this;omega
  obtain ⟨l,y⟩ := part
  have lp : 0<l := by
    by_cases k : l=0
    · rw [k,Nat.mul_zero] at y;omega
    omega
  refine ⟨?_,Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)) (budget h e v eq ne),
    fun t => ne ((inputFormula h t e).2 S v)⟩
  have g : S/j=l*p := by rw [eq,y,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
  rw [g]
  exact primeObstruction h e v eq y atom lp

def Resolved (a b c S : Nat) := ∀ j, ¬Candidate a b c S (S/j) j

theorem single (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p S) (z : Resolved a b c S) : p=S := by
  obtain ⟨k,l⟩ := v.div
  rw [Nat.mul_comm] at l
  by_cases x : 1<k
  · obtain ⟨j,t,s⟩ := primePart x
    exact False.elim (z _ (obstruction h e v l s t))
  have g : 0<k := by
    by_cases y : k=0
    · rw [y,Nat.zero_mul] at l
      have := h.1;have := h.2.1;unfold Once at v;omega
    omega
  rw [show k=1 by omega,Nat.one_mul] at l
  exact l.symm

theorem noEven (h : region a b c) (e : Exact a b c p q Q)
    (v : Once a b c p S) (z : ¬Candidate a b c S (S/2) 2) :
    ¬2 ∣ S/p ∧ (∀ d, S=2*d → ∀ t,
      ¬Period (loss a b c) t d ∧ ¬Period (nim a b c) t d) := by
  have eq := (Nat.div_mul_cancel v.div).symm
  have odd : ¬2 ∣ S/p := by
    intro f
    apply z
    apply obstruction h e v eq f
    exact ⟨by decide,fun i g s => by have := Nat.le_of_dvd (by decide : 0<2) s;omega⟩
  refine ⟨odd,?_⟩
  intro d x t
  have pos : 0<d := by have := h.1;have := h.2.1;unfold Once at v;omega
  have n : ¬p ∣ d := by
    rintro ⟨k,rfl⟩
    apply odd
    rw [x,Nat.mul_comm p,← Nat.mul_assoc,Nat.mul_div_cancel _ e.1]
    exact Nat.dvd_mul_right _ _
  exact ⟨fun a => n (((e.2 _ _ pos).1).mp a).1,fun a => n (((e.2 _ _ pos).2).mp a).1⟩

def Full (a b c : Nat) :=
  Inside a b c ∨
  (supply a b c<4*scale a b c ∧ narrowRoom a b c<2*scale a b c) ∨
  (Resolved a b c (a+b) ∧ Resolved a b c (a+c) ∧ Resolved a b c (b+c))

theorem formula (h : region a b c) (e : Exact a b c p q Q) (v : Full a b c) :
    p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q := by
  suffices p=hitGcd a b c p from ⟨this,by rwa [← this]⟩
  by_cases u : Multiple a b c p
  · exact multipleGcd h e u
  obtain ⟨t,a1⟩ := onceOf h e u
  have k : Resolved a b c t := by
    rcases v with w|⟨w,d⟩|⟨w,y,b1⟩
    · exact fun _ x => x.2.2 w
    · intro j x
      have le : 2*scale a b c≤j*scale a b c := Nat.mul_le_mul_right _ x.1.1.1
      have g := x.2.1
      unfold allowance at g
      split at g <;> omega
    rcases a1 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have y := single h e a1 k
  exact (named h e (by unfold Once at a1;omega)).2.2.2.1

theorem ordinary (a b c : Nat) (h : region a b c) :
    ∃ p q Q, Exact a b c p q Q ∧
      (∀ S, Once a b c p S →
        (p≠S → 2*((S/p)*scale a b c)≤allowance a b c S) ∧
        (Resolved a b c S → p=S) ∧
        (¬Candidate a b c S (S/2) 2 → ¬2 ∣ S/p ∧
          (∀ d, S=2*d → ∀ t, ¬Period (loss a b c) t d ∧ ¬Period (nim a b c) t d))) ∧
      (Full a b c → p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) := by
  have e := (finiteClassification a b c h).1
  exact ⟨_,_,_,e,fun _ v => ⟨budget h e v (Nat.div_mul_cancel v.div).symm,single h e v,noEven h e v⟩,
    formula h e⟩

end Wedge.Half

