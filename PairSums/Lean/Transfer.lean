import Game

namespace Wedge.Param

variable (w : Param)

def readRow (R : Row) (i : Nat) := w.block R.A R.B R.C i
def fetch (D E : Row) (i d : Nat) :=
  if d ≤ i then w.readRow E (i-d) else w.readRow D (w.H+i-d)

private theorem nowA (D E : Row) (i d t : Nat)
    (hd : d ≤ i) (_ht : t < w.P)
    (he : i+t+1 = w.P+d) : w.fetch D E i d = E.A t := by
  have := w.size
  have := w.hy
  unfold fetch readRow block
  rw [ite_eq_left hd, ite_eq_left (by omega)]
  congr 1
  omega

private theorem nowB (D E : Row) (i d t : Nat)
    (hd : d ≤ i) (ht : t < w.P)
    (he : i+t+1 = 2*w.P+d) : w.fetch D E i d = E.B t := by
  have := w.size
  have := w.hy
  unfold fetch readRow block
  rw [ite_eq_left hd, ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

private theorem nowC (D E : Row) (i d t : Nat)
    (hd : d ≤ i) (ht : t < w.P+w.y-w.x)
    (he : i+t+1 = w.H+d) : w.fetch D E i d = E.C t := by
  have := w.size
  have := w.hy
  unfold fetch readRow block
  rw [ite_eq_left hd, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

private theorem prevA (D E : Row) (i d t : Nat)
    (hd : i < d) (ht : t < w.P)
    (he : w.H+i+t+1 = w.P+d) : w.fetch D E i d = D.A t := by
  have := w.size
  have := w.hy
  unfold fetch readRow block
  rw [ite_eq_right (by omega : ¬d ≤ i), ite_eq_left (by omega)]
  congr 1
  omega

private theorem prevB (D E : Row) (i d t : Nat)
    (hd : i < d) (ht : t < w.P)
    (he : w.H+i+t+1 = 2*w.P+d) : w.fetch D E i d = D.B t := by
  have := w.size
  have := w.hy
  unfold fetch readRow block
  rw [ite_eq_right (by omega : ¬d ≤ i), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

private theorem prevC (D E : Row) (i d t : Nat)
    (hd : i < d) (ht : t < w.P+w.y-w.x)
    (he : w.H+i+t+1 = w.H+d) : w.fetch D E i d = D.C t := by
  have := w.size
  have := w.hy
  unfold fetch readRow block
  rw [ite_eq_right (by omega : ¬d ≤ i), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

/- Put the row rules back in increasing heap order. -/
set_option maxHeartbeats 1200000 in
theorem local_mex (D E : Row) (h : w.valid D E) (i : Nat) (hi : i < w.H) :
    mex3 (w.readRow E i) (w.fetch D E i w.a) (w.fetch D E i w.b) (w.fetch D E i w.c) := by
  obtain ⟨⟨ha,hb,hc,hd⟩,⟨he,hf,hg⟩,⟨hh,hj,hl⟩⟩ := h
  have sz := w.size
  have hx := w.hx
  have hy := w.hy
  unfold a b c
  unfold readRow block
  by_cases H : i < w.P
  · let t := w.P-1-i
    have et : t+i+1 = w.P := by omega
    by_cases h₁ : t < w.x
    · have p := ha t h₁
      rw [ite_eq_left H,
          w.nowA D E i _ (t+w.P-w.x) (by omega) (by omega) (by omega),
          w.prevC D E i _ (t+w.P-w.x) (by omega) (by omega) (by omega),
          w.prevB D E i _ (t+w.x) (by omega) (by omega) (by omega)]
      exact p
    by_cases h₂ : t < w.y
    · have p := hb t (by omega) h₂
      rw [ite_eq_left H,
          w.prevC D E i _ (t-w.x) (by omega) (by omega) (by omega),
          w.prevC D E i _ (t+w.P-w.x) (by omega) (by omega) (by omega),
          w.prevB D E i _ (t+w.x) (by omega) (by omega) (by omega)]
      exact p
    by_cases h₃ : t < w.P-w.x
    · have p := hc t (by omega) h₃
      rw [ite_eq_left H,
          w.prevC D E i _ (t-w.x) (by omega) (by omega) (by omega),
          w.prevB D E i _ (t-w.y) (by omega) (by omega) (by omega),
          w.prevB D E i _ (t+w.x) (by omega) (by omega) (by omega)]
      exact p
    have p := hd t (by omega) (by omega)
    rw [ite_eq_left H,
        w.prevC D E i _ (t-w.x) (by omega) (by omega) (by omega),
        w.prevB D E i _ (t-w.y) (by omega) (by omega) (by omega),
        w.prevA D E i _ (t+w.x-w.P) (by omega) (by omega) (by omega)]
    exact p
  by_cases J : i < 2*w.P
  · let t := 2*w.P-1-i
    have et : t+i+1 = 2*w.P := by omega
    by_cases h₁ : t < w.x
    · have p := he t h₁
      rw [ite_eq_right H, ite_eq_left J,
          w.nowB D E i _ (t+w.P-w.x) (by omega) (by omega) (by omega),
          w.nowA D E i _ (t+w.P-w.x) (by omega) (by omega) (by omega),
          w.prevC D E i _ (t+w.y) (by omega) (by omega) (by omega)]
      exact p
    by_cases h₂ : t < w.P-w.x
    · have p := hf t (by omega) h₂
      rw [ite_eq_right H, ite_eq_left J,
          w.nowA D E i _ (t-w.x) (by omega) (by omega) (by omega),
          w.prevC D E i _ (t-w.x) (by omega) (by omega) (by omega),
          w.prevC D E i _ (t+w.y) (by omega) (by omega) (by omega)]
      exact p
    have p := hg t (by omega) (by omega)
    rw [ite_eq_right H, ite_eq_left J,
        w.nowA D E i _ (t-w.x) (by omega) (by omega) (by omega),
        w.prevC D E i _ (t-w.x) (by omega) (by omega) (by omega),
        w.prevB D E i _ (t+w.x-w.P) (by omega) (by omega) (by omega)]
    exact p
  let t := w.H-1-i
  have et : t+i+1 = w.H := by omega
  by_cases h₁ : t < w.y
  · have p := hh t h₁
    rw [ite_eq_right H, ite_eq_right J,
        w.nowC D E i _ (t+w.P-w.x) (by omega) (by omega) (by omega),
        w.nowB D E i _ (t+w.P-w.y) (by omega) (by omega) (by omega),
        w.nowA D E i _ (t+w.x) (by omega) (by omega) (by omega)]
    exact p
  by_cases h₂ : t < w.P-w.x
  · have p := hj t (by omega) h₂
    rw [ite_eq_right H, ite_eq_right J,
        w.nowB D E i _ (t-w.y) (by omega) (by omega) (by omega),
        w.nowA D E i _ (t-w.y) (by omega) (by omega) (by omega),
        w.nowA D E i _ (t+w.x) (by omega) (by omega) (by omega)]
    exact p
  have p := hl t (by omega) (by omega)
  rw [ite_eq_right H, ite_eq_right J,
      w.nowB D E i _ (t-w.y) (by omega) (by omega) (by omega),
      w.nowA D E i _ (t-w.y) (by omega) (by omega) (by omega),
      w.prevC D E i _ (t+w.x-w.P) (by omega) (by omega) (by omega)]
  exact p

#check nowA
#print axioms nowA
#check nowB
#print axioms nowB
#check nowC
#print axioms nowC
#check prevA
#print axioms prevA
#check prevB
#print axioms prevB
#check prevC
#print axioms prevC

end Wedge.Param
