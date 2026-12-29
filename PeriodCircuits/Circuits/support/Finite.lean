import States

namespace Wedge

theorem loss_extend {a b c s d : Nat} (ha : 0 < a) (hb : a < b) (hc : b < c)
    (H : echo (loss a b c) c s d) : Period (loss a b c) s d := by
  refine (propagate _ c s d ?_).mp H
  intro n hn h
  have next' (i : Nat) (hi : i = a ∨ i = b ∨ i = c) :
      loss a b c (n+d-i) = loss a b c (n-i) := by
    rw [show n+d-i=n-i+d by omega]
    exact h _ (by omega) (by omega)
  have l := law ha hb hc
  have x := l n
  have y := l (n+d)
  rw [next' a (by simp),next' b (by simp),next' c (by simp)] at y
  grind only

def limit (a c : Nat) := 5^(c-2*a)*3^(3*a-c)

theorem finiteO (a b c : Nat) (ha : 0 < a) (hb : a < b) (hc : b < c)
    (lo : 2*a < c) (hi : c < 3*a) :
    ∃ s d, 0 < d ∧ s+d ≤ limit a c ∧ Period (loss a b c) s d := by
  have L := law ha hb hc
  obtain ⟨i,j,ij,bound,e⟩ := repeatIndex (limit a c) (MoveLaw.state (loss a b c) a c)
    (fun _ => MoveLaw.stateBound _)
  refine ⟨i,j-i,by omega,by omega,loss_extend ha hb hc ?_⟩
  intro n hn bn
  have h := L.stateRead lo hi i j e (n-i) (by omega)
  rw [Nat.add_sub_cancel' hn,show j+(n-i)=n+(j-i) by omega] at h
  exact h.symm

theorem finiteTest (a b c : Nat) (ha : 0 < a) (hb : a < b) (hc : b < c)
    (lo : 2*a < c) (hi : c < 3*a) (s : Nat) :
    (∃ d, 0 < d ∧ Period (loss a b c) s d) ↔
    (∀ n, s ≤ n → n < limit a c → ¬Hole (loss a b c) n a b c) := by
  have L := law ha hb hc
  obtain ⟨q,d,hd,he,hp⟩ := finiteO a b c ha hb hc lo hi
  constructor
  · rintro ⟨p,g,b⟩ n hn _
    exact L.exclude hb hc g (b.later hn)
  intro H
  refine ⟨d,hd,(L.reverse ha hb hc hd hp).mpr ?_⟩
  intro n hn
  by_cases t : n < limit a c
  · exact H n hn t
  exact L.exclude hb hc hd (hp.later (by omega))

end Wedge
