import Flux

namespace Wedge

theorem Period.later {α : Sort _} {f : Nat → α} {s d t : Nat} (p : Period f s d)
    (h : s ≤ t) : Period f t d :=
  fun i hi => p i (Nat.le_trans h hi)

namespace MoveLaw

variable {f : Nat → Prop} {a b c : Nat} (h : MoveLaw f a b c)
include h

theorem exclude (ha : a < b) (hb : b < c) {s d : Nat} (hd : 0 < d) (hp : Period f s d) :
    ¬Hole f s a b c := by
  rintro ⟨z,x,y,w⟩
  have p := h.rot.noDefect (by omega) hd hp
  have q := h.rot.rot.noDefect (by omega) hd hp
  rcases (h s).mp z with e|e|e
  · have t := (h.two s z x y w e).2
    rw [Nat.add_comm a c] at t
    exact q ⟨t,z,y⟩
  · exact p ⟨(h.rot.two s z y w x e).1,z,x⟩
  · exact q ⟨(h.rot.rot.two s z w x y e).1,z,y⟩

theorem right (s : Nat) (hn : ¬Hole f s a b c) :
    f s ↔ ¬ f (s+a) ∧ ¬ f (s+b) ∧ ¬ f (s+c) := by
  refine ⟨fun t => ⟨h.push _ t,h.rot.push _ t,h.rot.rot.push _ t⟩, ?_⟩
  intro t
  exact Classical.byContradiction fun z => hn ⟨z,t⟩

theorem reverse (ha : 0 < a) (hb : a < b) (hc : b < c)
    {s d t : Nat} (hd : 0 < d) (hp : Period f t d) :
    Period f s d ↔ ∀ n, s ≤ n → ¬Hole f n a b c := by
  refine ⟨fun p n hn => h.exclude hb hc hd (p.later hn), ?_⟩
  intro clear
  suffices ∀ k i, s ≤ i → t ≤ i+k → f (i+d) = f i from
    fun i hi => this t i hi (by omega)
  intro k
  induction k with
  | zero => exact fun i _ h₀ => hp i (by omega)
  | succ k ih =>
    intro i hi ht
    rw [propext (h.right _ (clear (i+d) (by omega))), propext (h.right _ (clear i hi)),
      show i+d+a=i+a+d by omega, show i+d+b=i+b+d by omega, show i+d+c=i+c+d by omega,
      ih (i+a) (by omega) (by omega),ih (i+b) (by omega) (by omega),
      ih (i+c) (by omega) (by omega)]

end MoveLaw

theorem pairing {a b c : Nat} (ha : 0 < a) (hb : a < b) (hc : b < c) (n : Nat) :
    nim a b c (n+a) = 1 ↔ nim a b c n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn := normalSG a b c (n+a)
    constructor
    · intro one
      rw [losing]
      rintro ⟨d,hd,hp,hl,he⟩
      have hz : nim a b c (n+a-d) = 1 := by
        rw [show n+a-d=n-d+a by omega]
        exact (ih (n-d) (by omega)).mpr he
      exact hn.2.1 ⟨d,hd,hp,by omega,by omega⟩
    · intro z
      have h₀ : nim a b c (n+a) ≠ 0 := by
        intro e
        exact hn.2.1 ⟨a,by simp,ha,by omega,by rwa [Nat.add_sub_cancel,e]⟩
      by_cases e : 1 < nim a b c (n+a)
      · obtain ⟨t,ht,hpos,hle,hone⟩ := hn.2.2 1 e
        have ht' : t ≤ n := by
          obtain ⟨d,hd,_,hl,_⟩ := (normalSG a b c (n+a-t)).2.2 0 (by omega)
          omega
        rw [show n+a-t=n-t+a by omega] at hone
        exact False.elim ((losing a b c n).mp z ⟨t,ht,hpos,ht',(ih _ (by omega)).mp hone⟩)
      · omega

theorem pullback {a b c s d : Nat} (ha : 0 < a) (hb : a < b) (hc : b < c)
    (hp : Period (nim a b c) s d) : Period (loss a b c) (s-a) d := by
  intro n hn
  unfold loss
  rw [← propext (pairing ha hb hc (n+d)),← propext (pairing ha hb hc n),
    show n+d+a=n+a+d by omega,hp _ (by omega)]

end Wedge
