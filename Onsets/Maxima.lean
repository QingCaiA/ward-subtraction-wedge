import Classification
namespace Wedge.Onsets
open Wedge
set_option maxHeartbeats 800000

/-- Explicit finite indices, directly on the normal-play word. -/
def FirstLoss (a b c i t : Nat) :=
  0 < t ∧ loss a b c (i+t*a) ∧ ∀ j, 0 < j → loss a b c (i+j*a) → t≤j

def Mismatch (a b c p i : Nat) := nim a b c (i+p) ≠ nim a b c i

def Candidate (a b c p q n : Nat) :=
  n=q+a ∨
  (∃ i, q+a≤i ∧ i<q+b ∧ Mismatch a b c p i ∧ n=i+1) ∨
  (∃ i t, q+b≤i ∧ i<q+b+a ∧ Mismatch a b c p i ∧
    FirstLoss a b c i t ∧ n=i+(t-1)*a+1)

def Maximum (P : Nat → Prop) (x : Nat) := P x ∧ ∀ i, P i → i≤x

variable (w : Play)

theorem lastHole (h : w.Positive) (pos : 0<w.cut) :
    Maximum (fun j => Hole w.O j w.a w.b w.c) (w.cut-1) := by
  obtain ⟨p,_,per,hits⟩ := w.returnSpec h
  have after (s : Nat) := (w.lawO.reverse w.ha w.hb w.hc (s:=s) p per)
  have clean := (after w.cut).mp per
  constructor
  · apply Classical.byContradiction
    intro no
    have early : Period w.O (w.cut-1) w.cycle := by
      apply (after _).mpr
      intro i hi
      by_cases ge : w.cut ≤ i
      · exact clean i ge
      rwa [show i=w.cut-1 by omega]
    have := ((hits _ _ p).mp early).2
    omega
  intro i hi
  exact Nat.le_sub_one_of_lt (Nat.lt_of_not_ge fun ge => clean i ge hi)

theorem firstExists (h : w.Positive) (i : Nat) (hi : w.cut+w.b≤i)
    (bad : w.Bad w.cycle i) :
    ∃ t, FirstLoss w.a w.b w.c i t ∧ t+2≤w.width w.cycle := by
  obtain ⟨p,_,per,_⟩ := w.returnSpec h
  have := w.hb
  obtain ⟨m,d⟩ := w.widthReturn p
  have high := w.mismatchHigh per (n:=i) (by omega) bad
  obtain ⟨k,pos,le,good⟩ := w.firstHit per _ m d i (by omega) high
  obtain ⟨t,⟨a,b⟩,low⟩ := minimumExists (fun t => 0<t ∧ w.O (i+t*w.a)) ⟨k,pos,good⟩
  have := low k ⟨pos,good⟩
  exact ⟨t,⟨a,b,fun j hj gj => low _ ⟨hj,gj⟩⟩,by omega⟩

theorem gateEq (h : w.Positive) (s : Nat) :
    w.Gate w.cut w.cycle (w.width w.cycle) s ↔
    ∀ n, Candidate w.a w.b w.c w.cycle w.cut n → n≤s := by
  constructor
  · rintro ⟨base,early,late⟩ n (rfl|⟨i,a,b,x,rfl⟩|⟨i,t,a,b,x,z,rfl⟩)
    · exact base
    · exact early _ a b x
    obtain ⟨j,lo,_,y,u⟩ := late i a b x
    have cmp := z.2.2 j lo y
    have := Nat.mul_le_mul_right w.a (show t-1≤j-1 by omega)
    omega
  intro all
  refine ⟨all _ (.inl rfl),fun i a b x => all _ (.inr (.inl ⟨i,a,b,x,rfl⟩)),?_⟩
  intro i a b x
  obtain ⟨t,z,le⟩ := firstExists w h i a x
  exact ⟨t,z.1,le,z.2.1,all _ (.inr (.inr ⟨i,t,a,b,x,z,rfl⟩))⟩

theorem lastSG (h : w.Positive) (tri : w.c≤w.a+w.b) (pos : 0<w.cut) :
    Maximum (Candidate w.a w.b w.c w.cycle w.cut) w.start := by
  obtain ⟨_,floor,_,spec,_⟩ := w.classify h tri pos
  have bd := (gateEq w h w.start).mp ((spec _).mpr (Nat.le_refl _))
  refine ⟨?_,bd⟩
  apply Classical.byContradiction
  intro missing
  have smaller := (spec (w.start-1)).mp ((gateEq w h _).mpr (by
    intro n member
    have := bd n member
    have ne : n ≠ w.start := fun eq => missing (eq ▸ member)
    omega))
  omega

theorem maxima (a b c : Nat) (h : region a b c) :
    ∃ p q Q, Exact a b c p q Q ∧ 0<q ∧
      Maximum (fun j => Hole (loss a b c) j a b c) (q-1) ∧
      Maximum (Candidate a b c p q) Q ∧
      ∀ i, q+b≤i → i<q+b+a → Mismatch a b c p i →
        ∃ t, FirstLoss a b c i t ∧ t+2≤p/Nat.gcd a p := by
  let r := encode a b c h
  let game := r.play
  have e : game.a=a ∧ game.b=b ∧ game.c=c := recovered a b c h
  obtain ⟨v,z,p⟩ := r.preconditions
  have s : Exact game.a game.b game.c game.cycle game.cut game.start :=
    (game.classify v z p).2.2.2.2
  refine ⟨game.cycle,game.cut,game.start,?_,p,?_,?_,?_⟩
  · rwa [e.1,e.2.1,e.2.2] at s
  · have m := lastHole game v p
    unfold Play.O at m
    rwa [e.1,e.2.1,e.2.2] at m
  · have m := lastSG game v z p
    rwa [e.1,e.2.1,e.2.2] at m
  have m := firstExists game v
  unfold Play.width Play.Bad Play.S at m
  rw [e.1,e.2.1,e.2.2] at m
  exact fun i lo _ => m i lo

end Wedge.Onsets
