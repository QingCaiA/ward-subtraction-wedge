import SoloBound

namespace Wedge.Play

variable {b : Play} {n t p q Q : Nat}

def middle3 (b : Play) (n : Nat) :=
  b.O n ∧ b.O (n+(b.a+b.b-b.c)) ∧ b.O (n+(b.b+b.c-b.a))

def middle4 (b : Play) (n : Nat) := b.middle3 n ∧ b.O (n+2*b.b)

theorem middleInt (z : b.Zone) :
    b.middle4 n ↔ b.Rect n b.b b.a b.c := by
  have := b.ha
  have := b.hb
  have := b.hc
  unfold Zone Narrow at z
  unfold middle4 middle3 Rect
  rw [show (↑n:Int)+b.b+b.a-b.c=↑(n+(b.a+b.b-b.c)) by omega,
      show (↑n:Int)+b.b+b.c-b.a=↑(n+(b.b+b.c-b.a)) by omega,
      show (↑n:Int)+2*b.b=↑(n+2*b.b) by omega]
  simp only [Lift.nowZ]
  grind only

theorem middleBack (z : b.Zone) (r : b.middle4 n) (l : b.c-b.b≤n) :
    b.a+b.c≤n ∧ b.middle4 (n-(b.a+b.c)) := by
  have := b.ha
  have := b.hb
  have := b.hc
  have R := (middleInt z).mp r
  have recB (j : Int) (hj : 0≤j) :
      b.Z j ↔ ¬b.Z (j-b.b) ∧ ¬b.Z (j-b.a) ∧ ¬b.Z (j-b.c) := by
    rw [b.zLaw hj];grind only
  rcases b.backRect (by omega) (by omega) (by omega) recB R with y|⟨y,_⟩
  · have := b.nonnegZ y.1
    refine ⟨by omega,(middleInt z).mpr ?_⟩
    rwa [show (↑(n-(b.a+b.c)):Int)=↑n-b.a-b.c by omega]
  exact False.elim ((b.noRect z.1 _).1 y)

theorem middlePhase (z : b.Zone) (r : b.middle4 n) :
    n%(b.a+b.c)<b.c-b.b := by
  have := b.ha
  have := b.hb
  have := b.hc
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<b.c-b.b
    · rwa [Nat.mod_eq_of_lt (by omega : n<b.a+b.c)]
    obtain ⟨k,y⟩ := middleBack z r (by omega)
    have m := ih (n-(b.a+b.c)) (by omega) y
    rw [← Nat.add_mod_right (n-(b.a+b.c)) (b.a+b.c),Nat.sub_add_cancel k] at m
    exact m

theorem middleHole (z : b.Zone) (r : b.middle3 n) (f : ¬b.O (n+2*b.b)) :
    b.J (n+b.b) := by
  have := b.ha
  have := b.hb
  have := b.hc
  have z0 := z
  unfold Zone Narrow at z0
  obtain ⟨h,x,y⟩ := r
  refine ⟨b.lawO.rot.push _ h,?_,by rwa [show n+b.b+b.b=n+2*b.b by omega],?_⟩
  · rw [show n+b.b+b.a=n+(b.a+b.b-b.c)+b.c by omega]
    exact b.lawO.rot.rot.push _ x
  rw [show n+b.b+b.c=n+(b.b+b.c-b.a)+b.a by omega]
  exact b.lawO.push _ y

theorem tailFour (z : b.Zone) (e : Exact b.a b.b b.c p q Q)
    (l : q≤n+b.b) (r : b.middle3 n) : b.middle4 n := by
  have per : Period b.O q p := ((e.2 q p e.1).1).mpr ⟨Nat.dvd_refl _,by omega⟩
  exact ⟨r,Classical.byContradiction (fun v => b.future e.1 per _ l (middleHole z r v))⟩

theorem nextFour (r : b.middle4 n) (l : q≤n) (per : Period b.O q p) : b.middle4 (n+p) := by
  have shift (d : Nat) : b.O (n+p+d)=b.O (n+d) := by
    rw [show n+p+d=n+d+p by omega,per _ (by omega)]
  unfold middle4 middle3 at *
  rwa [per _ l,shift,shift,shift]

theorem shortArc {W H : Nat} (g : 2*W<H) (r : ∀ i, (n+i*p)%H<W) :
    H ∣ p := by
  let y := p%H
  let a (i : Nat) := (n+i*p)%H
  have u : y<H := Nat.mod_lt _ (by omega)
  have step (i : Nat) : a (i+1)=(a i+y)%H := by
    unfold a y
    rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_mod]
  have small (i : Nat) : a i<W := r i
  apply Nat.dvd_of_mod_eq_zero
  change y=0
  by_cases h : y<W
  · have grow (i : Nat) : a i=a 0+i*y := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := small i
        rw [step,Nat.mod_eq_of_lt (by omega : a i+y<H),ih,Nat.succ_mul,Nat.add_assoc]
    apply Classical.byContradiction
    intro f
    have := Nat.mul_le_mul_left W (show 1≤y by omega)
    rw [Nat.mul_one] at this
    have := grow W
    have := small W
    omega
  have shrink (i : Nat) : a i+i≤a 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have s := small (i+1)
      have z : H≤a i+y := by
        apply Nat.le_of_not_gt
        intro l
        rw [step,Nat.mod_eq_of_lt l] at s
        omega
      have := small i
      rw [step,Nat.mod_eq_sub_mod z,Nat.mod_eq_of_lt (by omega : a i+y-H<H)]
      omega
  have := shrink W
  have := small 0
  omega

theorem forcesH (z : b.Zone) (e : Exact b.a b.b b.c p q Q)
    (l : q≤n) (r : b.middle3 n) : p=b.a+b.c := by
  have := b.ha
  have := b.hb
  have := b.hc
  have per : Period b.O q p := ((e.2 q p e.1).1).mpr ⟨Nat.dvd_refl _,by omega⟩
  have x := tailFour z e (by omega) r
  have g := z.1.2
  have d : b.a+b.c ∣ p := shortArc (n:=n) (W:=b.c-b.b) (by omega)
    (fun i => middlePhase z (nextFour x l (per.mul i)))
  have := (b.boundedAnswer z e).1
  exact ((Stretch.underTwo e.1 (by omega : p<2*(b.a+b.c))).mp d).symm

end Wedge.Play
