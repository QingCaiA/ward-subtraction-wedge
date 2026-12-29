import Return
import Lower

namespace Wedge.Play
variable (w : Play)

def capAt (q p : Nat) :=
  if p ∣ w.a+w.b ∨ p ∣ w.a+w.c then q+w.a+w.b
  else q+w.b+(w.width p-2)*w.a

noncomputable def start := leastTrue (w.Gate w.cut w.cycle (w.width w.cycle))

theorem cap (tri : w.c ≤ w.a+w.b) {q p : Nat} (hp : 0 < p) (per : Period w.O q p) :
    Period w.S (w.capAt q p) p := by
  unfold capAt
  split
  · exact w.sumCeiling tri hp per (by assumption)
  · exact w.ceiling tri hp per _ (w.widthReturn hp).1 (w.widthReturn hp).2

theorem classify (g : w.Positive) (tri : w.c ≤ w.a+w.b) (pos : 0 < w.cut) :
    w.cut+w.cycle ≤ w.boundO ∧ w.cut+w.a ≤ w.start ∧
    w.start ≤ w.capAt w.cut w.cycle ∧
    (∀ s, w.Gate w.cut w.cycle (w.width w.cycle) s ↔ w.start ≤ s) ∧
    Exact w.a w.b w.c w.cycle w.cut w.start := by
  obtain ⟨p,b,o,allO⟩ := w.returnSpec g
  have h := w.cap tri p o
  have A := w.ha
  have B := w.hb
  have wt := w.widthReturn p
  have u := w.gate tri p o _ wt.1 wt.2
  have l : w.cut+w.a ≤ w.capAt w.cut w.cycle := by unfold capAt;split <;> omega
  have witness := (u _ l).mp h
  have z := leastSpec _ ⟨_,witness⟩
  have t : w.Gate w.cut w.cycle (w.width w.cycle) w.start := z.1
  have pr := (u _ t.1).mpr t
  have E (s : Nat) : w.Gate w.cut w.cycle (w.width w.cycle) s ↔ w.start ≤ s := by
    refine ⟨z.2 _,fun hs => ?_⟩
    exact (u _ (Nat.le_trans t.1 hs)).mp (pr.later hs)
  refine ⟨b,t.1,z.2 _ witness,E,p,fun s d hd => ⟨allO s d hd,?_⟩⟩
  change Period w.S s d ↔ _
  constructor
  · intro dp
    have f := pullback w.ha w.hb w.hc dp
    have hh := (allO _ _ hd).mp f
    have h₀ : w.cut+w.a ≤ s := by omega
    exact ⟨hh.1,(E s).mp ((u s h₀).mp (dp.earlier hd pr))⟩
  · rintro ⟨⟨k,rfl⟩,e⟩
    rw [Nat.mul_comm]
    exact (pr.mul k).later e

theorem firstExcess (g : w.Positive) (tri : w.c ≤ w.a+w.b) (pos : 0 < w.cut) :
    (w.start = w.cut+w.a ↔
      ∀ n, w.cut+w.a ≤ n → n < w.cut+w.a+w.b → ¬w.Bad w.cycle n) ∧
    (w.start > w.cut+w.a+w.b ↔
      ∃ n, w.cut+w.b ≤ n ∧ n < w.cut+w.b+w.a ∧ w.Bad w.cycle n ∧ ¬w.O (n+w.a)) := by
  obtain ⟨_,lo,_,E,p,all⟩ := w.classify g tri pos
  have hv := (all w.start w.cycle p).2.mpr ⟨Nat.dvd_refl _,Nat.le_refl _⟩
  have T : Period w.S w.start w.cycle := hv
  have f := w.returnSpec g
  have s := w.transmit tri p f.2.2.1
  have b := w.hb
  have a := w.ha
  constructor
  · constructor
    · intro eq n hn _
      exact fun bad => bad (T n (by omega))
    · intro h
      suffices w.start ≤ w.cut+w.a by omega
      apply (E _).mp
      refine ⟨Nat.le_refl _,?_,?_⟩
      · exact fun i x y z => False.elim (h _ x (by omega) z)
      · exact fun i x y z => False.elim (h i (by omega) (by omega) z)
  · constructor
    · intro l
      apply Classical.byContradiction
      intro nh
      have H : w.start ≤ w.cut+w.a+w.b := by
        apply (E _).mp
        refine ⟨by omega,fun _ _ _ _ => by omega,?_⟩
        intro n x y z
        have win : w.O (n+w.a) := Classical.byContradiction fun h => nh ⟨n,x,y,z,h⟩
        obtain ⟨m,t,r,_⟩ := w.firstHit f.2.2.1 _ (w.widthReturn p).1 (w.widthReturn p).2
          n (by omega) (w.mismatchHigh f.2.2.1 (by omega) z)
        exact ⟨1,by omega,by omega,by simpa using win,by simp;omega⟩
      omega
    · rintro ⟨n,x,_,z,v⟩
      have bad := (s _ x).mpr ⟨z,v⟩
      by_cases l : w.start ≤ n+w.a
      · exact False.elim (bad (T _ l))
      omega

end Wedge.Play

namespace Wedge.Param
variable (w : Param)

def play : Play := ⟨w.a,w.b,w.c,w.geometry.1,by have := w.geometry;omega,w.geometry.2.2.1⟩

theorem preconditions :
    w.play.Positive ∧ w.play.c ≤ w.play.a+w.play.b ∧ 0 < w.play.cut := by
  have h := w.geometry
  have g : w.play.Positive := by
    change 2*w.a < w.c ∧ w.c < 3*w.a
    omega
  obtain ⟨d,p,t⟩ := (w.play.haveCut g).1
  have l := (w.lower w.play.cut d p).1 t
  have := w.size
  have := w.hy
  have := w.hr
  unfold floorO gap at l
  exact ⟨g,show w.c ≤ w.a+w.b by omega,by omega⟩

end Wedge.Param
