import FlashCut

namespace Wedge.Param
open Lift Lift.Merge
variable (w : Param)

theorem blinkSpec (i : Nat) : w.blink i ↔ w.lit i ≠ w.play.O (w.base+i-w.W) := by
  have := w.baseLarge
  change (w.lit i ≠ (w.W≤w.base+i ∧ w.play.O (w.base+i-w.W))) ↔ _
  rw [and_iff_right (by omega : w.W≤w.base+i)]

theorem afterStart (i : Nat) (l : w.W≤i) : w.blink i ↔ w.lit i ≠ w.lit (i-w.W) := by
  rw [w.blinkSpec,Nat.add_sub_assoc l]
  rfl

theorem firstBlink (i : Nat) (h : i<w.W) : w.blink i ↔ w.anchor i := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.hy
  rw [w.blinkSpec,propext (w.stripA i (by omega)),propext (w.atStart i h),propext (w.beforeBase i h)]
  unfold anchor portal notch
  grind only

theorem secondBlink (i : Nat) (h : i<w.W) : w.blink (w.a+i) ↔ w.portal i := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.hy
  rw [w.afterStart _ (by omega),propext (w.stripB i (by omega)),propext (w.atStart i h),
     propext (w.stripA (w.a+i-w.W) (by omega)),propext (w.lastStrip _ h)]
  unfold portal
  grind only

theorem thirdBlink (i : Nat) (h : i<w.W) (b : w.blink (w.b+i)) :
    w.portal i ∨ (i+w.x<w.W ∧ w.portal (i+w.x)) := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.ht
  have := w.hy
  have := w.hx
  rw [w.afterStart _ (by omega),propext (w.stripC i h),propext (w.atStart i h),
    show w.b+i-w.W=w.a+(w.P+i-w.W) by omega,propext (w.stripB _ (by omega))] at b
  have m : w.pattern (w.P+i-w.W) ↔ w.y≤i := by
    unfold pattern
    rw [show w.P-1-(w.P+i-w.W)=w.W-1-i by omega,Nat.mod_eq_of_lt (by omega : w.W-1-i<w.W)]
    omega
  rw [propext m] at b
  unfold portal
  grind only

theorem cutStep (i : Nat) (h : i<w.c) (b : w.blink i) :
    w.anchor i ∨ (∃ t, w.notch t ∧ i=w.a+w.W+t) ∨ ∃ j d, i=j+d ∧ Dir w.play d ∧ w.blink j := by
  have := w.geometry
  have := w.size
  have := w.hr
  have := w.hy
  by_cases l : i<w.W
  · exact .inl ((w.firstBlink i l).mp b)
  right
  by_cases m : i<w.a
  · rw [w.afterStart _ (by omega),propext (w.stripA i m),propext (w.stripA _ (by omega)),
      propext (w.repeats i (by omega) (by omega))] at b
    exact False.elim (b rfl)
  by_cases k : i<w.b
  · let j := i-w.a
    have eq : i=w.a+j := by unfold j;omega
    rw [eq] at b
    by_cases j0 : j<w.W
    · exact .inr ⟨j,w.a,by omega,.inl rfl,(w.firstBlink _ j0).mpr (.inl ((w.secondBlink _ j0).mp b))⟩
    rw [w.afterStart _ (by omega),Nat.add_sub_assoc (by omega : w.W≤j),
      propext (w.stripB j (by omega)),propext (w.stripB (j-w.W) (by omega)),
      propext (w.repeats j (by omega) (by omega))] at b
    have k1 : j-w.W<w.x := by
      apply Nat.lt_of_not_ge
      intro f
      apply b
      rw [and_iff_right f,and_iff_right (by omega : w.x≤j)]
    have k2 := w.atStart (j-w.W) (by omega)
    have k3 : w.pattern j := by
      apply Classical.byContradiction
      intro f
      apply b
      grind only
    rw [w.repeats _ (by omega) (by omega)] at k2
    exact .inl ⟨j-w.W,⟨(k2.mp k3).1,k1⟩,by omega⟩
  right
  let j := i-w.b
  have eq : i=w.b+j := by unfold j;omega
  rw [eq] at b
  rcases w.thirdBlink j (by omega) b with u|⟨e,r⟩
  · exact ⟨j,w.b,by omega,.inr (.inl rfl),(w.firstBlink _ (by omega)).mpr (.inl u)⟩
  exact ⟨w.a+(j+w.x),w.a,by omega,.inl rfl,(w.secondBlink _ e).mpr r⟩

theorem cutSource {P : Nat → Prop} {n : Nat}
    (l : w.base≤n) (x : w.shiftView.diff n) (t : ToGoal w.shiftView P n) :
    ∃ i, w.anchor i ∧ w.shiftView.diff (w.seedAt i) ∧ ToGoal w.shiftView P (w.seedAt i) ∧
      (w.base+i)%scale w.a w.b w.c=n%scale w.a w.b w.c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have via (m d : Nat) (e : n=m+d) (mn : w.base≤m) (f : Dir w.play d)
        (y : w.shiftView.diff m) :
        ∃ i, w.anchor i ∧ w.shiftView.diff (w.seedAt i) ∧ ToGoal w.shiftView P (w.seedAt i) ∧
          (w.base+i)%scale w.a w.b w.c=n%scale w.a w.b w.c := by
      subst n
      have := f.pos
      obtain ⟨i,a,b,c,r⟩ := ih m (by omega) mn y (.back f x t)
      have dv : scale w.a w.b w.c ∣ d := Single.dirDiv f
      obtain ⟨j,rfl⟩ := dv
      exact ⟨i,a,b,c,by rw [Nat.add_mul_mod_self_left];exact r⟩
    by_cases u : n<w.base+w.c
    · have eq : n=w.base+(n-w.base) := by omega
      have a : w.blink (n-w.base) := by unfold blink; rwa [← eq]
      rcases w.cutStep _ (by omega) a with h|⟨i,h,e⟩|⟨j,d,e,f,k⟩
      · by_cases lt : n-w.base<w.x
        · have key : w.notch (n-w.base) := by
            have := w.hr
            unfold anchor portal notch at *
            omega
          have link := w.notchLinks key
          refine ⟨_,h,by rw [seedAt,ite_eq_left lt];exact link.2.1,?_,by rw [← eq]⟩
          rw [seedAt,ite_eq_left lt]
          have bd : Dir w.play w.b := .inr (.inl rfl)
          have := link.1
          apply ToGoal.back bd
          · rwa [Nat.sub_add_cancel (by omega : w.b≤w.base+(n-w.base)),← eq]
          rwa [Nat.sub_add_cancel (by omega : w.b≤w.base+(n-w.base)),← eq]
        refine ⟨_,h,?_,?_,by rw [← eq]⟩
        · rw [seedAt,ite_eq_right lt];exact a
        rw [seedAt,ite_eq_right lt,← eq]
        exact t
      · have link := w.notchLinks h
        have := w.geometry
        have := link.1
        have u1 : n=w.base+i-w.b+w.a+w.c := by omega
        refine ⟨i,.inr h,by rw [seedAt,ite_eq_left h.2];exact link.2.1,?_,?_⟩
        · rw [seedAt,ite_eq_left h.2]
          have dc : Dir w.play w.c := .inr (.inr rfl)
          exact .back (d:=w.a) (.inl rfl) link.2.2 (.back dc (by rwa [← u1]) (by rwa [← u1]))
        have d1 : scale w.a w.b w.c ∣ w.W := by
          rw [← w.geometry.2.2.2.2.2.1]
          exact Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
            (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        obtain ⟨m,u2⟩ := Nat.dvd_add (show scale w.a w.b w.c ∣ w.a from Nat.gcd_dvd_left _ _) d1
        rw [show n=w.base+i+scale w.a w.b w.c*m by omega,Nat.add_mul_mod_self_left]
      exact via (w.base+j) d (by omega) (by omega) f k
    obtain ⟨m,d,e,f,y⟩ := View.predecessor x (by change w.W≤n;have := w.baseLarge;omega)
    have h : d≤w.c := f.le
    exact via m d e (by omega) f y

end Wedge.Param
