import OuterRoots

namespace Wedge.Param
open Road Single Lift.Merge

variable (w : Param)

def goodC (n : Nat) := ∃ i, w.sourceC i ∧ i%w.classC=n%w.classC ∧
  Route w.play.O w.c w.a w.b i n

def badC (n : Nat) := n<w.x ∨ ∃ j i, j<w.k ∧ w.r-w.x≤i ∧ i<w.r ∧ n=j*w.H+i

theorem nextBad (n t : Nat) (r : w.badC n) (h : w.play.outer t)
    (b : t=n+(w.c+w.a) ∨ t=n+(w.c+w.b)) : w.badC t := by
  have := w.geometry
  have := w.hr
  have := w.hk
  rcases r with z|⟨j,i,k,lo,hi,rfl⟩
  · rcases b with rfl|rfl
    · exact False.elim (w.outerFirst _ z h)
    exact False.elim (w.outerSide 0 n (by omega) (by omega) (by simpa using h))
  by_cases d : j+1<w.k
  · rcases b with rfl|rfl
    · exact .inr ⟨j+1,i,d,lo,hi,by rw [Nat.succ_mul];omega⟩
    exact False.elim (w.outerSide _ _ d hi h)
  have z : w.base=j*w.H+w.H := by
    unfold base
    rw [← Nat.succ_mul,show j.succ=w.k by omega]
  obtain ⟨a,c⟩ := w.outerFlash i lo hi
  rcases b with rfl|rfl
  · exact False.elim (a (by rwa [show w.base+i=j*w.H+i+(w.c+w.a) by omega]))
  exact False.elim (c (by rwa [show w.base+(w.P+i)=j*w.H+i+(w.c+w.b) by omega]))

theorem traceOuter (n : Nat) (h : w.play.outer n) : w.badC n ∨ w.goodC n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases k : n<w.c
    · have y := w.initialOuter _ h k
      by_cases l : n<w.x
      · exact .inl (.inl l)
      by_cases m : w.r-w.x≤n ∧ n<w.r
      · exact .inl (.inr ⟨0,n,by have := w.hk;omega,m.1,m.2,by simp⟩)
      exact .inr ⟨n,⟨by omega,y,by omega⟩,rfl,.here⟩
    obtain ⟨t,l,z,s,b⟩ := Play.outerBack w.zone.1 h (Nat.le_of_not_gt k)
    change n=t+(w.c+w.a) ∨ n=t+(w.c+w.b) at b
    rcases ih t l z with u|⟨i,u,g,r⟩
    · exact .inl (w.nextBad _ _ u h b)
    refine .inr ⟨i,u,?_,r.later s⟩
    have d : ∃ v, n=t+w.classC*v := by
      rcases b with e|e
      · obtain ⟨v,v1⟩ := (show w.classC ∣ w.a+w.c from Nat.gcd_dvd_left _ _)
        exact ⟨v,by rw [e,Nat.add_comm w.c,v1]⟩
      obtain ⟨v,v1⟩ := (show w.classC ∣ w.b+w.c from Nat.gcd_dvd_right _ _)
      exact ⟨v,by rw [e,Nat.add_comm w.c,v1]⟩
    obtain ⟨v,t1⟩ := d
    rwa [t1,Nat.add_mul_mod_self_left]

theorem outerGate (n : Nat) (k : w.base≤n) (h : w.play.outer n) : w.goodC n := by
  refine (w.traceOuter n h).resolve_left ?_
  have := w.geometry
  have := w.size
  have := w.ht
  have := w.baseLarge
  intro b
  rcases b with l|⟨j,i,l,_,hi,rfl⟩
  · omega
  have u := Nat.mul_le_mul_right w.H (show j+1≤w.k by omega)
  rw [Nat.succ_mul] at u
  unfold base at k
  omega

theorem outerCopies {p q m : Nat} (s : SoloCase w.play p q w.a w.c w.b m) :
    ∃ (t : Nat) (I : Nat → Nat), (∀ i : Nat, w.sourceC (I i) ∧ I i%w.classC=(t+i*p)%w.classC) ∧
      (∀ i j, i<m → j<m → I i=I j → i=j) := by
  obtain ⟨t,b,y⟩ := hasTip s.only w.base
  have g (i : Nat) : Tip w.play.O w.c w.a w.b q (t+i*p) := tipShift (s.only.stage.per.mul i) y
  have x (i : Nat) := w.outerGate (t+i*p) (by omega) (g i).2.1
  let I (i : Nat) := Classical.choose (x i)
  have ok (i : Nat) : w.sourceC (I i) ∧ I i%w.classC=(t+i*p)%w.classC ∧
      Route w.play.O w.c w.a w.b (I i) (t+i*p) := Classical.choose_spec (x i)
  refine ⟨t,I,fun i => ⟨(ok i).1,(ok i).2.1⟩,?_⟩
  intro i j l h eq
  have r := (ok i).2.2
  rw [eq] at r
  have f := sameTip s.only.swap.tri.law s.only.swap.per (g i) (g j) r (ok j).2.2
  have u : i*p<w.c+w.a := by rw [s.swap.ratio];exact Nat.mul_lt_mul_of_pos_right l s.only.stage.1
  have v : j*p<w.c+w.a := by rw [s.swap.ratio];exact Nat.mul_lt_mul_of_pos_right h s.only.stage.1
  exact Nat.eq_of_mul_eq_mul_right s.only.stage.1 (cancelPhase u v f)

end Wedge.Param
