import TurnsAtSum

namespace Wedge.Single
open Lift Lift.Merge Stretch

variable {b : Play} {p q u v w k L G : Nat}

def Margin (p r m : Nat) := r≤m%p ∧ m%p+r≤p

structure SoloCase (b : Play) (p q u v w k : Nat) : Prop where
  narrow : b.Narrow
  trio : Trio b u v w
  only : Only b.O p q u v w
  ratio : u+v=k*p
  gp : scale b.a b.b b.c ∣ p
  small : k*scale b.a b.b b.c ≤ b.a

theorem SoloCase.swap (s : SoloCase b p q u v w k) : SoloCase b p q v u w k :=
  ⟨s.narrow,s.trio.swap,s.only.swap,by rw [Nat.add_comm];exact s.ratio,s.gp,s.small⟩

theorem dirDiv {d : Nat} (a : Dir b d) : scale b.a b.b b.c ∣ d := by
  rcases a with rfl|rfl|rfl
  · exact Nat.gcd_dvd_left _ _
  · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

theorem SoloCase.contactSize (s : SoloCase b p q u v w k)
    (pos : 0<L) (dv : scale b.a b.b b.c ∣ L) (m : NearMark b.O q u w L) :
    k*scale b.a b.b b.c ≤ L := by
  by_cases long : b.a<L
  · exact Nat.le_trans s.small (Nat.le_of_lt long)
  let g := scale b.a b.b b.c
  let V : View := ⟨b,L,by omega⟩
  obtain ⟨sign,n,l,x⟩ := m
  have t : Trap V.diff u v w n := by
    cases sign
    · exact ((meeting s.only l).2.mpr x).1
    exact ((meeting s.only l).1.mpr x).1
  have p0 := s.only.stage.1
  have lim := delayBound (g:=V) s.narrow s.trio s.only.stage.per p0 s.only.hit l t pos
    (fun _ d => dirDiv d) (Nat.pos_of_dvd_of_pos s.gp p0) s.gp
    (show L≤L/g*g by rw [Nat.div_mul_cancel dv];omega)
  rw [s.ratio] at lim
  have := Nat.mul_le_mul_right g (Nat.le_of_mul_le_mul_right lim p0)
  rwa [Nat.div_mul_cancel dv] at this

theorem SoloCase.margin (s : SoloCase b p q u v w k) :
    Margin p (k*scale b.a b.b b.c) (u+w) := by
  obtain ⟨pos,lt,m1,m2⟩ := residualContacts s.only
  have d : scale b.a b.b b.c ∣ (u+w)%p := by
    have h := Nat.dvd_sub (Nat.dvd_add (dirDiv s.trio.one) (dirDiv s.trio.three))
      (Nat.dvd_mul_left_of_dvd s.gp ((u+w)/p))
    rwa [show u+w-(u+w)/p*p=(u+w)%p by have := Nat.div_add_mod' (u+w) p;omega] at h
  have z := s.contactSize (by omega) (Nat.dvd_sub s.gp d) m2
  exact ⟨s.contactSize pos d m1,by omega⟩

theorem SoloCase.strictSize (s : SoloCase b p q u v w k) :
    2*(k*scale b.a b.b b.c)<p ∧ 2*(k*k)*scale b.a b.b b.c<u+v := by
  have m := s.margin
  have t := s.swap.margin
  have d := residuesDistinct s.only
  unfold Margin at *
  have f : 2*(k*scale b.a b.b b.c)<p := by omega
  have kp : 0<k := by
    have z := s.ratio
    have a := s.only.pu
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.zero_mul] at z
    omega
  refine ⟨f,?_⟩
  rw [s.ratio,Nat.mul_assoc 2,Nat.mul_assoc k k,← Nat.mul_left_comm k 2]
  exact Nat.mul_lt_mul_of_pos_left f kp

variable {a b1 c Q : Nat}

theorem basicSize (h : region a b1 c) (e : Exact a b1 c p q Q)
    (arr : Arrangement a b1 c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) (ratio : u+v=k*p) :
    k*scale a b1 c ≤ a := by
  have p0 := e.1
  have ga : scale a b1 c ∣ a := Nat.gcd_dvd_left _ _
  have gb : scale a b1 c ∣ b1 :=
    Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  by_cases l : p≤a
  · obtain ⟨L,lo,hi,m⟩ := (getOnly h e arr hit x y).existsContact
    have cap := quantitative h e arr hit x y lo (by omega) m
      (show L≤a/scale a b1 c*scale a b1 c by rw [Nat.div_mul_cancel ga];omega)
    rw [ratio] at cap
    have := Nat.mul_le_mul_right (scale a b1 c) (Nat.le_of_mul_le_mul_right cap p0)
    rwa [Nat.div_mul_cancel ga] at this
  obtain ⟨_,_,ha,hb,hc,z⟩ := Ledger.setup h e
  have t := h.1
  have z1 := h.2.2.1
  have sm := Nat.le_of_dvd (show 0<b1-2*a by omega)
    (Nat.dvd_sub gb (Nat.dvd_mul_left_of_dvd ga 2))
  have dk : k≤4 := by
    by_cases e1 : k≤4
    · exact e1
    have := Nat.mul_le_mul_right p (show 5≤k by omega)
    unfold Arrangement at arr
    omega
  have := Nat.mul_le_mul_right (scale a b1 c) dk
  omega

theorem toSolo (h : region a b1 c) (e : Exact a b1 c p q Q)
    (arr : Arrangement a b1 c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) (ratio : u+v=k*p) :
    ∃ g : Play, g.a=a ∧ g.b=b1 ∧ g.c=c ∧ SoloCase g p q u v w k := by
  obtain ⟨g,rfl,rfl,rfl,sm,_⟩ := setup h e
  have := g.hb
  have := g.hc
  have t : Trio g u v w := by unfold Arrangement at arr;constructor <;> (try unfold Dir) <;> omega
  exact ⟨g,rfl,rfl,rfl,sm,t,getOnly h e arr hit x y,ratio,(gcdSieve h e).1.1,basicSize h e arr hit x y ratio⟩

end Wedge.Single
