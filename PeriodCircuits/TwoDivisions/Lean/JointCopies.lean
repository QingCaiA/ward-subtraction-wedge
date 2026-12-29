import JointRow

namespace Wedge.Road
open Single

variable {o : Nat → Prop} {d e f g q p m N : Nat}

theorem alignedTip (s : Only o p q e d f) (a : g ∣ d) (b : g ∣ e) (c : g ∣ f)
    (h : 0<g) (N : Nat) :
    ∃ n, N≤n ∧ g ∣ n ∧ ∀ i, i<g → Tip o d e f q (n+i) := by
  obtain ⟨k,l,y⟩ := hasTip s (N+q+g)
  let n := k/g*g
  have nd : g ∣ n := Nat.dvd_mul_left _ _
  have D : n+k%g=k := Nat.div_add_mod' k g
  have K := Nat.mod_lt k h
  have E : g ∣ e+f-d := Nat.dvd_sub (Nat.dvd_add b c) a
  have F : g ∣ d+f := Nat.dvd_add a c
  have law := s.swap.tri.law
  have same (i j : Nat) (hi : i<g) (dj : g ∣ j) :
      o (n+i+j)=o (k+j) := by
    rw [Nat.add_right_comm,blockLaw law s.pv s.pu s.pw a b c _ (Nat.dvd_add nd dj) i hi,
      ← blockLaw law s.pv s.pu s.pw a b c _ (Nat.dvd_add nd dj) (k%g) K,
      show n+j+k%g=k+j by omega]
  refine ⟨n,by omega,nd,?_⟩
  intro i hi
  have eq : o (n+i)=o k := by simpa only [Nat.add_zero] using same i 0 hi (Nat.dvd_zero _)
  refine ⟨by omega,?_,?_⟩
  · unfold Link
    rw [eq,same i _ hi E]
    exact y.2.1
  unfold Link
  rw [Nat.add_assoc (n+i) (d+f),same i _ hi F,same i _ hi (Nat.dvd_add F E),
    ← Nat.add_assoc k (d+f)]
  exact y.2.2

def Family (o : Nat → Prop) (d e f q N m : Nat) (t : Nat → Nat) :=
  (∀ i, i<m → N≤t i ∧ Tip o d e f q (t i)) ∧
  (∀ i j, i<m → j<m → t i%(d+e)=t j%(d+e) → i=j)

theorem manyTips (s : Only o p q e d f) (a : g ∣ d) (b : g ∣ e) (c : g ∣ f)
    (h : 0<g) (gp : g ∣ p) (eq : d+e=m*p) (N : Nat) :
    ∃ t, Family o d e f q N (m*g) t := by
  obtain ⟨n,l,_,z⟩ := alignedTip s a b c h N
  let off (i : Nat) := i%g+i/g*p
  have ip := s.stage.1
  have lg := Nat.le_of_dvd ip gp
  have small (i : Nat) (hi : i<m*g) : off i<d+e := by
    have u := (Nat.div_lt_iff_lt_mul h).mpr hi
    have v := Nat.mul_le_mul_right p (show i/g+1≤m by omega)
    have := Nat.mod_lt i h
    rw [Nat.succ_mul] at v
    unfold off
    omega
  refine ⟨fun i => n+off i,?_,?_⟩
  · intro i _
    dsimp only
    rw [show n+off i=n+i%g+i/g*p by unfold off;omega]
    exact ⟨by omega,tipShift (s.stage.per.mul (i/g)) (z _ (Nat.mod_lt i h))⟩
  intro i j hi hj v
  have r := cancelPhase (small i hi) (small j hj) v
  have f1 : i/g=j/g := by
    have t (k : Nat) : off k/p=k/g := by
      unfold off
      rw [Nat.add_mul_div_right _ _ ip,Nat.div_eq_of_lt (by have := Nat.mod_lt k h;omega),Nat.zero_add]
    rw [← t i,r,t j]
  have := Nat.div_add_mod' i g
  have := Nat.div_add_mod' j g
  unfold off at r
  rw [f1] at r
  rw [← Nat.div_add_mod' i g,← Nat.div_add_mod' j g,f1]
  omega

end Wedge.Road

namespace Wedge.Param
open Road Single Lift.Merge
variable (w : Param) {p q Q m t : Nat}

def LeftTicket (j t : Nat) :=
  w.leftH j ∧ w.play.lowMark (w.base+j) ∧
  Joined w.play.O w.a w.c w.b (w.base+j) t

def RightTicket (j t : Nat) :=
  w.sourceC j ∧ w.play.outer (w.base+j) ∧
  Joined w.play.O w.c w.a w.b (w.base+j) t

theorem getLeft (l : w.base≤t) (x : Tip w.play.O w.a w.c w.b q t) :
    ∃ j, w.LeftTicket j t := by
  obtain ⟨j,h,a,b,r⟩ := w.traceLow _ l (linkSwap.mp x.2.1)
  exact ⟨j,w.leftRange h a b,w.lowPresent h a b,(r 1 (Nat.one_dvd _) (Nat.one_dvd _)).2.swap⟩

theorem getRight (l : w.base≤t) (x : Tip w.play.O w.c w.a w.b q t) :
    ∃ j, w.RightTicket j t := by
  obtain ⟨j,h,_,r⟩ := w.outerGate _ l x.2.1
  obtain ⟨m,u,v⟩ := join w.play.lawO.rot.rot (w.sourceRoute _ h) r
  exact ⟨j,h,w.sourcePin _ h,m,u,v⟩

theorem twoFamilies (ex : Exact w.a w.b w.c p q Q) (ne : p≠w.a+w.c)
    (per : Period w.play.O q (w.a+w.c)) {u v : Nat → Nat}
    (X : Family w.play.O w.a w.c w.b q w.base m u)
    (Y : Family w.play.O w.c w.a w.b q w.base m v) : 2*m≤w.pool := by
  classical
  let A (i : Nat) := if e : i<m then Classical.choose (w.getLeft (X.1 i e).1 (X.1 i e).2) else 0
  let C (i : Nat) := if e : i<m then Classical.choose (w.getRight (Y.1 i e).1 (Y.1 i e).2) else 0
  have L (i : Nat) (h : i<m) : w.LeftTicket (A i) (u i) := by
    rw [show A i=_ from dite_eq_left h]
    exact Classical.choose_spec (w.getLeft (X.1 i h).1 (X.1 i h).2)
  have R (i : Nat) (h : i<m) : w.RightTicket (C i) (v i) := by
    rw [show C i=_ from dite_eq_left h]
    exact Classical.choose_spec (w.getRight (Y.1 i h).1 (Y.1 i h).2)
  have conflict (i j : Nat) (h : i<m) (k : j<m) (e : A i=C j) : False := by
    obtain ⟨_,a,t⟩ := L i h
    obtain ⟨_,b,r⟩ := R j k
    rw [e] at a t
    exact ne (Play.sharedForces w.zone.1 ex per (X.1 _ h).2 (Y.1 _ k).2
      (n:=w.base+C j) ⟨a.1,b.2,a.2⟩ t r)
  let F (i : Nat) := if i<m then A i else C (i-m)
  have loc (i : Nat) (h : i<2*m) : w.leftH (F i) ∨ w.sourceC (F i) := by
    unfold F
    split
    next e => exact .inl (L i e).1
    exact .inr (R _ (by omega)).1
  apply cap (2*m) _ (fun i => w.place (F i)) (fun i h => w.placement (loc i h))
  intro i j h k e
  have same := w.placeInject (loc i h) (loc j k) e
  unfold F at same
  split at same <;> split at same
  · obtain ⟨_,_,r⟩ := L i (by omega)
    rw [same] at r
    have f := Joined.trans w.play.lawO.rot.rot.swap r.symm (L j (by omega)).2.2
    exact X.2 i j (by omega) (by omega)
      (f.tips per (X.1 i (by omega)).2 (X.1 j (by omega)).2)
  · exact False.elim (conflict _ _ (by omega) (by omega) same)
  · exact False.elim (conflict _ _ (by omega) (by omega) same.symm)
  obtain ⟨_,_,r⟩ := R (i-m) (by omega)
  rw [same] at r
  have f := Joined.trans w.play.lawO.rot.rot r.symm (R (j-m) (by omega)).2.2
  have pp : Period w.play.O q (w.c+w.a) := by rwa [Nat.add_comm]
  have z := Y.2 (i-m) (j-m) (by omega) (by omega)
    (f.tips pp (Y.1 _ (by omega)).2 (Y.1 _ (by omega)).2)
  omega

theorem bothBound (s : SoloCase w.play p q w.a w.c w.b m)
    (ex : Exact w.a w.b w.c p q Q) (ne : p≠w.a+w.c) : 2*(m*w.unitG)≤w.pool := by
  have g : 0<w.unitG := Nat.pos_of_dvd_of_pos s.gp s.only.stage.1
  have a : w.unitG ∣ w.a := dirDiv s.trio.one
  have b : w.unitG ∣ w.b := dirDiv s.trio.three
  have c : w.unitG ∣ w.c := dirDiv s.trio.two
  obtain ⟨_,X⟩ := manyTips s.only.swap a c b g s.gp s.ratio w.base
  obtain ⟨_,Y⟩ := manyTips s.only c a b g s.gp s.swap.ratio w.base
  exact w.twoFamilies ex ne s.only.per X Y

end Wedge.Param

