import MiddleRoots

namespace Wedge.Param
open Road

variable (w : Param)

def gateLo := max w.x (w.r-w.x)
def gateHi := min w.y w.r
def gateSize := w.gateHi-w.gateLo
def gateAt (t : Nat) := w.base+(w.P-w.W)+t

theorem gates :
    w.gateLo<w.gateHi ∧ w.gateSize=min (min w.x (w.r-w.x)) (min (w.W-2*w.x) (w.W-w.r)) := by
  have := w.hr
  have := w.ht
  have := w.size
  have := w.hy
  have := w.hx
  unfold gateSize gateHi gateLo
  omega

theorem trackNoB (j i : Nat) (l : j<w.k) (t : i<w.x) :
    ¬w.play.central (w.track j i+(w.b+w.c)) := by
  intro a
  have := w.geometry
  have := w.hr
  have := w.ht
  have := w.hy
  have := w.size
  have k := Nat.mul_le_mul_right w.W (show j+1≤w.k by omega)
  have : w.P=w.k*w.W+w.r := w.eq
  let h := w.P+(w.a-(j+1)*w.W+i)
  have b : w.P≤h ∧ h<2*w.P ∧ h<w.H := by
    have t1 := Nat.le_mul_of_pos_left w.W (by omega : 0<j+1)
    unfold h
    omega
  have eq : w.track j i+(w.b+w.c)=(j+1)*w.H+h := by
    unfold h
    rw [w.trackEq _ _ l,Nat.succ_mul j w.H]
    omega
  have lt := Nat.mul_le_mul_right w.H (show j+1≤w.k by omega)
  have r := a.1
  change nim w.a w.b w.c _=0 at r
  rw [eq,w.formula _ (by rw [Nat.succ_mul w.k];omega),w.read_word _ _ b.2.2] at r
  unfold readRow block at r
  rw [ite_eq_right (by omega),ite_eq_left b.2.1] at r
  have v : w.V (2*w.P-1-h)=1 := by
    have z : 2*w.P-1-h-w.x=w.W-1-i+j*w.W := by
      unfold h
      have e : (j+1)*w.W=j*w.W+w.W := Nat.succ_mul _ _
      omega
    unfold V
    rw [z,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
  have g (m : Nat) : w.growB m (2*w.P-1-h) ≠ 0 := by
    unfold growB
    rw [v]
    split <;> simp
  have f : w.flashB (2*w.P-1-h) ≠ 0 := by
    unfold flashB
    rw [v]
    split <;> (try split) <;> (try split) <;> decide
  unfold row at r
  split at r
  · exact g _ r
  split at r
  · exact g _ r
  exact f r

theorem bridgeEq {a b c W M j : Nat} (h : c-b=W) (l : W≤M) (k : b<c) :
    M+j-W+(a+c-b)=M+(a+j) := by omega

theorem trackNoA (i : Nat) (h : i<w.x) :
    ¬w.play.central (w.track (w.k-1) i+(w.b+w.a)) := by
  have := w.geometry
  have := w.hr
  have := w.ht
  have := w.hy
  have := w.size
  have := w.hk
  have := w.baseLarge
  let j := w.r-w.x+i
  have u : j<w.W := by unfold j;omega
  have v : w.base=(w.k-1)*w.H+w.H := by
    unfold base
    rw [← Nat.succ_mul,show (w.k-1).succ=w.k by omega]
  have eq : w.track (w.k-1) i+(w.b+w.a)=w.base+j-w.W := by
    rw [w.trackLast]
    unfold j
    omega
  have sh := w.stripB j (by omega)
  intro m
  obtain ⟨x,y⟩ := m
  rw [eq,w.beforeBase _ u] at x
  change w.play.O (w.track (w.k-1) i+(w.b+w.a)+(w.a+w.c-w.b)) at y
  rw [eq,bridgeEq w.geometry.2.2.2.2.2.1 w.baseLarge w.geometry.2.2.1] at y
  exact Nat.not_le_of_gt x (sh.mp y).1

theorem trackDouble (i : Nat) (h : i<w.x)
    (m : w.play.central (w.track (w.k-1) i+2*w.b)) :
    let j := w.r-w.x+i
    w.gateLo≤j ∧ j<w.gateHi ∧ w.track (w.k-1) i+2*w.b=w.gateAt j := by
  intro j
  have := w.geometry
  have := w.hr
  have := w.ht
  have := w.hy
  have := w.size
  have := w.hk
  have l : w.r-w.x≤j ∧ j<w.r ∧ j<w.W := by unfold j;omega
  have v : w.base=(w.k-1)*w.H+w.H := by
    unfold base
    rw [← Nat.succ_mul,show (w.k-1).succ=w.k by omega]
  have eq : w.track (w.k-1) i+2*w.b=w.gateAt j := by
    rw [w.trackLast]
    unfold gateAt j
    omega
  obtain ⟨x,y⟩ := m
  change w.play.O (w.track (w.k-1) i+2*w.b+(w.a+w.c-w.b)) at y
  rw [eq,show w.gateAt j+(w.a+w.c-w.b)=w.base+(w.b+j) by unfold gateAt;omega] at y
  have := (w.stripC j l.2.2).mp y
  have k : j<w.y := by
    apply Nat.lt_of_not_ge
    intro bad
    let t := j-w.y
    have t0 : t<w.x := by unfold t;omega
    rw [eq,show w.gateAt j=w.base+(w.a+t) by unfold gateAt t;omega] at x
    have := (w.stripB t (by omega)).mp x
    omega
  unfold gateLo gateHi
  exact ⟨by omega,by omega,eq⟩

theorem trackBefore (j i : Nat) (l : j<w.k) (t : i<w.x) :
    w.track j i<w.base := by
  have := w.geometry
  have := w.size
  have := Nat.mul_le_mul_right w.H (show j+1≤w.k by omega)
  rw [Nat.succ_mul j w.H] at this
  rw [w.trackEq j i l]
  unfold base
  omega

def advanced (n : Nat) := ∃ t, w.gateLo≤t ∧ t<w.gateHi ∧ w.play.central (w.gateAt t) ∧
    Route w.play.O w.b w.a w.c (w.gateAt t) n

theorem traceMiddle (n : Nat) (h : w.play.central n) :
    (∃ j i, j<w.k ∧ i<w.x ∧ n=w.track j i) ∨ w.advanced n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have := w.hk
    by_cases g : n<w.b
    · obtain ⟨i,t,u⟩ := w.initTrack n h g
      exact .inl ⟨0,i,by omega,t,u⟩
    obtain ⟨m,l,r,s,b⟩ := Play.centralBack w.zone.1 h (by exact Nat.le_of_not_gt g)
    rcases ih m l r with ⟨j,i,k,t,eq⟩|⟨v,lo,hi,y,path⟩
    · subst m
      change n=w.track j i+(w.b+w.a) ∨ n=w.track j i+(w.b+w.c) ∨
        (n=w.track j i+2*w.b ∧ w.play.middle4 (w.track j i)) at b
      rcases b with rfl|rfl|⟨rfl,rect⟩
      · by_cases z : j+1<w.k
        · exact .inl ⟨j+1,i,z,t,by unfold track;rw [Nat.succ_mul];omega⟩
        rw [show j=w.k-1 by omega] at h
        exact False.elim (w.trackNoA _ t h)
      · exact False.elim (w.trackNoB _ _ k t h)
      have je : j=w.k-1 := by
        by_cases a : j+1<w.k
        · exact False.elim (w.trackNoSquare _ _ a t rect)
        omega
      subst j
      obtain ⟨x,y,e⟩ := w.trackDouble i t h
      exact .inr ⟨_,x,y,by rwa [← e],by rw [e];exact .here⟩
    exact .inr ⟨v,lo,hi,y,path.later s⟩

theorem middleGate (n : Nat) (k : w.base≤n) (h : w.play.central n) : w.advanced n := by
  rcases w.traceMiddle n h with ⟨j,i,l,t,rfl⟩|t
  · have := w.trackBefore _ _ l t
    omega
  exact t

end Wedge.Param
