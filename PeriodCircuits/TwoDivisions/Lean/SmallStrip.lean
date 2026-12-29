import SmallAccess

namespace Wedge.Param
open Road
variable (w : Param)

theorem farB (i : Nat) (l : i<w.a) : w.lit (w.P+i) ↔ w.pattern (w.x+i) := by
  have := w.geometry
  rw [show w.P+i=w.a+(w.x+i) by omega,w.stripB _ (by omega),and_iff_right (by omega)]

theorem farC (i : Nat) (l : i<w.a) : w.lit (2*w.P+i) ↔ w.pattern (w.x+i) := by
  have := w.geometry
  have := w.size
  change nim w.a w.b w.c (w.k*w.H+(2*w.P+i))=0 ↔ _
  rw [w.atC (t:=w.P-1-(w.x+i)+w.y) (by omega) (by omega)]
  unfold flashC Z pattern
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  grind only

theorem lowConditions (i : Nat) (l : i<w.a) (m : w.play.lowMark (w.base+i)) :
    ¬w.pattern i ∧ ¬w.pattern (w.x+i) := by
  have := w.geometry
  refine ⟨(w.stripA _ l).mp m.1,?_⟩
  intro x
  apply w.play.lawO.rot.rot.push _ ((w.farB i l).mpr x)
  change w.play.O (w.base+(w.P+i)+w.c)
  rw [show w.base+(w.P+i)+w.c=w.base+i+(w.b+w.c-w.a) by omega]
  exact m.2

theorem prevLow (i : Nat) (l : i<w.a) (k : w.W≤i)
    (m : w.play.lowMark (w.base+i)) : w.play.lowMark (w.base+(i-w.W)) := by
  have := w.geometry
  have := w.size
  obtain ⟨x,y⟩ := w.lowConditions i l m
  have a : ¬w.pattern (w.x+(i-w.W)) := by
    rw [← Nat.add_sub_assoc k,w.repeats _ (by omega) (by omega)]
    exact y
  refine ⟨(w.stripA _ (by omega)).mpr ?_,?_⟩
  · rwa [w.repeats _ k (by omega)]
  let n := w.base+(i-w.W)+(w.b+w.c-w.a)
  have u : ¬w.play.O (n-w.a) := by
    rw [show n-w.a=w.base+(2*w.P+i) by unfold n;omega]
    exact fun b => y ((w.farC i l).mp b)
  have v : ¬w.play.O (n-w.b) := by
    rw [show n-w.b=w.base+(w.P+i) by unfold n;omega]
    exact fun b => y ((w.farB i l).mp b)
  have r : ¬w.play.O (n-w.c) := by
    rw [show n-w.c=w.base+(w.P+(i-w.W)) by unfold n;omega]
    exact fun b => a ((w.farB _ (by omega)).mp b)
  apply Classical.byContradiction
  intro g
  rcases (w.play.lawO n).mp g with b|b|b
  · exact u b.2
  · exact v b.2
  exact r b.2

theorem foldLow (i : Nat) (l : i<w.a) (m : w.play.lowMark (w.base+i)) :
    ∃ j, j<w.W ∧ w.play.lowMark (w.base+j) ∧ i%w.W=j ∧
        Joined w.play.O w.a w.b w.c (w.base+j) (w.base+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<w.W
    · exact ⟨i,h,m,Nat.mod_eq_of_lt h,_,.here,.here⟩
    have := w.hx
    have := w.geometry
    have := w.size
    have x := w.prevLow i l (by omega) m
    obtain ⟨j,u,y,r,b⟩ := ih (i-w.W) (by omega) (by omega) x
    refine ⟨_,u,y,by rw [Nat.mod_eq_sub_mod (by omega : w.W≤i)];exact r,?_⟩
    exact Joined.trans w.play.lawO b (Road.adjacent w.play.lawO
      (by change w.base+(i-w.W)+(w.a+w.c)=w.base+i+(w.a+w.b);omega) x m)

def lowSource (n : Nat) := ∃ j, j<w.W ∧ ¬w.pattern j ∧ ¬w.pattern (w.x+j) ∧
    ∀ K, K ∣ w.a+w.b → K ∣ w.a+w.c → (w.base+j)%K=n%K ∧
      Joined w.play.O w.a w.b w.c (w.base+j) n

theorem traceLow (n : Nat) (l : w.base≤n) (m : w.play.lowMark n) : w.lowSource n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have := w.geometry
    by_cases k : n<w.base+w.a
    · have eq : n=w.base+(n-w.base) := by omega
      have sm : n-w.base<w.a := by omega
      obtain ⟨j,v,x,r,b⟩ := w.foldLow (n-w.base) sm (by rwa [← eq])
      have := w.zone.1.1.2
      change 2*(w.c-w.b)<w.a at this
      obtain ⟨y,z⟩ := w.lowConditions _ (by omega) x
      refine ⟨_,v,y,z,?_⟩
      intro K A H
      obtain ⟨u,g⟩ := (show K ∣ w.W by
        rw [show w.W=w.a+w.c-(w.a+w.b) by omega];exact Nat.dvd_sub H A)
      have r1 : n=w.base+j+K*(u*((n-w.base)/w.W)) := by
        have y1 := Nat.mod_add_div (n-w.base) w.W
        rw [← Nat.mul_assoc,← g,← r]
        omega
      exact ⟨by rw [r1,Nat.add_mul_mod_self_left],by rwa [← eq] at b⟩
    obtain ⟨i,d,u,s,b⟩ := Play.lowBack w.zone.1 m (by change w.a≤n;omega)
    change n=i+(w.a+w.b) ∨ n=i+(w.a+w.c) at b
    have k1 : w.base≤i := Nat.le_of_not_gt (fun z => w.lowBlank i (by omega) z u)
    obtain ⟨j,v,x,y,r⟩ := ih i d k1 u
    refine ⟨_,v,x,y,?_⟩
    intro K A H
    obtain ⟨a,t⟩ := r K A H
    have f : ∃ m, n=i+K*m := by
      rcases b with rfl|rfl
      · obtain ⟨m,h⟩ := A
        exact ⟨m,by rw [h]⟩
      obtain ⟨m,h⟩ := H
      exact ⟨m,by rw [h]⟩
    obtain ⟨v1,g⟩ := f
    exact ⟨by rw [g,Nat.add_mul_mod_self_left,a],Joined.trans w.play.lawO t ⟨_,.next s .here,.here⟩⟩

end Wedge.Param
