import TwoMarks
import Cones
namespace Wedge.Single
open Lift Lift.Merge Stretch

def Contact (o : Nat → Prop) (u w L : Nat) (sign : Bool) (n : Nat) :=
  if sign then Red o u w n ∧ Blue o u w (n-L)
  else Blue o u w n ∧ Red o u w (n-L)

def Isolated (o : Nat → Prop) (q u v w : Nat) :=
  ∃ L sign n, 0<L ∧ q+L≤n ∧ Contact o u w L sign n ∧
    ∀ d, 0<d → d<u+v → ¬Contact o u w L sign (n+d)

def NearMark (o : Nat → Prop) (q u w L : Nat) :=
  ∃ sign n, q+L≤n ∧ Contact o u w L sign n

variable {o : Nat → Prop} {a b c p q Q u v w L n m : Nat}

theorem Only.existsContact (h : Only o p q u v w) : ∃ L, 0<L ∧ L≤p ∧ NearMark o q u w L := by
  obtain ⟨i,l,x⟩ := (h.both q (by omega)).2
  obtain ⟨j,r,y⟩ := (h.both (i+1) (by omega)).1
  have take : ∀ k, i<k → Red o u w k → ∃ t, i<t ∧ t≤i+p ∧ Red o u w t := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t z
      by_cases d : k≤i+p
      · exact ⟨k,t,d,z⟩
      have := h.stage.1
      apply ih (k-p) (by omega) (by omega)
      have R := h.stage.per
      unfold Red at *
      rwa [← R (k-p) (by omega),← R (k-p+(u+w)) (by omega),
        show k-p+(u+w)+p=k+(u+w) by omega, Nat.sub_add_cancel (by omega : p≤k)]
  obtain ⟨k,z,d,e⟩ := take j r y
  exact ⟨k-i,by omega,by omega,true,k,by omega,by
    simp only [Contact,ite_true,Nat.sub_sub_self (by omega : i≤k)]
    exact ⟨e,x⟩⟩

theorem contactPer (h : Period o q p) (k : q+L≤n) (sign : Bool) :
    Contact o u w L sign (n+p) ↔ Contact o u w L sign n := by
  have f (i j : Nat) (l : q≤i) : o (i+p+j)=o (i+j) := by
    rw [show i+p+j=i+j+p by omega,h _ (by omega)]
  have z (i : Nat) (t : q≤i) :
      Red o u w (i+p) = Red o u w i ∧ Blue o u w (i+p) = Blue o u w i := by
    unfold Red Blue
    rw [h _ t,f _ _ t,f _ _ t,f _ _ t];exact ⟨rfl,rfl⟩
  unfold Contact
  rw [show n+p-L=n-L+p by omega,(z n (by omega)).1,(z n (by omega)).2,
    (z (n-L) (by omega)).1,(z (n-L) (by omega)).2]

theorem isolate (st : Stage o p q) (pu : 0<u) (hit : p ∣ u+v)
    (i : Isolated o q u v w) : p=u+v := by
  obtain ⟨L,s,n,_,l,x,k⟩ := i
  exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hit)
    (Nat.le_of_not_gt (fun bad => k p st.1 bad ((contactPer st.per l s).mpr x)))

theorem getOnly (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v) (d : ¬p ∣ u+w) (f : ¬p ∣ v+w) :
    Only (loss a b c) p q u v w := by
  obtain ⟨st,t,x,y,z,_⟩ := Ledger.setup h e
  refine ⟨st,?_,by unfold Arrangement at arr;omega,by unfold Arrangement at arr;omega,
    by unfold Arrangement at arr;omega,hit,d,f⟩
  rcases arr with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact t
  · exact t.rot.rot.swap
  · exact t.rot
  exact t.rot.rot

theorem quantitative (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v) (d : ¬p ∣ u+w) (f : ¬p ∣ v+w)
    (lo : 0<L) (hi : L≤a) (near : NearMark (loss a b c) q u w L)
    (budget : L≤m*scale a b c) : u+v≤m*p := by
  obtain ⟨g,rfl,rfl,rfl,sm,st⟩ := setup h e
  have y := getOnly h e arr hit d f
  have := g.hb
  have := g.hc
  have S : Trio g u v w := by unfold Arrangement at arr;constructor <;> (try unfold Dir) <;> omega
  let V : View := ⟨g,L,hi⟩
  obtain ⟨s,n,l,z⟩ := near
  have t : Trap V.diff u v w n := by
    cases s
    · exact ((meeting y l).2.mpr z).1
    exact ((meeting y l).1.mpr z).1
  have K := (gcdSieve h e).1.1
  apply delayBound (g:=V) sm S st.per st.1 hit l t lo _ (Nat.pos_of_dvd_of_pos K st.1) K budget
  intro i v1
  rcases v1 with rfl|rfl|rfl
  · exact Nat.gcd_dvd_left _ _
  · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

end Wedge.Single
