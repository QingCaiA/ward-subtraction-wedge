import WheelLaw
namespace Wedge.Wheel
variable {f : Wheel} {j i l t n p q Q : Nat}

def New (f : Wheel) (j i : Nat) := f.D (j+1) i ∧ ¬f.D j i
def Finish (f : Wheel) (j i : Nat) :=
  f.New j i ∧ (∀ t, f.New j t → t≤i) ∧ (∀ t, ¬f.New (j+1) t)

theorem noAfter (f : Wheel) (j : Nat) (k : ∀ i, ¬f.New j i)
    (l : Nat) (h : j≤l) (i : Nat) : f.D l i ↔ f.D j i := by
  induction h generalizing i with
  | refl => rfl
  | @step l h ih =>
    have r : f.D (l+1) i ↔ f.D (j+1) i := by rw [Dstep,Dstep,ih,ih]
    exact r.trans ⟨fun y => Classical.byContradiction (fun z => k i ⟨y,z⟩),next⟩

theorem stops (f : Wheel) : ∃ j, j≤f.a ∧ ∀ i, ¬f.New j i := by
  classical
  apply Classical.byContradiction
  intro k
  have h (j : Nat) : ∃ i, j≤f.a → f.New j i := by
    by_cases u : j≤f.a
    · have y : ∃ i, f.New j i := Classical.byContradiction
        (fun a => k ⟨j,u,fun i z => a ⟨i,z⟩⟩)
      obtain ⟨i,r⟩ := y
      exact ⟨i,fun _ => r⟩
    exact ⟨0,fun b => False.elim (u b)⟩
  let T (j : Nat) := Classical.choose (h j)
  have N (j : Nat) (l : j<f.a+1) : f.New j (T j) := Classical.choose_spec (h j) (by omega)
  have ne (i j : Nat) (x : i<j) (b : j<f.a+1) (e : T i=T j) : False := by
    have y := (N i (by omega)).1
    rw [e] at y
    exact (N j b).2 (more y x)
  have z := Lift.Merge.cap (f.a+1) f.a T (fun i l => small (N i l).1)
    (fun i j a b e => by rcases Nat.lt_trichotomy i j with r|r|r
                         · exact False.elim (ne i j r b e)
                         · exact r
                         exact False.elim (ne j i r a e.symm))
  omega

theorem biggest {P : Nat → Prop} (n : Nat) (h : ∃ i, i≤n ∧ P i) :
    ∃ i, i≤n ∧ P i ∧ ∀ j, j≤n → P j → j≤i := by
  induction n with
  | zero => exact ⟨0,by omega,by obtain ⟨i,t,z⟩ := h; rwa [show i=0 by omega] at z,by intros;omega⟩
  | succ n ih =>
    by_cases k : P (n+1)
    · exact ⟨_,Nat.le_refl _,k,fun _ l _ => l⟩
    obtain ⟨i,l,s⟩ := h
    have a : i≤n := by by_cases r : i=n+1;exact False.elim (k (r ▸ s));omega
    obtain ⟨m,b,u,v⟩ := ih ⟨_,a,s⟩
    refine ⟨m,by omega,u,fun j d w => v j ?_ w⟩
    by_cases y : j=n+1
    · exact False.elim (k (y ▸ w))
    omega

theorem finish (f : Wheel) : ∃ j i, j<f.a ∧ f.Finish j i := by
  have := f.geo
  have t : f.New 0 (f.a-f.W) := ⟨seed (by omega) (by omega),fun a => a⟩
  obtain ⟨n,l,k⟩ := f.stops
  have u : ∀ r i, f.New r i → r<n := by
    intro r i a
    by_cases s : n≤r
    · exact False.elim (a.2 ((f.noAfter n k r s i).mpr ((f.noAfter n k (r+1) (by omega) i).mp a.1)))
    omega
  obtain ⟨j,_,⟨i,d⟩,top⟩ := biggest (P:=fun r => ∃ v, f.New r v) f.a ⟨0,by omega,_,t⟩
  obtain ⟨m,_,b,last⟩ := biggest (P:=f.New j) f.a ⟨i,Nat.le_of_lt (small d.1),d⟩
  have := u j i d
  refine ⟨j,m,by omega,b,fun r y => last _ (Nat.le_of_lt (small y.1)) y,?_⟩
  intro r a
  have := top (j+1) (by omega) ⟨_,a⟩
  omega

theorem Finish.fixed (z : f.Finish j t) (h : j<l) (i : Nat) : f.D l i ↔ f.D (j+1) i :=
  f.noAfter _ z.2.2 l h i

theorem Finish.flat (z : f.Finish j t) (h : j≤l) (a : j<l ∨ t<i) :
    f.D (l+1) i ↔ f.D l i := by
  by_cases b : j<l
  · exact (z.fixed (by omega) _).trans (z.fixed b _).symm
  have e : l=j := by omega
  subst l
  exact ⟨fun v => Classical.byContradiction (fun w => by have := z.2.1 i ⟨v,w⟩;omega),next⟩

theorem steady (g : f.Clear) (z : f.Finish j t) (h : j≤l) (r : i<f.H)
    (a : j<l ∨ f.c+t<i) : f.O ((l+1)*f.H+i) = f.O (l*f.H+i) := by
  have := f.geo
  have w := rowLaw g (l+1)
  have v := rowLaw g l
  apply propext
  by_cases b : i<f.a
  · have a1 := w.left i b
    rw [z.flat h (by omega),← v.left i b] at a1
    grind only
  by_cases d : i<2*f.a
  · rw [show i=f.a+(i-f.a) by omega,← Nat.add_assoc,← Nat.add_assoc (l*f.H),
      w.mid _ (by omega),v.mid _ (by omega),M,M,z.flat h (by omega)]
  by_cases k : i<f.c
  · rw [show i=2*f.a+(i-2*f.a) by omega,← Nat.add_assoc,← Nat.add_assoc (l*f.H),
      w.rim _ (by omega),v.rim _ (by omega),Rim,Rim,M,M,z.flat h (by omega)]
  rw [show i=f.c+(i-f.c) by omega,← Nat.add_assoc,← Nat.add_assoc (l*f.H),
    w.right _ (by omega),v.right _ (by omega),z.flat h (by omega)]

theorem sharp (g : f.Clear) (z : f.Finish j t) :
    Stretch.Sharp f.O (j*f.H+f.c+t+1) f.H := by
  have := f.geo
  have := small z.1.1
  refine ⟨?_,by omega,?_⟩
  · intro n h
    let m := n/f.H
    let i := n%f.H
    have hi : i<f.H := Nat.mod_lt _ (by omega)
    have e : m*f.H+i=n := Nat.div_add_mod' _ _
    have l : j≤m := (Nat.le_div_iff_mul_le (by omega : 0<f.H)).mpr (by omega)
    have k : j<m ∨ f.c+t<i := by
      by_cases u : j=m
      · rw [u] at h;omega
      omega
    rw [show n+f.H=(m+1)*f.H+i by rw [Nat.succ_mul];omega,← e]
    exact steady g z l hi k
  rw [Nat.add_sub_cancel,show j*f.H+f.c+t+f.H=(j+1)*f.H+f.c+t by rw [Nat.succ_mul];omega]
  exact fun e => z.1.2 (((rowLaw g j).right _ (by omega)).mp
    (e ▸ ((rowLaw g (j+1)).right _ (by omega)).mpr z.1.1))

theorem chosen (g : f.Clear) (z : f.Finish j t) (e : Exact f.a f.b f.c p q Q) :
    p ∣ f.H ∧ q=j*f.H+f.c+t+1 := by
  have := f.geo
  obtain ⟨per,_,last⟩ := sharp g z
  obtain ⟨d,l⟩ := ((e.2 _ _ (by omega : 0<f.H)).1).mp per
  refine ⟨d,?_⟩
  by_cases a : q<j*f.H+f.c+t+1
  · exact False.elim (last (((e.2 (j*f.H+f.c+t) f.H (by omega)).1).mpr
      ⟨d,by omega⟩ _ (Nat.le_refl _)))
  omega

end Wedge.Wheel
