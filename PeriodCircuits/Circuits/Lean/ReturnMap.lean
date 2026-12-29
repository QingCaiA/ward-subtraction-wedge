import JointRule
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

noncomputable def color (o : Nat → Prop) (u w i : Nat) := bit (Red o u w i)

open Classical in
noncomputable def forward (o : Nat → Prop) (u v w i : Nat) :=
  if Blue o u w (i+(u+w)) then i+(u+w) else i+(v+w)
theorem forward_ok (s : Only o p q u v w) (b : q≤i) (x : Dot o u w i) :
    q≤forward o u v w i ∧ Dot o u w (forward o u v w i) ∧
    forward o u v w i=i+(if color o u w (forward o u v w i)=0 then u+w else v+w) := by
  unfold forward
  split
  next y =>
    rw [color,bit,ite_eq_right (fun k => unique s k y),ite_eq_left rfl]
    exact ⟨by omega,.inr y,rfl⟩
  next y =>
    have a := (move s b x).resolve_left y
    rw [color,bit,ite_eq_left a,ite_eq_right (by decide : (1:Nat)≠0)]
    exact ⟨by omega,.inl a,rfl⟩

theorem sync (s : Only o p q u v w) (dv : p ∣ d)
    (l : q≤i) (k : q≤j) (eq : i%d=j%d) :
    color o u w i=color o u w j ∧ forward o u v w i%d=forward o u v w j%d := by
  have eq1 : i%p=j%p := by rw [← Nat.mod_mod_of_dvd i dv,← Nat.mod_mod_of_dvd j dv,eq]
  constructor
  · unfold color
    rw [propext (same s l k eq1).1]
  unfold forward
  rw [propext (same s (by omega : q≤i+(u+w)) (by omega) (plusMod (u+w) eq1)).2]
  split <;> exact plusMod _ eq

theorem cancelAdd {x : Nat} (h : (i+x)%d=(j+x)%d) : i%d=j%d := by
  by_cases b : d=0
  · simp only [b,Nat.mod_zero] at *
    omega
  apply cancelPhase (t:=x) (Nat.mod_lt _ (by omega : 0<d)) (Nat.mod_lt _ (by omega : 0<d))
  rwa [Nat.add_mod_mod,Nat.add_mod_mod,Nat.add_comm x i,Nat.add_comm x j]

theorem injective (s : Only o p q u v w) (dv : p ∣ d)
    (l : q≤i) (k : q≤j) (x : Dot o u w i) (y : Dot o u w j)
    (eq : forward o u v w i%d=forward o u v w j%d) : i%d=j%d := by
  obtain ⟨a,_,b⟩ := forward_ok s l x
  obtain ⟨c,_,e⟩ := forward_ok s k y
  rw [(sync s dv a c eq).1] at b
  rw [e,b] at eq
  exact cancelAdd eq

def Trail (o : Nat → Prop) (q u v w : Nat) (f : Nat → Nat) :=
  ∀ i, q≤f i ∧ Dot o u w (f i) ∧ f (i+1)=forward o u v w (f i)

theorem startTrail (s : Only o p q u v w) (l : q≤i) (x : Dot o u w i) :
    ∃ f, f 0=i ∧ Trail o q u v w f := by
  let f : Nat → Nat := Nat.rec i (fun _ => forward o u v w)
  refine ⟨f,rfl,?_⟩
  intro n
  induction n with
  | zero => exact ⟨l,x,rfl⟩
  | succ n ih =>
    have h := forward_ok s ih.1 ih.2.1
    exact ⟨h.1,h.2.1,rfl⟩

theorem repeatAt (s : Only o p q u v w) (dv : p ∣ d) (a : Trail o q u v w f)
    (h : f (i+n)%d=f i%d) : ∀ j, f (j+n)%d=f j%d := by
  have b : f (0+n)%d=f 0%d := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Nat.add_right_comm i 1 n,(a (i+n)).2.2,(a i).2.2] at h
      exact ih (injective s dv (a _).1 (a _).1 (a _).2.1 (a _).2.1 h)
  intro j
  induction j with
  | zero => exact b
  | succ j ih =>
    rw [Nat.add_right_comm j 1 n,(a (j+n)).2.2,(a j).2.2]
    exact (sync s dv (a _).1 (a _).1 ih).2

theorem loopFrom (s : Only o p q u v w) (a : Trail o q u v w f) :
    ∃ N z, Loop o p q u v w N f z := by
  obtain ⟨i,j,lt,hi,eq⟩ : ∃ i j, i<j ∧ j≤p ∧ f j%p=f i%p := by
    apply Classical.byContradiction
    intro bad
    have := cap (p+1) p (fun i => f i%p) (fun _ _ => Nat.mod_lt _ s.stage.1)
      (by
        intro i j l k e
        rcases Nat.lt_trichotomy i j with z|z|z
        · exact False.elim (bad ⟨i,j,z,by omega,e.symm⟩)
        · exact z
        exact False.elim (bad ⟨j,i,z,by omega,e⟩))
    omega
  have ph := repeatAt (n:=j-i) (i:=i) s (Nat.dvd_refl p) a (by rwa [Nat.add_sub_of_le (by omega)])
  refine ⟨j-i,fun k => color o u w (f k),by omega,by omega,fun k _ =>
    (sync s (Nat.dvd_refl p) (a _).1 (a _).1 (ph k)).1,ph,fun k => (a k).1,?_,?_⟩
  · intro k
    rcases (a k).2.1 with r|b
    · exact .inr ⟨by simp [color,bit,r],r⟩
    exact .inl ⟨by rw [color,bit,ite_eq_right (fun z => unique s z b)],b⟩
  intro k
  rw [(a k).2.2]
  exact (forward_ok s (a k).1 (a k).2.1).2.2
end Wedge.Circuit

