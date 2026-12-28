import ExitTest
namespace Wedge.Lift
open Necklace

variable {a b c u v w p q Q s L : Nat}

def BlockedB (o : Nat → Prop) (a b c n : Nat) :=
  jump o n ∧ jump o (n+b) ∧ jump o (n+b+b) ∧ ¬jump o (n+b+a) ∧
    ¬jump o (n+b+c) ∧ ¬jump o (n+b+b+c)

theorem windowUniform (h : region a b c) (r : Order a b c u v w)
    (s L : Nat) (wide : a+c≤L) :
    let o := loss a b c
    let Y := Slice o u v w s L
    Mesh 3 Y ∧ (u=a → Mesh 2 Y) ∧
    (b+c≤L → ¬Mesh 2 Y → ∃ n, n+b<s ∧ s≤n+b+a ∧ BlockedB o a b c n) := by
  intro o Y
  obtain ⟨_,_,ha,hb,hc,_⟩ := Ledger.setup h (allInputs a b c h).1
  let g : Play := ⟨a,b,c,ha,hb,hc⟩
  have zone : g.Zone := by
    have x := (encode a b c h).zone.1
    obtain ⟨h1,h2,h3⟩ := recovered a b c h
    let t := (encode a b c h).play
    change (t.c<3*t.a ∧ 2*(t.c-t.b)<t.a) ∧ 2*t.a<t.b at x
    have k : t.a=a ∧ t.b=b ∧ t.c=c := ⟨h1,h2,h3⟩
    rwa [k.1,k.2.1,k.2.2] at x
  have z : Mesh (if u=a then 2 else 3) Y := Merge.allWindows (p:=g) r zone wide s
  refine ⟨?_,?_,?_⟩
  · intro i j x y l
    obtain ⟨k,h1,h2,h3,h4⟩ := z i j x y l
    exact ⟨k,h1,h2,h3,by split at h4 <;> omega⟩
  · intro eq
    rwa [ite_eq_left eq] at z
  intro size no
  apply Classical.byContradiction
  intro none
  apply no
  unfold Y
  cases s with
  | zero => exact Merge.atRoot _ _ _ _ _ (by omega)
  | succ T =>
    apply Merge.localTwo (p:=g) r zone size
    intro n l up j1 j2 j3 bd
    apply Classical.byContradiction
    intro fail
    exact none ⟨n,Nat.lt_succ_of_le l,up,j1,j2,j3,
      fun z1 => bd ⟨a,.inl rfl,Ne.symm (Nat.ne_of_lt hb),z1⟩,
      fun z2 => bd ⟨c,.inr (.inr rfl),Nat.ne_of_lt hc,z2⟩,fail⟩

theorem windowsF (h : region a b c) (r : Order a b c u v w) (s : Nat) :
    let o := loss a b c
    let Y := Slice o u v w s (u+w)
    Mesh 3 Y ∧ (u=a → Mesh 2 Y) ∧
    (¬Mesh 2 Y → ∃ n, n+b<s ∧ s≤n+b+a ∧ BlockedB o a b c n) := by
  intro o Y
  obtain ⟨_,_,_,hb,hc,_⟩ := Ledger.setup h (allInputs a b c h).1
  have wide : a+c≤u+w := by unfold Order at r;omega
  obtain ⟨m,n,g⟩ := windowUniform h r s _ wide
  refine ⟨m,n,?_⟩
  intro no
  have ne : u≠a := fun eq => no (n eq)
  exact g (by unfold Order at r;omega) no

theorem periodByWindow (h : region a b c) (e : Exact a b c p q Q) (r : Order a b c u v w)
    (A : p ∣ u+v) (B : p ∣ u+w) (C : ¬p ∣ v+w) : p=D u v w := by
  have b1 := makePair r h e A B
  have z := b1.inside (by omega : q<q+1) (by omega : max u w≤u+w)
    (windowsF h r (q+1)).1
  exact z.period b1 (Ledger.setup h e).1 A B C

end Wedge.Lift
