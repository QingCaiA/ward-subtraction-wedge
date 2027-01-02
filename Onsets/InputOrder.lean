import Terminal
namespace Wedge.Lift
open Necklace

def Order (a b c u v w : Nat) :=
  (u=a ∧ v=b ∧ w=c) ∨ (u=b ∧ v=a ∧ w=c) ∨ (u=c ∧ v=a ∧ w=b)

variable {a b c u v w q p Q : Nat}

theorem Order.law (h : Order a b c u v w) (l : region a b c) :
    MoveLaw (loss a b c) u v w := by
  obtain ⟨_,z,_⟩ := Ledger.setup l (allInputs _ _ _ l).1
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact z.law
  · exact z.swap.law
  exact z.rot.rot.law

theorem Order.tri {p l Q : Nat} (h : Order a b c u v w) (r : region a b c)
    (e : Exact a b c p l Q) : Triangle (loss a b c) l u v w := by
  have z := (Ledger.setup r e).2.1
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact z
  · exact z.swap
  exact z.rot.rot

theorem makePair (r : Order a b c u v w) (h : region a b c) (e : Exact a b c p q Q)
    (A : p ∣ u+v) (B : p ∣ u+w) : Pair (loss a b c) q u v w := by
  obtain ⟨st,_,pa,pb,pc,_⟩ := Ledger.setup h e
  have y : 0<u ∧ 0<v ∧ v≤w := by unfold Order at r;omega
  exact ⟨⟨r.law h,y.1,y.2.1,by omega⟩,r.tri h e,
    (st.2 _ _ (by omega)).mpr ⟨A,by omega⟩,(st.2 _ _ (by omega)).mpr ⟨B,by omega⟩,y.2.2⟩

end Wedge.Lift
