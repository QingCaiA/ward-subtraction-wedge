import EvenWidth
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

variable {S : Nat}

theorem oddLower (h : region a b c) (ex : Exact a b c p q Q)
    (odd : AllOdd a b c) (v : Once a b c p S) (e : S=j*p) (jp : 1<j) :
    4*j≤Half.allowance a b c S := by
  have core {u v w : Nat} (o : Ordered a b c u v w)
      (x : p ∣ u+v) (y : ¬p ∣ u+w) (z : ¬p ∣ v+w) (l : u+v=j*p) :
      4*j≤Half.allowance a b c (u+v) := by
    have odd1 : AllOdd u v w := by unfold AllOdd at *;unfold Ordered at o;omega
    obtain ⟨r,t,K,pr,_,_,_,_,_,b,g,_⟩ := forced h ex o x y z l (Nat.dvd_refl _) jp 0
    have pos : 0<count r t K := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ pr)
    have e := Nat.le_of_dvd pos (g odd1).2.2.2
    have := Nat.mul_le_mul_right j e
    omega
  rcases v with ⟨rfl,x,y,z⟩|⟨rfl,x,y,z⟩|⟨rfl,x,y,z⟩
  · exact core (.inl ⟨rfl,rfl,rfl⟩) x y z e
  · exact core (.inr (.inl ⟨rfl,rfl,rfl⟩)) x y (by rwa [Nat.add_comm]) e
  exact core (.inr (.inr ⟨rfl,rfl,rfl⟩)) x (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) e

theorem oddExact (h : region a b c) (ex : Exact a b c p q Q)
    (odd : AllOdd a b c) (v : Once a b c p S) (slim : Half.allowance a b c S<8) : p=S := by
  obtain ⟨j,e⟩ := v.div
  rw [Nat.mul_comm] at e
  have jp : 0<j := by
    by_cases z : j=0
    · rw [z,Nat.zero_mul] at e
      have := h.1;have := h.2.1;unfold Once at v;omega
    omega
  have : j=1 := by
    by_cases t : 1<j
    · have := oddLower h ex odd v e t;omega
    omega
  rw [this,Nat.one_mul] at e
  exact e.symm

theorem oddOuter (h : region a b c) (ex : Exact a b c p q Q)
    (odd : AllOdd a b c) (v : Once a b c p S) (edge : S=a+b ∨ S=b+c)
    (slim : narrowRoom a b c≤3) : p=S := by
  apply oddExact h ex odd v
  have z : S≠a+c := by have := h.1;have := h.2.1;omega
  rw [Half.allowance,ite_eq_right z]
  omega
end Wedge.Circuit
