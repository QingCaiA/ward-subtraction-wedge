import WalkMargin
namespace Wedge.Walk
open Road Single
variable {p d k E F L T N R n a b c q Q S j m : Nat}

def Check (d L E F : Nat) := ∃ N R, N≤d ∧ 0<R ∧ R<N ∧ d ∣ span E F N R ∧
  ∀ n t, n≤N → N*t<n*R → n*R<N*(t+1) →
    Margin d L (span E F n t) ∧ Margin d L (span E F n (t+1))

theorem enlarge (f : Frequency p L E F) (le : T≤L)
    (h : p ∣ d) (y : 0<d) : Frequency d T E F := by
  obtain ⟨k,e⟩ := h
  have hk : 0<k := by
    by_cases x : k=0
    · rw [x,Nat.mul_zero] at e;omega
    omega
  obtain ⟨N,R,l,r,g,w,z⟩ := f
  have h : p ∣ d := ⟨_,e⟩
  refine ⟨k*N,k*R,by rw [e,Nat.mul_comm p];exact Nat.mul_le_mul_left k l,
    Nat.mul_pos hk r,Nat.mul_lt_mul_of_pos_left g hk,?_,?_⟩
  · rw [e,Nat.mul_comm p,span,← Nat.mul_sub,Nat.mul_assoc,Nat.mul_assoc k (N-R),← Nat.left_distrib]
    exact Nat.mul_dvd_mul_left _ w
  intro n t u v
  rw [Nat.mul_assoc, Nat.mul_left_comm n k] at u
  rw [Nat.mul_assoc k N, Nat.mul_left_comm n k] at v
  obtain ⟨b1,b2⟩ := z n t (Nat.lt_of_mul_lt_mul_left u) (Nat.lt_of_mul_lt_mul_left v)
  exact ⟨marginUp b1 le h y,marginUp b2 le h y⟩

theorem finite (f : Frequency d L E F) : Check d L E F := by
  obtain ⟨N,R,h,k,l,p,v⟩ := f
  exact ⟨N,R,h,k,l,p,fun n t _ => v n t⟩

def OrderSum (a b c S E F : Nat) :=
  (S=a+b ∧ E=a+c ∧ F=b+c) ∨ (S=a+c ∧ E=a+b ∧ F=b+c) ∨
  (S=b+c ∧ E=a+b ∧ F=a+c)

theorem exactSlope (h : region a b c) (e : Exact a b c p q Q) (o : Once a b c p S)
    (v : OrderSum a b c S E F) (eq : S=m*p) :
    Frequency p (m*scale a b c) E F := by
  have := h.1
  have := h.2.1
  rcases o with ⟨rfl,t,u,r⟩|⟨rfl,t,u,r⟩|⟨rfl,t,u,r⟩
  · obtain ⟨g,rfl,rfl,rfl,y⟩ := toSolo h e (.inl ⟨rfl,rfl,rfl⟩) t u r eq
    rw [show E=g.a+g.c by unfold OrderSum at v;omega,show F=g.b+g.c by unfold OrderSum at v;omega]
    exact density y
  · obtain ⟨g,rfl,rfl,rfl,y⟩ := toSolo h e (.inr (.inl ⟨rfl,rfl,rfl⟩)) t u (by rwa [Nat.add_comm]) eq
    rw [show E=g.a+g.b by unfold OrderSum at v;omega,show F=g.c+g.b by unfold OrderSum at v;omega]
    exact density y
  obtain ⟨g,rfl,rfl,rfl,y⟩ := toSolo h e (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))) t
    (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) eq
  rw [show E=g.b+g.a by unfold OrderSum at v;omega,show F=g.c+g.a by unfold OrderSum at v;omega]
  exact density y

theorem divisorTest (h : region a b c) (e : Exact a b c p q Q) (o : Once a b c p S)
    (v : OrderSum a b c S E F) (div : j ∣ S/p) (lo : 0<j) :
    Check (S/j) (j*scale a b c) E F := by
  have eq := (Nat.div_mul_cancel o.div).symm
  have a1 : 0<S := by have := h.1;have := h.2.1;unfold Once at o;omega
  have m0 : 0<S/p := Nat.div_pos (Nat.le_of_dvd a1 o.div) e.1
  have jm := Nat.le_of_dvd m0 div
  obtain ⟨k,y⟩ := div
  have v1 : 0<k := by
    by_cases w : k=0
    · rw [w,Nat.mul_zero] at y;omega
    omega
  have x : S/j=k*p := by
    calc
      S/j = (S/p*p)/j := congrArg (· / j) eq
      _ = k*p := by rw [y,Nat.mul_assoc,Nat.mul_div_cancel_left _ lo]
  rw [x]
  exact finite (enlarge (exactSlope h e o v eq) (Nat.mul_le_mul_right _ jm)
    (Nat.dvd_mul_left _ _) (Nat.mul_pos v1 e.1))

end Wedge.Walk
