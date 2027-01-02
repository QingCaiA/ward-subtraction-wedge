import WheelArc
namespace Wedge.Wheel
variable {f : Wheel} {j t n p q Q : Nat}

theorem smallAll (g : f.Clear) (s : ¬f.OpenPair) (e : Exact f.a f.b f.c p q Q) :
    p ∣ f.a+f.b ∧ p ∣ f.a+f.c ∧ p ∣ f.b+f.c ∧ p=2*scale f.a f.b f.c ∧
    p=hitGcd f.a f.b f.c p := by
  obtain ⟨j,t,l,z⟩ := f.finish
  have := f.geo
  have H := (chosen g z e).1
  have B := smallPair g s z e
  have P : p ∣ f.P := by rw [show f.P=f.b+f.c-f.H by omega];exact Nat.dvd_sub B H
  have v := Nat.dvd_sub H (Nat.dvd_mul_left_of_dvd P 3)
  have b := Nat.le_of_dvd (by omega : 0<f.H-3*f.P) v
  let N := (f.a+q)*f.H
  have h : q≤N := by
    have := Nat.le_mul_of_pos_right q (by omega : 0<f.H)
    unfold N;rw [Nat.add_mul];omega
  have y : Period f.O q p := ((e.2 q p e.1).1).mpr ⟨Nat.dvd_refl _,by omega⟩
  have alt (i : Nat) (k : i+f.x<f.a) : f.O (N+i) ↔ ¬f.O (N+(i+f.x)) := by
    have a (r : Nat) (u : r<f.a) : ¬f.O (N+r) ↔ f.D f.a r :=
      (((rowLaw g (f.a+q)).left _ u).trans (z.fixed (by omega) _)).trans (z.fixed l _).symm
    have u := a i (by omega)
    have r := a (i+f.x) k
    have m : ¬f.D f.a i → ¬f.D f.a (i+f.x) → False := fun k1 k2 => s ⟨_,k,k1,k2⟩
    have d : f.D f.a i → f.D f.a (i+f.x) → False := fun h => g.apart h
    grind only
  have tail : Period f.O N (2*f.x) := by
    intro m u
    let i := (m-N)%p
    let k := (m-N)/p
    have d : i<p := Nat.mod_lt _ e.1
    have w : k*p+i=m-N := Nat.div_add_mod' _ _
    have eq : f.O (N+(i+f.x+f.x))=f.O (N+i) := by
      have r := alt i (by omega)
      have t := alt (i+f.x) (by omega)
      apply propext
      grind only
    rw [show m+2*f.x=N+(i+f.x+f.x)+k*p by omega,y.mul k _ (by omega),
      show m=N+i+k*p by omega,y.mul k _ (by omega),eq]
  have x := (((e.2 _ _ (by omega : 0<2*f.x)).1).mp tail).1
  have A : p ∣ f.a+f.b := by rw [show f.a+f.b=3*f.P-2*f.x by omega];exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd P 3) x
  obtain ⟨h1,h2⟩ := (gcdSieve f.reg e).2.2.2 A H B
  exact ⟨A,H,B,h1,h2.symm⟩

theorem classify (g : f.Clear) (e : Exact f.a f.b f.c p q Q) :
    p=hitGcd f.a f.b f.c p ∧
    (f.OpenPair → p=f.H ∧ Road.Once f.a f.b f.c p f.H) ∧
    (¬f.OpenPair → p ∣ f.a+f.b ∧ p ∣ f.a+f.c ∧ p ∣ f.b+f.c ∧ p=2*scale f.a f.b f.c) := by
  by_cases h : f.OpenPair
  · have y := big g h e
    have := f.geo
    have d : ¬p ∣ f.a+f.b := fun r => by have := Nat.le_of_dvd (by omega : 0<f.a+f.b) r;omega
    have u : p ∣ f.a+f.c := by rw [y];exact Nat.dvd_refl _
    have v : ¬p ∣ f.b+f.c := by
      intro b
      have := Nat.le_of_dvd (by omega : 0<f.b+f.c-(f.a+f.c)) (Nat.dvd_sub b u)
      omega
    exact ⟨by simp [hitGcd,selected,u,d,v];omega,fun _ =>
      ⟨y,.inr (.inl ⟨rfl,u,d,v⟩)⟩,fun k => False.elim (k h)⟩
  obtain ⟨u,v,b,t,r⟩ := smallAll g h e
  exact ⟨r,fun a => False.elim (h a),fun _ => ⟨u,v,b,t⟩⟩

theorem single (g : f.Clear) (e : Exact f.a f.b f.c p q Q)
    {s : Nat} (v : Road.Once f.a f.b f.c p s) : s=f.H ∧ p=s := by
  obtain ⟨_,_,_,h⟩ := f.finish
  have H : p ∣ f.a+f.c := (chosen g h e).1
  rcases v with ⟨_,_,t,_⟩|⟨rfl,_,k,_⟩|⟨_,_,_,t⟩
  · contradiction
  · exact ⟨rfl,big g (Classical.byContradiction (fun x => k (smallAll g x e).1)) e⟩
  contradiction

end Wedge.Wheel
