import FanFull
namespace Wedge.Fan
variable (f : Fan)

noncomputable def G := nim f.a f.b f.c
def high (n : Nat) := ¬f.O n ∧ ¬f.O (n-f.a)
def rule (n : Nat) := f.high n → (f.G n=3 ↔ ¬f.O (n-2*f.a))

theorem pair1 (n : Nat) (l : f.a≤n) : f.G n=1 ↔ f.O (n-f.a) := by
  have := f.geo
  have y := pairing (by omega : 0<f.a) (by omega : f.a<f.b) (by omega : f.b<f.c) (n-f.a)
  rw [Nat.sub_add_cancel l] at y
  exact y

theorem rule3 (n : Nat) (l : f.c≤n) (h : f.high n) :
    f.G n=3 ↔ f.G (n-f.a)=2 ∨ f.G (n-f.a)=1 ∧ f.G (n-f.b)=2 := by
  let p := (encode _ _ _ f.domain.1).play
  have a : p.a=f.a ∧ p.b=f.b ∧ p.c=f.c := recovered _ _ _ f.domain.1
  have g : p.S=f.G := by unfold Play.S;rw [a.1,a.2.1,a.2.2];rfl
  have := f.geo
  have k : p.High n := by
    unfold Play.High
    rw [g]
    have t : f.G n≠0 := h.1
    have v := mt (f.pair1 n (by omega)).mp h.2
    omega
  have t := p.color (by omega) k
  rwa [g,a.1,a.2.1] at t

theorem two (n : Nat) (l : f.a+f.b≤n) (h : f.high n)
    (a : f.O (n-2*f.a)) (b : f.O (n-f.b) ∨ f.O (n-f.a-f.b)) :
    f.G n=2 := by
  have := f.geo
  have a1 : f.G (n-f.a)=1 := (f.pair1 _ (by omega)).mpr
    (by rwa [show n-f.a-f.a=n-2*f.a by omega])
  have b1 : f.G (n-f.b)≠2 := by
    rcases b with v|v
    · have : f.G (n-f.b)=0 := v
      omega
    have := (f.pair1 (n-f.b) (by omega)).mpr (by rwa [Nat.sub_right_comm] at v)
    omega
  have v := f.rule3 n (by omega) h
  have g : f.G n≠0 := h.1
  have k := mt (f.pair1 n (by omega)).mp h.2
  have t : f.G n≤3 := (normalSG _ _ _ n).1
  omega

theorem tested (n : Nat) (l : 2*f.a+f.b≤n)
    (h : f.high n)
    (x : (f.O (n-2*f.a) ∧ (f.O (n-f.b) ∨ f.O (n-f.a-f.b))) ∨
      (¬f.O (n-2*f.a) ∧ f.O (n-3*f.a) ∧ f.O (n-f.a-f.b))) :
    f.G n=3 ↔ ¬f.O (n-2*f.a) := by
  have := f.geo
  rcases x with ⟨a,b⟩|⟨a,b,d⟩
  · have := f.two n (by omega) h a b
    exact iff_of_false (by omega) (fun z => z a)
  have z : f.high (n-f.a) := ⟨h.2,by rwa [show n-f.a-f.a=n-2*f.a by omega]⟩
  have y := f.two _ (by omega) z
    (by rwa [show n-f.a-2*f.a=n-3*f.a by omega]) (.inl d)
  exact iff_of_true ((f.rule3 _ (by omega) h).mpr (.inl y)) a

/-- Rows which contain heaps at or beyond the candidate SG start. -/
def late (j : Nat) := f.T≤j ∧ (f.s=0 ∨ f.endRow-1≤j)

variable {f : Fan} {i j l t : Nat}

theorem prevD (a : f.late (j+1)) (h : f.cell l i) (u : f.D (j+1+l) i)
    (k : f.T≤j+l) : f.D (j+l) i := by
  have := f.geo
  have hi := h.1
  unfold D at *
  rw [bandMax k (by omega : i<f.W+f.x)]
  rw [bandMax (by omega : f.T≤j+1+l) (by omega : i<f.W+f.x)] at u
  unfold late at a
  unfold first at *
  grind -ring only

theorem lowPair (a : f.late (j+1)) (h : f.cell l i)
    (u : f.U (j+1+l) i) (b : ¬f.B (j+1+l) i) :
    f.x≤i ∧ f.D (j+l) i ∧ f.D (j+l) (i-f.x) := by
  have := f.geo
  have n : f.trim i ∧ f.T+f.k+2≤j+1+l := Classical.byContradiction (fun y => b ⟨u,y⟩)
  have k := highU u
  have y : f.trim i ∧ f.T+f.k+2≤j+l+1 := by rw [show j+l+1=j+1+l by omega];exact n
  have w : f.D (j+l) (i-f.x) := (shadow k (by rwa [show j+l+1=j+1+l by omega])).mpr y
  unfold trim at n
  exact ⟨k,prevD a h (.inl ((narrowBand (by omega)).mpr (.inl (by omega)))) (by omega),w⟩

theorem smallTail (l : t<f.x) (y : ¬f.V (j+1) t) :
    f.O ((j+1)*f.H+t-f.x) := by
  have := f.geo
  have u : f.x≤t+f.s ∧ f.T+2≤j+1 :=
    by apply Classical.byContradiction; intro b;exact y (.inl ⟨l,by omega⟩)
  have z : f.cell f.k (f.z+t-f.x) := by unfold cell;omega
  rw [Nat.succ_mul,show j*f.H+f.H+t-f.x=j*f.H+f.c+(f.k*f.W+(f.z+t-f.x)) by omega,
    f.atD _ z]
  exact (earlyV l rfl).mpr u

theorem noClip (x : f.trim i) (l : f.T+f.k+2≤j) : f.V j i := by
  have := f.geo
  have v := x
  unfold trim at v
  refine (rimFormula (by omega : f.x≤i)).mpr ⟨.inl (.inr ⟨?_,by omega⟩),fun b => b.2 ⟨x,l⟩⟩
  unfold first;omega

end Wedge.Fan

