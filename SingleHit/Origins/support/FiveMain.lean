import BranchCapacity

namespace Wedge.Five
open Single Stretch Lift Lift.Merge.Refine

def CapTest (a b c p : Nat) :=
  (p ∣ a+b → Safe a b c a b c) ∧ (p ∣ a+c → Safe a b c a c b) ∧
  (p ∣ b+c → Safe a b c b c a)

def ShortTriple (a b c q : Nat) :=
  ∃ n, q≤n ∧ loss a b c n ∧ loss a b c (n+(a+b-c)) ∧ loss a b c (n+(b+c-a))

variable {a b c p q Q u v w : Nat}

theorem byTriple (h : region a b c) (e : Exact a b c p q Q)
    (r : ShortTriple a b c q) :
    p=a+c ∧ ¬Multiple a b c p ∧ p=hitGcd a b c p ∧ Exact a b c (a+c) q Q := by
  let g := (encode a b c h).play
  have recov : g.a=a ∧ g.b=b ∧ g.c=c := recovered a b c h
  have ex : Exact g.a g.b g.c p q Q := by rwa [recov.1,recov.2.1,recov.2.2]
  obtain ⟨n,l,m⟩ := r
  have x : g.middle3 n := by
    unfold Play.middle3 Play.O
    rwa [recov.1,recov.2.1,recov.2.2]
  have eq := Play.forcesH (encode a b c h).zone.1 ex l x
  change p=g.a+g.c at eq
  rw [recov.1,recov.2.2] at eq
  have f := named h e (.inr (.inl eq))
  exact ⟨eq,f.2.2.1,f.2.2.2.1,by rwa [← eq]⟩

theorem onSafe (h : region a b c) (e : Exact a b c p q Q)
    (k : Multiple a b c p ∨ CapTest a b c p ∨ ShortTriple a b c q) :
    p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q := by
  suffices r : p=hitGcd a b c p from ⟨r,by rwa [← r]⟩
  by_cases l : Multiple a b c p
  · exact multipleGcd h e l
  rcases k with f|⟨A,H,B⟩|t
  · contradiction
  · unfold Multiple at l
    have d : p=a+b ∨ p=a+c ∨ p=b+c := by
      rcases branchCoverage _ _ _ _ _ _ h e with x|x|x
      · exact .inl (((onBranch h e (.inl ⟨rfl,rfl,rfl⟩) x (fun y => l (.inl ⟨x,y⟩))
          (fun y => l (.inr (.inl ⟨x,y⟩)))).2 (A x)).1)
      · have nb : ¬p ∣ b+c := fun z => l (.inr (.inr ⟨x,z⟩))
        exact .inr (.inl (((onBranch h e (.inr (.inl ⟨rfl,rfl,rfl⟩)) x
          (fun y => l (.inl ⟨y,x⟩)) (by rwa [Nat.add_comm])).2 (H x)).1))
      have na : ¬p ∣ a+b := fun z => l (.inr (.inl ⟨z,x⟩))
      have nh : ¬p ∣ a+c := fun z => l (.inr (.inr ⟨z,x⟩))
      exact .inr (.inr (((onBranch h e (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))) x
        (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm])).2 (B x)).1))
    exact (named h e d).2.2.2.1
  exact (byTriple h e t).2.2.1

theorem onNarrow (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (low : u=a ∨ v=a) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w)
    (k : ∀ m, 1<m → m*scale a b c≤width a b c → ¬m ∣ (u+v)/scale a b c) :
    p=u+v ∧ Exact a b c (u+v) q Q := by
  let m := (u+v)/p
  have lim := shortWidth h e arr hit x y (Nat.div_mul_cancel hit).symm low
  have gp := (gcdSieve h e).1.1
  have t := ratio gp e.1 (by have := (getOnly h e arr hit x y).pu;omega : 0<u+v) hit
    (show u+v≤m*p by unfold m;rw [Nat.div_mul_cancel hit];omega)
    (fun j l d => k _ l (Nat.le_trans (Nat.mul_le_mul_right _ d) lim))
  exact ⟨t,by rwa [← t]⟩

theorem atWindow (h : region a b c) (e : Exact a b c p q Q)
    (r : Order a b c u v w) (s L : Nat) (wide : b+c≤L)
    (bad : ¬Mesh 2 (Slice (loss a b c) u v w s L)) :
    u≠a ∧ Band a b c u s q ∧ ∃ n, n+b<s ∧ s≤n+b+a ∧ BlockedB (loss a b c) a b c n := by
  obtain ⟨_,_,_,hb,_,_⟩ := Ledger.setup h e
  refine ⟨fun eq => bad ((windowUniform h r s L (by omega)).2.1 eq),?_⟩
  let g := (encode a b c h).play
  have t : g.a=a ∧ g.b=b ∧ g.c=c := recovered a b c h
  have z : g.Zone := (encode a b c h).zone.1
  have f := windows (b:=g) (p:=p) (q:=q) (Q:=Q) (u:=u) (v:=v) (w:=w) z
    (by rwa [t.1,t.2.1,t.2.2]) (by rwa [t.1,t.2.1,t.2.2]) s L (by rwa [t.2.1,t.2.2])
    (by unfold Play.O;rwa [t.1,t.2.1,t.2.2])
  unfold Play.O at f
  rwa [t.1,t.2.1,t.2.2] at f

def Answer (a b c p q Q : Nat) :=
  Exact a b c p q Q ∧ (p ∣ a+b ∨ p ∣ a+c ∨ p ∣ b+c) ∧
  (∀ u v w, Arrangement a b c u v w → p ∣ u+v → ¬p ∣ u+w → ¬p ∣ v+w →
    Survives a b c u v w p ((u+v)/p) ∧
    (Safe a b c u v w → p=u+v ∧ Exact a b c (u+v) q Q)) ∧
  (ShortTriple a b c q → p=a+c ∧ ¬Multiple a b c p ∧ p=hitGcd a b c p ∧ Exact a b c (a+c) q Q) ∧
  (Multiple a b c p ∨ CapTest a b c p ∨ ShortTriple a b c q →
    p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q) ∧
  (∀ u v w, Order a b c u v w → ∀ s L, b+c≤L → ¬Mesh 2 (Slice (loss a b c) u v w s L) →
    u≠a ∧ Band a b c u s q ∧ ∃ n, n+b<s ∧ s≤n+b+a ∧ BlockedB (loss a b c) a b c n) ∧
  (p ∣ a+b → Q=q+a ∧ ∀ n, q+a≤n → nim a b c n≤2)

theorem main (h : region a b c) (e : Exact a b c p q Q) : Answer a b c p q Q :=
  ⟨e,branchCoverage _ _ _ _ _ _ h e,fun _ _ _ => onBranch h e,byTriple h e,onSafe h e,
    fun _ _ _ => atWindow h e,fun d => ⟨(dividesAB _ _ _ _ _ _ h e d).1,
      (dividesAB _ _ _ _ _ _ h e d).2.1⟩⟩

theorem ordinary (a b c : Nat) (h : region a b c) :
    let g := (encode a b c h).play
    Answer a b c g.scanP g.scanO g.scanG :=
  main h (finiteClassification a b c h).1

end Wedge.Five
