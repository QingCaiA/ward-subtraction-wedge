import FiveCheck
open Wedge Wedge.Single Wedge.Five Wedge.Lift Wedge.Lift.Merge Wedge.Lift.Merge.Refine Wedge.Stretch
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000

example (a b c : Nat) (h : region a b c) :
    let g := (encode a b c h).play
    Answer a b c g.scanP g.scanO g.scanG := Wedge.Five.ordinary a b c h

example {o : Nat → Prop} {p q u v w : Nat} (h : Only o p q u v w) (N : Nat) :
    ∃ n, q≤n ∧ N≤n ∧ Red o u w n ∧ Blue o u w (n+(u+w)) := turnAtSum h N

example {o : Nat → Prop} {p q u v w : Nat} (h : Only o p q u v w) :
    let l := (u+w)%p
    0<l ∧ l<p ∧ NearMark o q u w l ∧ NearMark o q u w (p-l) := residualContacts h

example {a b c p q Q u v w m : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) (eq : u+v=m*p) :
    m*scale a b c≤(u+w)%p ∧ (u+w)%p+m*scale a b c≤p ∧
    m*scale a b c≤(v+w)%p ∧ (v+w)%p+m*scale a b c≤p ∧ (u+w)%p≠(v+w)%p ∧
    2*(m*scale a b c)<p ∧ 2*(m*m)*scale a b c<u+v ∧ m*scale a b c≤a ∧
    (u=a ∨ v=a → m*scale a b c≤(c-b)-2*min (b-2*a) ((b-a)%(c-b)-(b-2*a))) :=
  Wedge.Five.sizeChecked h e arr hit x y eq

example {a b c p q Q u v w : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) :
    Survives a b c u v w p ((u+v)/p) ∧
    (Safe a b c u v w → p=u+v ∧ Exact a b c (u+v) q Q) := onBranch h e arr hit x y

example {a b c p q Q u v w : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (low : u=a ∨ v=a) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w)
    (k : ∀ m, 1<m → m*scale a b c≤width a b c → ¬m ∣ (u+v)/scale a b c) :
    p=u+v ∧ Exact a b c (u+v) q Q := onNarrow h e arr low hit x y k

example {a b c p q Q u v w : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (arr : Arrangement a b c u v w) (low : u=a ∨ v=a) (hit : p ∣ u+v)
    (x : ¬p ∣ u+w) (y : ¬p ∣ v+w) (bound : width a b c<2*scale a b c) :
    p=u+v ∧ Exact a b c (u+v) q Q := scaledOne h e arr low hit x y bound

example {a b c p q Q : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (r : ∃ n, q≤n ∧ loss a b c n ∧ loss a b c (n+(a+b-c)) ∧ loss a b c (n+(b+c-a))) :
    p=a+c ∧ ¬Multiple a b c p ∧ p=hitGcd a b c p ∧ Exact a b c (a+c) q Q := byTriple h e r

example {a b c p q Q : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (k : Multiple a b c p ∨ CapTest a b c p ∨ ShortTriple a b c q) :
    p=hitGcd a b c p ∧ Exact a b c (hitGcd a b c p) q Q := onSafe h e k

example {a b c p q Q u v w : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (r : Order a b c u v w) (s L : Nat) (wide : b+c≤L)
    (bad : ¬Mesh 2 (Slice (loss a b c) u v w s L)) :
    u≠a ∧ (∃ j t, t<c-b ∧ a≤j*(c-b)+t+1 ∧ j*(a+c)+t+b<s ∧ s≤j*(a+c)+t+b+a+1 ∧
    (u=b → s+b≤q+a) ∧ (u≠b → s≤j*(a+c)+t+c+1 ∧ s≤q)) ∧
    ∃ n, n+b<s ∧ s≤n+b+a ∧ BlockedB (loss a b c) a b c n := atWindow h e r s L wide bad

example {a b c p q Q u v w : Nat} (h : region a b c) (e : Exact a b c p q Q)
    (r : Order a b c u v w) (s L : Nat) (wide : b+c≤L)
    (cut : s≤(b-a)/(c-b)*(a+c)+b ∨ q<s ∨ (u=b ∧ q+a<s+b)) :
    Mesh 2 (Slice (loss a b c) u v w s L) := clearWindows h e r s L wide cut

#print Wedge.region
#print Wedge.encode
#print Wedge.Exact
#print Wedge.nim
#print Wedge.loss
#print Wedge.Period
#print Wedge.scale
#print Wedge.hitGcd
#print Wedge.selected
#print Wedge.Stretch.Arrangement
#print Wedge.Lift.Order
#print Wedge.Lift.Multiple
#print Wedge.Lift.old
#print Wedge.Lift.jump
#print Wedge.Lift.X
#print Wedge.Lift.Slice
#print Wedge.Lift.Mesh
#print Wedge.Lift.BlockedB
#print Wedge.Lift.Merge.Refine.Band
#print Wedge.Lift.Merge.Refine.Exit2
#print Wedge.Lift.Merge.Refine.Obstacle
#print Wedge.Lift.Merge.Refine.Twin
#print Wedge.Single.Red
#print Wedge.Single.Blue
#print Wedge.Single.NearMark
#print Wedge.Single.Contact
#print Wedge.Single.Only
#print Wedge.Single.Margin
#print Wedge.Single.Survives
#print Wedge.Single.Safe
#print Wedge.Single.width
#print Wedge.Five.ShortTriple
#print Wedge.Five.CapTest
#print Wedge.Five.Answer
#print Wedge.Play.middle3
#print Wedge.Play.middle4
#print Wedge.Param.base
#print Wedge.Param.portal
#print Wedge.Param.notch
#print Wedge.Param.anchor
#print Wedge.Param.seedAt
#print Wedge.Param.slot
#print Wedge.Param.depth
#print Wedge.Play.scanP
#print Wedge.Play.scanO
#print Wedge.Play.scanG
#print Wedge.Five.checked
#print axioms Wedge.Five.checked
#print Wedge.Five.ordinary
#print axioms Wedge.Five.ordinary
#print Wedge.Five.sizeChecked
#print axioms Wedge.Five.sizeChecked
#print Wedge.Five.clearWindows
#print axioms Wedge.Five.clearWindows
#print Wedge.Five.byTriple
#print axioms Wedge.Five.byTriple
#print Wedge.Five.onSafe
#print axioms Wedge.Five.onSafe
#print Wedge.Five.onNarrow
#print axioms Wedge.Five.onNarrow
#print Wedge.Five.scaledOne
#print axioms Wedge.Five.scaledOne
#print Wedge.Single.necessary
#print axioms Wedge.Single.necessary
#print Wedge.Single.shortWidth
#print axioms Wedge.Single.shortWidth
#print Wedge.Single.turnAtSum
#print axioms Wedge.Single.turnAtSum
#print Wedge.Single.residualContacts
#print axioms Wedge.Single.residualContacts
#print Wedge.Play.forcesH
#print axioms Wedge.Play.forcesH
#print Wedge.Param.lateCapacity
#print axioms Wedge.Param.lateCapacity
#print Wedge.Param.cutSource
#print axioms Wedge.Param.cutSource
#print Wedge.Param.notchLinks
#print axioms Wedge.Param.notchLinks
#print Wedge.Lift.Merge.Refine.localize
#print axioms Wedge.Lift.Merge.Refine.localize
#print Wedge.Lift.Merge.Refine.windows
#print axioms Wedge.Lift.Merge.Refine.windows
