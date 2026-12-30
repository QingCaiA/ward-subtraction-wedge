import CrossCopies
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

variable {b0 : Play} {P V : Nat → Prop}
theorem Many.weaken (g : Many d h P) (a : ∀ i, P i → V i) : Many d h V := by
  obtain ⟨f,x,y⟩ := g
  exact ⟨f,fun i l => a _ (x i l),y⟩

theorem bound (s : SoloCase b0 p q u v w m) (L : Nat) (le : L≤b0.a)
    (e : Many (u+v) h (Encounter b0.O q u w L)) : h≤L := by
  let view : View := ⟨b0,L,le⟩
  let T := q+L
  have per : Period view.diff (T+1) (u+v) := (lagPeriod s.only.per L).later (by unfold T;omega)
  obtain ⟨A,h1,h2⟩ := e
  by_cases y : h=0
  · omega
  let g (i : Nat) := A i+(u+v)+L
  have ok (i : Nat) (l : i<h) : T<g i ∧ Trap view.diff u v w (g i) ∧ g i%1=g 0%1 := by
    have e := h1 i l
    have a : q≤A i := by rcases e with z|z <;> exact z.1
    have r1 := s.only.pu
    have t : T<g i := by unfold g T;omega
    have k : q+L≤g i := by unfold T at t;omega
    have f := encounter s.only s.only.hit e 1
    rw [Nat.one_mul] at f
    refine ⟨t,?_,by omega⟩
    rcases f with ⟨_,x1,y1⟩|⟨_,x1,y1⟩
    · exact ((meeting s.only k).2.mpr ⟨y1,by unfold g;rw [Nat.add_sub_cancel];exact x1⟩).1
    exact ((meeting s.only k).1.mpr ⟨y1,by unfold g;rw [Nat.add_sub_cancel];exact x1⟩).1
  have z := ok 0 (by omega)
  exact boundTrap (K:=1) s.narrow s.trio per z.1 z.2.1 (fun _ _ => Nat.one_dvd _) (by decide)
    g ok (fun i j a b x => h2 i j a b (cancelAdd (cancelAdd x))) (by simp [view])

theorem bothWays (s : SoloCase b0 p q u v w m) (dv : p ∣ d)
    (dp : 0<d) (fact : u+v=j*d) (e : Many d h (Encounter b0.O q u w l)) :
    Margin d (min b0.a (h*j)) l := by
  have aux (x : Nat) (a : Many d h (Encounter b0.O q u w x)) : min b0.a (h*j)≤x := by
    by_cases b : x≤b0.a
    · have r := a.up dp j (fun _ i g => encounter s.only dv g i)
      rw [← fact] at r
      have := bound s x b r
      omega
    omega
  have f := aux (l%d) (e.weaken (fun _ y => encounterBase s.only dv y))
  have g := aux (d-l%d) (e.map (l%d) (fun _ y => encounterRev s.only dv dp y))
  have := Nat.mod_lt l dp
  exact ⟨f,by omega⟩

theorem margins (s : SoloCase b0 p q u v w m) (c : Census b0.O p q u v w d r t)
    (e : Turns u v w d r t K) (fact : u+v=j*d)
    (lo : (r+t)*h<n*r) (hi : n*r<(r+t)*(h+1)) :
    let C := min b0.a (count r t K*j)
    Margin d C (span (u+w) (v+w) n h) ∧ Margin d C (span (u+w) (v+w) n (h+1)) := by
  obtain ⟨rt,tr⟩ := crossings s.only c e lo hi
  exact ⟨bothWays s c.div (c.pos s.only).2.2 fact (rt.weaken (fun _ y => Or.inl y)),
    bothWays s c.div (c.pos s.only).2.2 fact (tr.weaken (fun _ y => Or.inr y))⟩

theorem redEnd (s : Only o p q u v w) (e : RT o q u w (u+w) i) :
    Tip o v u w q i := by
  obtain ⟨l,r,b⟩ := e
  refine ⟨l,⟨r.1,redLink s r⟩,?_⟩
  intro a
  have x : Red o u w (i+(v+w)) := ⟨a.1,fun k => (s.tri.swap.along a.1).mp k a.2⟩
  have y := conserve s l
  have k : ¬Blue o u w i := fun e => unique s r e
  unfold red blue at y
  simp only [bit,ite_eq_left r,ite_eq_left b,ite_eq_left x,ite_eq_right k] at y
  omega

theorem blueEnd (s : Only o p q u v w) (e : TR o q u w (v+w) i) :
    Tip o u v w q (i+u) := by
  obtain ⟨l,⟨b,x⟩,r,t⟩ := e
  apply redEnd s.swap
  refine ⟨by omega,⟨b,?_⟩,?_,?_⟩
  · rwa [show i+u+(v+w)=i+w+(u+v) by omega,s.per _ (by omega)]
  · rwa [show i+u+(v+w)+v=i+(v+w)+(u+v) by omega,s.per _ (by omega)]
  rwa [show i+u+(v+w)+w=i+(v+w)+(u+w) by omega]

theorem raiseTip (s : Only o p q u v w) (dv : p ∣ d) (dp : 0<d)
    (f : u+v=j*d) (a : Many d h (Tip o u v w q)) (N : Nat) :
    ∃ g, Family o u v w q N (h*j) g := by
  have per : Period o q d := (s.stage.2 _ _ dp).mpr ⟨dv,by omega⟩
  have y := a.up dp j (fun _ l g => tipShift (per.mul l) g)
  rw [← f] at y
  obtain ⟨g,x,b⟩ := y
  refine ⟨fun i => g i+N*d,fun i l => ⟨?_,tipShift (per.mul N) (x i l)⟩,
    fun i k l t h => b _ _ l t (cancelAdd h)⟩
  have := Nat.le_mul_of_pos_right N dp
  dsimp only
  omega

theorem tips (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (e : Turns u v w d r t K) (fact : u+v=j*d) (N : Nat) :
    (∃ g, Family o u v w q N (count r t K*j) g) ∧
    (∃ g, Family o v u w q N (count r t K*j) g) := by
  obtain ⟨a,b,h⟩ := c.pos s
  obtain ⟨rt,tr⟩ := crossings (n:=1) (h:=0) s c e (by simp [a]) (by simp [b])
  simp only [span,Nat.zero_mul,Nat.sub_zero,Nat.one_mul,Nat.zero_add,Nat.sub_self,Nat.add_zero] at rt tr
  exact ⟨raiseTip s c.div h fact (tr.map u (fun _ y => blueEnd s y)) N,
    raiseTip s.swap c.div h (by rwa [Nat.add_comm]) (rt.weaken (fun _ y => redEnd s y)) N⟩

end Wedge.Circuit
