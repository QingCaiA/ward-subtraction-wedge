import PrimitiveClock
namespace Wedge.Circuit
open Single Walk Ledger Strands Lift.Merge Road
variable {o : Nat → Prop} {p q u v w d i j k n m N r t l h K H a b c Q : Nat}
  {f z : Nat → Nat}

theorem enum (P : Nat → Prop) (q k : Nat) :
    ∃ e : Nat → Nat, (∀ i, i<total (F P) q k → q≤e i ∧ e i<q+k ∧ P (e i)) ∧
      (∀ i j, i<total (F P) q k → j<total (F P) q k → e i=e j → i=j) ∧
      (∀ n, q≤n → n<q+k → P n → ∃ i, i<total (F P) q k ∧ e i=n) := by
  induction k with
  | zero =>
    simp only [total,Nat.add_zero]
    exact ⟨id,by intros;contradiction,by intros;contradiction,by intros;omega⟩
  | succ k ih =>
    obtain ⟨e,b,g,z⟩ := ih
    rw [add]
    by_cases h : P (q+k)
    · rw [F,bit,ite_eq_left h]
      let c := total (F P) q k
      refine ⟨fun i => if i=c then q+k else e i,?_,?_,?_⟩
      · intro i l
        dsimp only
        split
        · exact ⟨by omega,by omega,h⟩
        obtain ⟨a,d,y⟩ := b i (by unfold c at *;omega)
        exact ⟨a,by omega,y⟩
      · intro i j l r w
        unfold c at *
        dsimp only at w
        split at w <;> split at w
        · omega
        · have := b j (by omega);omega
        · have := b i (by omega);omega
        exact g _ _ (by omega) (by omega) w
      intro n l r x
      by_cases t : n=q+k
      · exact ⟨c,by unfold c;omega,by dsimp only;rw [ite_eq_left rfl,t]⟩
      obtain ⟨i,j,a⟩ := z n l (by omega) x
      exact ⟨i,by omega,by dsimp only;rw [ite_eq_right (show i≠c by unfold c;omega),a]⟩
    rw [F,bit,ite_eq_right h,Nat.add_zero]
    refine ⟨e,fun i l => ⟨(b i l).1,by have := b i l;omega,(b i l).2.2⟩,g,?_⟩
    intro n l r x
    exact z n l (by have : n≠q+k := fun t => h (t ▸ x);omega) x

theorem sumPow {f : Nat → Nat} (a : Period f q p) (k : Nat) :
    total f q (k*p)=k*total f q p := by
  have cut (i j : Nat) : total f q (i+j)=total f q i + total f (q+i) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc,add,ih,add,Nat.add_assoc q,Nat.add_assoc]
  induction k with
  | zero => rw [Nat.zero_mul,Nat.zero_mul];rfl
  | succ k ih => rw [Nat.succ_mul,cut,rotate a,ih,Nat.succ_mul]

theorem number (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (l : q≤m) : total (F (Dot o u w)) m d=r+t := by
  have per : Period (F (Dot o u w)) q p := by
    intro n h
    have x := same s (show q≤n+p by omega) h (Nat.add_mod_right n p)
    unfold F Dot
    rw [propext x.1,propext x.2]
  have y (n : Nat) : (total (F (Dot o u w)) q n:Int) =
      walkSum (fun i => red o u w (q+i)) n - walkSum (fun i => -blue o u w (q+i)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [add,Int.natCast_add,ih,walkAdd,walkAdd]
      have a := @unique o p q u v w (q+n) s
      unfold F Dot red blue bit
      grind -ring only
  have a := y p
  rw [rowRed s (Nat.le_refl q),rowBlue s (Nat.le_refl q)] at a
  obtain ⟨k,_,rfl,rfl,rfl⟩ := c
  rw [show m=q+(m-q) by omega,rotate (per.mul k),sumPow per,← Nat.left_distrib]
  exact congrArg (k*·) (by omega)

def Fleet (o : Nat → Prop) (q u v w d h : Nat) (g : Nat → Nat → Nat) :=
  (∀ i, i<h → Trail o q u v w (g i)) ∧
  (∀ i j n m, i<h → j<h → g i n%d=g j m%d → i=j)

theorem continueSync {g : Nat → Nat} (s : Only o p q u v w) (dv : p ∣ d)
    (a : Trail o q u v w f) (b : Trail o q u v w g) (eq : f n%d=g m%d) (l : Nat) :
    f (n+l)%d=g (m+l)%d := by
  induction l with
  | zero => exact eq
  | succ l ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc m,(a _).2.2,(b _).2.2]
    exact (sync s dv (a _).1 (b _).1 ih).2

theorem fleetExists (s : Only o p q u v w) (c : Census o p q u v w d r t)
    (hp : 0<N) (eq : r+t=h*N)
    (returns : ∀ f, Trail o q u v w f → ∀ j, f (j+N)%d=f j%d) :
    ∃ g, Fleet o q u v w d h g := by
  classical
  obtain ⟨e,b,y,_⟩ := enum (Dot o u w) q d
  rw [number s c (Nat.le_refl _)] at b y
  have dp := (c.pos s).2.2
  have phase (i j : Nat) (l : i<r+t) (k : j<r+t) (a : e i%d=e j%d) : i=j := by
    apply y _ _ l k
    obtain ⟨z,x,_⟩ := b _ l
    obtain ⟨z1,x1,_⟩ := b _ k
    have u1 := cancelPhase (t:=q) (show e i-q<d by omega) (show e j-q<d by omega)
      (by rwa [Nat.add_sub_of_le z,Nat.add_sub_of_le z1])
    omega
  have full (f : Nat → Nat) (a : Trail o q u v w f) (j : Nat) :
      f (j%N)%d=f j%d := by
    have per : Period (fun i => f i%d) 0 N := fun i _ => returns _ a i
    have h1 := per.mul (j/N) (j%N) (by omega)
    rw [Nat.mul_comm (j/N),Nat.mod_add_div] at h1
    exact h1.symm
  suffices ∀ k, k≤h → ∃ g, Fleet o q u v w d k g from this h (by omega)
  intro k l
  induction k with
  | zero => exact ⟨fun _ => id,fun _ e => False.elim (by omega),fun _ _ _ _ e => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨g,B,G⟩ := ih (by omega)
    obtain ⟨n,t0,off⟩ : ∃ n, n<r+t ∧ ∀ i j, i<k → e n%d≠g i j%d := by
      apply Classical.byContradiction
      intro no
      have sel (n : Nat) (lo : n<r+t) : ∃ m, m<k*N ∧ e n%d=g (m/N) (m%N)%d := by
        obtain ⟨i,j,u,w⟩ : ∃ i j, i<k ∧ e n%d=g i j%d := by
          apply Classical.byContradiction
          exact fun bad => no ⟨n,lo,fun i j li v => bad ⟨i,j,li,v⟩⟩
        have lj := Nat.mod_lt j hp
        have ba := Nat.mul_le_mul_right N (show i+1≤k by omega)
        rw [Nat.succ_mul] at ba
        refine ⟨j%N+i*N,by omega,?_⟩
        rw [Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt lj,Nat.zero_add,
          Nat.add_mul_mod_self_right,Nat.mod_mod,full _ (B i u),w]
      let F (n : Nat) := if a : n<r+t then Classical.choose (sel n a) else 0
      have h1 (i : Nat) (l : i<r+t) : F i<k*N ∧ e i%d=g (F i/N) (F i%N)%d := by
        unfold F
        rw [dite_eq_left l]
        exact Classical.choose_spec (sel i l)
      have ba := cap (r+t) (k*N) F (fun i l => (h1 i l).1) (by
        intro i j l k t0
        apply phase _ _ l k
        rw [(h1 _ l).2,(h1 _ k).2,t0])
      have := Nat.mul_lt_mul_of_pos_right (show k<h by omega) hp
      omega
    obtain ⟨z,_,x⟩ := b _ t0
    obtain ⟨f,y1,a⟩ := startTrail s z x
    have gap (i j m : Nat) (li : i<k) (e1 : f j%d=g i m%d) : False := by
      have a1 := continueSync s c.div a (B _ li) e1 (N-j%N)
      have u1 : j+(N-j%N)=(j/N+1)*N := by
        have := Nat.div_add_mod' j N
        have := Nat.mod_lt j hp
        rw [Nat.succ_mul];omega
      rw [u1,← full _ a,Nat.mul_mod_left,y1] at a1
      exact off i _ li a1
    refine ⟨fun i => if i=k then f else g i,?_,?_⟩
    · intro i il
      dsimp only
      split
      · exact a
      exact B i (by omega)
    intro i j n m lo hi e1
    dsimp only at e1
    split at e1 <;> split at e1
    · omega
    · exact False.elim (gap _ _ _ (by omega) e1)
    · exact False.elim (gap _ _ _ (by omega) e1.symm)
    exact G _ _ _ _ (by omega) (by omega) e1

end Wedge.Circuit
