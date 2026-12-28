import Branch

namespace Wedge.Play
variable (w : Play)

def threadA (t : Int) := w.Z t ∧ w.Z (t+w.a+w.b-w.c)

theorem traceStep (s : w.Zone) (t : Int) (lo : w.a ≤ t) (x : w.threadA t) :
    w.threadA (t-w.a-w.c) ∨ w.threadA (t-w.b-w.c) := by
  obtain ⟨T,U⟩ := x
  have := w.ha
  have := w.hb
  have := w.hc
  have g := s
  unfold Zone Narrow at g
  have H := w.backPair s (.inl ⟨rfl,rfl⟩ : w.Mix w.b w.c) lo T U
  have hn := w.nonnegZ H
  have A := w.zBack (i:=t+w.a-w.c) (by omega) (w.zEx U (by omega))
  have B := w.zBack (i:=t+w.b-w.c) (by omega) (w.zEx U (by omega))
  have D := w.zBack (i:=t-w.c) (by omega) (w.zEx T (by omega))
  by_cases e : w.Z (t-w.a-w.c)
  · left
    refine ⟨e,?_⟩
    have u := (B.resolve_left (w.zEx e (by omega))).resolve_left (w.zEx T (by omega))
    rwa [show t-w.a-w.c+w.a+w.b-w.c=t+w.b-w.c-w.c by omega]
  by_cases f : w.Z (t-w.b-w.c)
  · right
    refine ⟨f,?_⟩
    have u := (A.resolve_left (w.zEx T (by omega))).resolve_left (w.zEx f (by omega))
    rwa [show t-w.b-w.c+w.a+w.b-w.c=t+w.a-w.c-w.c by omega]
  rw [show t-w.c-w.a=t-w.a-w.c by omega,show t-w.c-w.b=t-w.b-w.c by omega] at D
  have z := (D.resolve_left e).resolve_left f
  have u := (A.resolve_left (w.zEx T (by omega))).resolve_right (w.zEx z (by omega))

  exfalso
  apply w.noAxis s (t-w.c) _ _ _ z
  · rwa [show t-w.c+w.a-w.b=t+w.a-w.c-w.b by omega]
  · have V := (B.resolve_right (fun r => r.elim (w.zEx T (by omega)) (w.zEx z (by omega))))
    rwa [show t-w.c+w.b-w.a=t+w.b-w.c-w.a by omega]
  · rwa [Int.sub_add_cancel]

theorem origin (s : w.Zone) (t : Int) (x : w.threadA t) :
    ∃ i j : Nat, ∃ r : Int, 0 ≤ r ∧ r < (w.c:Int)-w.b ∧ w.threadA r ∧
      t = r + i*((w.a:Int)+w.c) + j*((w.b:Int)+w.c) := by
  have := w.ha
  have := w.hb
  have := w.hc
  suffices ∀ n : Nat, ∀ v : Int, v < n → w.threadA v →
      ∃ i j : Nat, ∃ r : Int, 0 ≤ r ∧ r < (w.c:Int)-w.b ∧ w.threadA r ∧
      v = r + i*((w.a:Int)+w.c) + j*((w.b:Int)+w.c) from this (t.toNat+1) t (by omega) x
  intro n
  induction n with
  | zero => intro v hv h;have := w.nonnegZ h.1;omega
  | succ n ih =>
    intro v hv h
    by_cases k : v < w.a
    · have u := w.shortZ h.2 (by omega)
      exact ⟨0,0,v,w.nonnegZ h.1,by omega,h,by simp⟩
    rcases w.traceStep s v (by omega) h with l|l
    · obtain ⟨i,j,r,a,b,c,e⟩ := ih _ (by omega) l
      exact ⟨i+1,j,r,a,b,c,by rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul];omega⟩
    · obtain ⟨i,j,r,a,b,c,e⟩ := ih _ (by omega) l
      exact ⟨i,j+1,r,a,b,c,by rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul];omega⟩
def blankA (n : Nat) := ∀ i : Nat, n ≤ i → i < n+w.b+w.c → ¬w.threadA i

theorem emptyA (s : w.Zone) (n : Nat) (a : w.blankA n) :
    ∀ i : Nat, n ≤ i → ¬w.threadA i := by
  have := w.ha
  have := w.hb
  have := w.hc
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro lo h
    by_cases u : i < n+w.b+w.c
    · exact a i lo u h
    rcases w.traceStep s i (by omega) h with e|e
    · apply ih (i-w.a-w.c) (by omega) (by omega)
      rwa [show (↑(i-w.a-w.c):Int)=i-w.a-w.c by omega]
    · apply ih (i-w.b-w.c) (by omega) (by omega)
      rwa [show (↑(i-w.b-w.c):Int)=i-w.b-w.c by omega]

theorem extinction (s : w.Zone) (n : Nat) (a : w.blankA n) :
    Period w.O (n+w.c) (w.a+w.b) := by
  have := w.ha
  have := w.hb
  have := w.hc
  have g := s
  unfold Zone Narrow at g
  have lift (i : Nat) (lo : n ≤ i) (z : w.O i) : w.O (i+(w.a+w.b)) := by
    apply (w.lawO.splitPair i z).mpr
    rintro ⟨_,b⟩
    apply w.emptyA s n a i lo
    unfold threadA Z
    rw [← show (↑(i+(w.a+w.b)-w.c):Int)=i+w.a+w.b-w.c by omega,w.tag,w.tag]
    exact ⟨z,b⟩
  intro i lo
  apply propext
  refine ⟨?_,lift i (by omega)⟩
  intro z
  apply Classical.byContradiction
  intro h
  have B (d : Nat) (hd : d ≤ w.c) (u : w.O (i-d)) :
      w.O (i+(w.a+w.b)-d) := by
    rw [show i+(w.a+w.b)-d=i-d+(w.a+w.b) by omega]
    exact lift _ (by omega) u
  apply ((w.lawO _).mpr _) z
  rcases (w.lawO _).mp h with k|k|k
  · exact .inl ⟨by omega,B _ (by omega) k.2⟩
  · exact .inr (.inl ⟨by omega,B _ (by omega) k.2⟩)
  · exact .inr (.inr ⟨by omega,B _ (by omega) k.2⟩)

theorem earlyBranch (s : w.Zone) {p q Q : Nat} (e : Exact w.a w.b w.c p q Q) :
    (p ∣ w.a+w.b ↔ ∃ n, w.blankA n) ∧
    (∀ n, w.blankA n → p ∣ w.a+w.b ∧ q ≤ n+w.c) ∧
    (p ∣ w.a+w.b → ∀ n, q ≤ n → w.blankA n) := by
  have := w.ha
  have := w.hb
  have := w.hc
  have g := s
  unfold Zone Narrow at g
  have f := fun n (a : w.blankA n) => ((e.2 _ _ (by omega : 0 < w.a+w.b)).1).mp
    (w.extinction s n a)
  have u (d : p ∣ w.a+w.b) (n : Nat) (h : q ≤ n) : w.blankA n := by
    have per : Period w.O q (w.a+w.b) := ((e.2 q _ (by omega : 0 < w.a+w.b)).1).mpr
      ⟨d,Nat.le_refl _⟩
    rintro i lo _ ⟨a,b⟩
    unfold Z at a b
    rw [w.tag] at a
    have z := w.zEx b (j:=↑(i+(w.a+w.b))) (by omega)
    unfold Z at z
    rw [w.tag] at z
    apply z
    exact (Iff.of_eq (per _ (by omega))).mpr a
  exact ⟨⟨fun d => ⟨q,u d q (Nat.le_refl _)⟩,fun ⟨n,a⟩ => (f n a).1⟩,f,u⟩

end Wedge.Play
