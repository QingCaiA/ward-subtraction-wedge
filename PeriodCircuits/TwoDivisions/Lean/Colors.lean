import Fork
namespace Wedge.Play
variable (w : Play)

theorem forkRule (s : w.Zone) (t : Int) (T : w.Z t)
    (U : w.Z (t+w.a+w.c-w.b)) (M : ¬w.Z (t+w.b-w.a)) :
    w.Z (t+w.b+w.c-w.a) := by
  have := w.hb
  have := w.hc
  have := w.nonnegZ T
  have g := w.noThree s (.inr ⟨rfl,rfl⟩ : w.Mix w.c w.b) _ T U
  have m := w.zBack (by omega) M
  rw [show t+w.b-w.a-w.c=t-(w.a+w.c-w.b) by omega] at m
  have x := m.resolve_right fun e => e.elim (w.zEx T (by omega)) g
  apply (w.zLaw (by omega)).mpr
  refine ⟨w.zEx x (by omega),?_,?_⟩
  · rw [show t+w.b+w.c-w.a-w.b=t+w.c-w.a by omega]
    exact fun r => w.zEx x (by omega) (w.uTwo s _ T U r)
  · rwa [show t+w.b+w.c-w.a-w.c=t+w.b-w.a by omega]

theorem toneA (s : w.Zone) (n : Int) (hn : w.a+w.b ≤ n)
    (a : w.G (n-w.a) = 2) (b : w.G (n-w.b) = 1) (c : w.Z (n-w.c))
    (D : ¬w.Z (n+w.c-w.b)) :
    w.Z (n+w.c-2*w.a) := by
  have := w.hb
  have := w.hc
  have k := w.nonnegZ c
  have t : w.Z (n-w.a-w.b) := by
    rw [show n-w.a-w.b=n-w.b-w.a by omega]
    exact (w.pair _).mp b
  have u := w.zBack (by omega) D
  have j : ¬w.Z (n+w.c-w.b-w.c) := by
    rw [show n+w.c-w.b-w.c=n-w.b by omega]
    unfold Z; omega
  have x := (u.resolve_left (w.zEx t (by omega))).resolve_right j
  have M : ¬w.Z (n-w.a-w.a) := fun e => by have := (w.pair _).mpr e;omega
  rw [show n+w.c-2*w.a=n-w.a-w.b+w.b+w.c-w.a by omega]
  apply w.forkRule s _ t
  · rwa [show n-w.a-w.b+w.a+w.c-w.b=n+w.c-w.b-w.b by omega]
  · rwa [show n-w.a-w.b+w.b-w.a=n-w.a-w.a by omega]

theorem toneB (s : w.Zone) (n : Int) (hn : w.a+w.b ≤ n)
    (a : w.G (n-w.a) = 1) (b : w.G (n-w.b) = 2) (c : w.Z (n-w.c)) :
    w.Z (n+w.c-w.b) := by
  have := w.hb
  have := w.hc
  have k := w.nonnegZ c
  have L : w.Z (n-w.a-w.a) := (w.pair _).mp a
  have V : ¬w.Z (n-w.a-w.b) := by
    rw [show n-w.a-w.b=n-w.b-w.a by omega]
    exact fun e => by have := (w.pair _).mpr e;omega
  have X : ¬w.Z (n-w.b) := by unfold Z;omega
  have B := (w.zBack (by omega) X)
  rw [show n-w.b-w.a=n-w.a-w.b by omega] at B
  have R := (B.resolve_left V).resolve_right (w.zEx c (by omega))
  have D := w.zBack (by omega) V
  have K := (D.resolve_left (w.zEx L (by omega))).resolve_left (w.zEx R (by omega))
  apply (w.zLaw (by omega)).mpr
  refine ⟨?_,w.zEx R (by omega),?_⟩
  case refine_2 => rwa [show n+w.c-w.b-w.c=n-w.b by omega]
  intro z
  apply w.noAxis s (n-w.a-w.b) _ _ _ K
  · rwa [show n-w.a-w.b+w.a-w.b=n-w.b-w.b by omega]
  · rwa [show n-w.a-w.b+w.b-w.a=n-w.a-w.a by omega]
  · rwa [show n-w.a-w.b+w.c=n+w.c-w.b-w.a by omega]

theorem threeMark (s : w.Zone) (n : Int) (hn : w.a+w.b ≤ n) (g : w.G n = 3) :
    w.Z (n+w.c-w.b) ∨ w.Z (n+w.c-2*w.a) := by
  have := w.hb
  have := w.hc
  have k := w.legal (show w.G n ≠ 4 by omega)
  have X := w.spec k
  have := X.2 0
  have := X.2 1
  have := X.2 2
  have := w.pair n
  have I := (w.invariant n).2 g
  by_cases r : w.G (n-w.b) = 0
  · have p : w.G (n-w.a) = 2 := by have := I r;omega
    have t : w.G (n-w.a-w.b) ≠ 0 := by
      rw [show n-w.a-w.b=n-w.b-w.a by omega]
      have := w.pair (n-w.b)
      omega
    have h := ((w.invariant _).1 p t).2
    right
    rw [show n+w.c-2*w.a=n-w.a+w.c-w.a by omega]
    exact (w.pair _).mp h
  have c : w.Z (n-w.c) := by unfold Z;omega
  by_cases b : w.G (n-w.b) = 2
  · exact .inl (w.toneB s _ hn (by omega) b c)
  by_cases z : w.Z (n+w.c-w.b)
  · exact .inl z
  exact .inr (w.toneA s _ hn (by omega) (by omega) c z)

end Wedge.Play
