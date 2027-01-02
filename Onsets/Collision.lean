import Traces
namespace Wedge.Play
variable (w : Play)

def crash (t d e f : Int) : Prop :=
  w.Z t ∧ w.Z (t+d+e-f) ∧ w.Z (t+d+f-e)

theorem crashHole (s : w.Zone) {d e f : Int} (n : Nat) (t : Int) (eq : t+d=n)
    (m : (d=w.a ∧ e=w.b ∧ f=w.c) ∨ (d=w.c ∧ e=w.a ∧ f=w.b))
    (x : w.crash t d e f) : w.J n := by
  have h : ¬w.Rect t d e f := by
    rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact (w.noRect s.1 t).1
    · exact (w.noRect s.1 t).2
  obtain ⟨T,U,V⟩ := x
  have a := w.zEx T (j:=n) (by omega)
  have b : ¬w.Z (↑n+d) := fun z => h ⟨T,U,V,by rwa [show t+2*d=↑n+d by omega]⟩
  have c := w.zEx U (j:=↑n+e) (by omega)
  have l := w.zEx V (j:=↑n+f) (by omega)
  have K (j : Nat) (u : ¬w.Z (↑n+j)) : ¬w.O (n+j) := by
    unfold Z at u
    rw [← Int.natCast_add,w.tag] at u
    exact u
  unfold Z at a
  rw [w.tag] at a
  rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨a,K _ b,K _ c,K _ l⟩
  · exact ⟨a,K _ c,K _ l,K _ b⟩

theorem noCrash {p q : Nat} (s : w.Zone) (k : 0 < p) (o : Period w.O q p)
    (t : Nat) (lo : q ≤ t) :
    ¬ w.crash t w.a w.b w.c ∧ ¬ w.crash t w.c w.a w.b := by
  exact ⟨fun h => w.future k o (t+w.a) (by omega)
      (w.crashHole s _ _ (by omega) (.inl ⟨rfl,rfl,rfl⟩) h),
    fun h => w.future k o (t+w.c) (by omega)
      (w.crashHole s _ _ (by omega) (.inr ⟨rfl,rfl,rfl⟩) h)⟩

end Wedge.Play
