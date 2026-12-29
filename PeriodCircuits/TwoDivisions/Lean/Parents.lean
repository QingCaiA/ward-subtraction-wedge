import Results

namespace Wedge.Play
variable (w : Play)

def Face (d e f : Int) : Prop :=
  (d=w.c ∧ e=w.a ∧ f=w.b) ∨ (d=w.b ∧ e=w.a ∧ f=w.c) ∨
  (d=w.a ∧ e=w.b ∧ f=w.c)

def mark (d e f t : Int) : Prop := w.Z t ∧ w.Z (t+e+f-d)
def triple (t : Int) : Prop :=
  w.mark w.c w.a w.b t ∧ w.mark w.b w.a w.c t ∧ w.mark w.a w.b w.c t

def missingBoth (d e f t : Int) : Prop :=
  w.mark d e f t ∧ ¬w.mark d e f (t-d-e) ∧ ¬w.mark d e f (t-d-f)

theorem threeParents {d e f t : Int} (h : w.Face d e f)
    (lo : d ≤ t) (m : w.mark d e f t) :
    w.mark d e f (t-d-e) ∨ w.mark d e f (t-d-f) ∨
    (w.mark d e f (t-2*d) ∧ w.Rect (t-2*d) d e f) := by
  obtain ⟨T,U⟩ := m
  have := w.ha
  have := w.hb
  have := w.hc
  have E {i j : Int} (z : w.Z i)
      (g : i-j=d ∨ i-j=e ∨ i-j=f ∨ j-i=d ∨ j-i=e ∨ j-i=f) : ¬w.Z j :=
    w.zEx z (by unfold Face at h;omega)
  have K {i : Int} (l : 0 ≤ i) (n : ¬w.Z i) :
      w.Z (i-d) ∨ w.Z (i-e) ∨ w.Z (i-f) := by
    have k := w.zBack l n
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> grind only
  have ef : 0 < e ∧ 0 < f := by unfold Face at h;omega
  have A := K (i:=t-d+e) (by omega) (E U (by omega))
  have B := K (i:=t-d+f) (by omega) (E U (by omega))
  have C := K (i:=t-d) (by omega) (E T (by omega))
  by_cases x : w.Z (t-d-e)
  · left
    refine ⟨x,?_⟩
    rw [show t-d-e+e+f-d=t-d+f-d by omega]
    exact B.resolve_right (fun g => g.elim (E x (by omega)) (E T (by omega)))
  right
  by_cases y : w.Z (t-d-f)
  · left
    refine ⟨y,?_⟩
    rw [show t-d-f+e+f-d=t-d+e-d by omega]
    exact A.resolve_right (fun g => g.elim (E T (by omega)) (E y (by omega)))
  right
  have z := C.resolve_right (fun g => g.elim x y)
  rw [show t-d-d=t-2*d by omega] at z
  have nz := w.nonnegZ z
  have D := K (i:=t-2*d+e+f) (by omega) (E U (by omega))
  refine ⟨⟨z,D.resolve_right (fun g => g.elim (E z (by omega)) (E z (by omega)))⟩,
    z,?_,?_,by rwa [Int.sub_add_cancel]⟩
  · rw [show t-2*d+d+e-f=t-d+e-f by omega]
    exact (A.resolve_left (E z (by omega))).resolve_left (E T (by omega))
  · rw [show t-2*d+d+f-e=t-d+f-e by omega]
    exact (B.resolve_left (E z (by omega))).resolve_right (E T (by omega))

theorem tripleOfRect {d e f t : Int} (h : w.Face d e f)
    (m : w.mark d e f t) (R : w.Rect t d e f) : w.triple t := by
  obtain ⟨T,U,V,_⟩ := R
  have L := m.2
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show t+w.c+w.a-w.b=t+w.a+w.c-w.b by omega] at U
    rw [show t+w.c+w.b-w.a=t+w.b+w.c-w.a by omega] at V
    exact ⟨⟨T,L⟩,⟨T,U⟩,⟨T,V⟩⟩
  · rw [show t+w.b+w.a-w.c=t+w.a+w.b-w.c by omega] at U
    exact ⟨⟨T,U⟩,⟨T,L⟩,⟨T,V⟩⟩
  · exact ⟨⟨T,U⟩,⟨T,V⟩,⟨T,L⟩⟩

theorem missingIff {d e f t : Int} (h : w.Face d e f) (lo : d ≤ t) :
    w.missingBoth d e f t ↔ w.triple (t-2*d) ∧ w.Z t := by
  constructor
  · rintro ⟨m,u,v⟩
    obtain ⟨m',r⟩ := ((w.threeParents h lo m).resolve_left u).resolve_left v
    exact ⟨w.tripleOfRect h m' r,m.1⟩
  rintro ⟨⟨X,Y,Z⟩,T⟩
  have M : w.mark d e f (t-2*d) ∧ w.Rect (t-2*d) d e f := by
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · refine ⟨X,X.1,?_,?_,by rwa [Int.sub_add_cancel]⟩
      · rw [show t-2*(w.c:Int)+w.c+w.a-w.b=t-2*(w.c:Int)+w.a+w.c-w.b by omega]
        exact Y.2
      · rw [show t-2*(w.c:Int)+w.c+w.b-w.a=t-2*(w.c:Int)+w.b+w.c-w.a by omega]
        exact Z.2
    · refine ⟨Y,Y.1,?_,Z.2,by rwa [Int.sub_add_cancel]⟩
      rw [show t-2*(w.b:Int)+w.b+w.a-w.c=t-2*(w.b:Int)+w.a+w.b-w.c by omega]
      exact X.2
    · exact ⟨Z,Z.1,X.2,Y.2,by rwa [Int.sub_add_cancel]⟩
  obtain ⟨⟨S,L⟩,_,U,V,_⟩ := M
  have E {i j : Int} (z : w.Z i)
      (g : i-j=d ∨ i-j=e ∨ i-j=f ∨ j-i=d ∨ j-i=e ∨ j-i=f) : ¬w.Z j :=
    w.zEx z (by unfold Face at h;omega)
  refine ⟨⟨T,?_⟩,fun x => E V (by omega) x.1,fun x => E U (by omega) x.1⟩
  have := w.nonnegZ L
  have D : 0 < d := by have := w.ha;have := w.hb;have := w.hc;unfold Face at h;omega
  apply (w.zLaw (by omega)).mpr
  have h₁ := E L (j:=t+e+f-d-d) (by omega)
  have h₂ := E V (j:=t+e+f-d-e) (by omega)
  have h₃ := E U (j:=t+e+f-d-f) (by omega)
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> grind only

end Wedge.Play


