import FanSG

namespace Wedge.Half
open Road Single Stretch
variable {a b c p q Q m d S : Nat}

def Inside (a b c : Nat) :=
  let W := c-b
  let x := b-2*a
  let r := (b-a)%W
  2≤W/r ∧ W%r≤x ∧ 2*x+W%r≤r

def params (h : region a b c) (u : Inside a b c) : Fan where
  x := b-2*a
  r := (b-a)%(c-b)
  s := (c-b)%((b-a)%(c-b))
  h := (c-b)/((b-a)%(c-b))
  k := (b-a)/(c-b)
  px := Nat.sub_pos_of_lt h.1
  sx := u.2.1
  sep := u.2.2
  hh := u.1
  kk := h.2.2.2.1

theorem recover (h : region a b c) (u : Inside a b c) :
    let f := params h u
    f.W=c-b ∧ f.a=a ∧ f.b=b ∧ f.c=c := by
  intro f
  have e : f.W=c-b := Nat.div_add_mod' _ _
  have t : f.k*f.W+f.r=b-a := by rw [e];exact Nat.div_add_mod' _ _
  have x : f.x=b-2*a := rfl
  have g := f.geo
  have := h.1
  have := h.2.1
  omega

theorem table (h : region a b c) (u : Inside a b c) :
    let f := params h u
    Exact a b c f.answerP f.start f.nimStart ∧
    f.answerP=hitGcd a b c f.answerP ∧
    (f.interior → f.answerP=a+c ∧ Once a b c f.answerP (a+c)) ∧
    (¬f.interior → f.answerP ∣ a+b ∧ f.answerP ∣ a+c ∧
      (f.answerP ∣ b+c ↔ f.s=0) ∧ f.nimStart=f.start+a) := by
  intro f
  have z : f.a=a ∧ f.b=b ∧ f.c=c := (recover h u).2
  have r := f.solve.2
  rw [show f.H=a+c by unfold Fan.H;rw [z.1,z.2.2],z.1,z.2.1,z.2.2] at r
  exact r

theorem inputFormula (h : region a b c) (u : Inside a b c) (e : Exact a b c p q Q) :
    p=hitGcd a b c p ∧ (∀ S, Once a b c p S → p=S) := by
  let f := params h u
  have z : f.a=a ∧ f.b=b ∧ f.c=c := (recover h u).2
  have ex : Exact f.a f.b f.c p q Q := by rwa [z.1,z.2.1,z.2.2]
  obtain ⟨_,_,d,_,t⟩ := f.complete ex
  rw [z.1,z.2.1,z.2.2] at d t
  refine ⟨d,?_⟩
  intro S v
  by_cases y : f.interior
  · have k := (f.identify y ex).1
    unfold Fan.H at k
    rw [z.1,z.2.2] at k
    have b1 : p ∣ a+c := by rw [k];exact Nat.dvd_refl _
    rcases v with ⟨_,_,o,_⟩|⟨rfl,_⟩|⟨_,_,_,o⟩
    · contradiction
    · exact k
    contradiction
  obtain ⟨l,r,_⟩ := t y
  rcases v with ⟨_,_,o,_⟩|⟨_,_,o,_⟩|⟨_,_,o,_⟩ <;> contradiction

def sample : Fan := ⟨1,3,1,4,18,by decide,by decide,by decide,by decide,by decide⟩

theorem legalSample :
    Exact 236 473 486 722 78939 79175 ∧ Once 236 473 486 722 722 ∧
    loss 236 473 486 79427 ∧ ¬loss 236 473 486 79788 := by
  have g := sample.solve
  have h : sample.interior := .inr ⟨by decide,by decide⟩
  have x := (sample.marked 110 (by decide) (by decide)).1
  have y := sample.atB 110 (l:=10) (i:=2) (by unfold Fan.cell;decide)
  have z : ¬sample.B (110+10) 2 := fun b => b.2 ⟨by unfold Fan.trim;decide,by decide⟩
  exact ⟨g.2.1,(g.2.2.2.1 h).2,x,mt y.mp z⟩

end Wedge.Half

