import Origins
namespace Wedge.Lift.Merge

variable {g : View} {o : Nat → Prop} {q p u v w t K m L : Nat}

theorem lagPeriod (h : Period o q p) (L : Nat) : Period (apartAt o L) (q+L) p := by
  intro n l
  unfold apartAt
  rw [h _ (by omega),and_iff_right (by omega : L≤n+p),and_iff_right (by omega : L≤n),
    show n+p-L=n-L+p by omega,h _ (by omega)]

theorem delayBound (sm : g.game.Narrow) (s : Trio g.game u v w)
    (per : Period g.game.O q p) (hp : 0<p) (hit : p ∣ u+v)
    (l : q+g.gap≤t) (x : Trap g.diff u v w t) (pos : 0<g.gap)
    (D : ∀ d, Dir g.game d → K ∣ d) (K0 : 0<K) (kp : K ∣ p)
    (size : g.gap≤m*K) : u+v≤m*p := by
  let Q := q+g.gap-1
  have H : Period g.diff (Q+1) p := by
    rw [show Q+1=q+g.gap by unfold Q;omega];exact lagPeriod per _
  have t0 : Q<t := by unfold Q;omega
  have r : Period g.diff (Q+1) (u+v) := by
    obtain ⟨j,h⟩ := hit
    rw [h,Nat.mul_comm]
    exact H.mul j
  apply Nat.le_of_not_gt
  intro bad
  let f (i : Nat) := t+i*p
  have b (i : Nat) (_ : i<m+1) : Q<f i ∧ Trap g.diff u v w (f i) ∧ (f i)%K=t%K := by
    refine ⟨by unfold f;omega,translateTrap (H.mul i) t0 x,?_⟩
    obtain ⟨j,h⟩ := Nat.dvd_mul_left_of_dvd kp i
    unfold f
    rw [h,Nat.add_mul_mod_self_left]
  have inj (i j : Nat) (a : i<m+1) (c : j<m+1) (e : (f i)%(u+v)=(f j)%(u+v)) : i=j := by
    have a1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p (show i≤m by omega)) bad
    have a2 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p (show j≤m by omega)) bad
    have E := plusMod (u+v-t%(u+v)) e
    have L1 (d : Nat) (l : d<u+v) :
        (t+d+(u+v-t%(u+v)))%(u+v)=d := by
      have := Nat.mod_lt t (show 0<u+v by omega)
      have eq : (t+(u+v-t%(u+v)))%(u+v)=0 := by
        rw [← Nat.mod_add_mod,show t%(u+v)+(u+v-t%(u+v))=u+v by omega,Nat.mod_self]
      rw [Nat.add_right_comm,← Nat.mod_add_mod,eq,Nat.zero_add,Nat.mod_eq_of_lt l]
    rw [show f i=t+i*p by rfl,show f j=t+j*p by rfl,L1 _ a1,L1 _ a2] at E
    exact Nat.eq_of_mul_eq_mul_right hp E
  have := boundTrap sm s r t0 x D K0 f b inj size
  omega

end Wedge.Lift.Merge
