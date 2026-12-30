import Flux
namespace Wedge.Control
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def read (z n : Nat) := (z >>> (2*n)) % 4
def sample (n : Nat) := read 0x294000a0055000000154000000550affffd40156aaaa0055aaaa80156aaaa0f5005555554015555550055555543d400000055000000154000000aa0afffffc0156aaaa0055aaaabfd56aaaaaaa00555555401555555005555555554000000550000002a8000000000ffffffc0156aaaaff55aaaaaaaaaaaaaaaa00555555401555555555555555554000000aa000000000000000000ffffffffd56aaaaaaaaaaaaaaaaaaaaaaaa0055555555555555555555555555400000000000000000000000000 n
def cyc (n : Nat) := read 0x940940942502501509405425425095095094254250250 (n%90)
def zeroAt (n : Nat) := decide (cyc n = 0)
def valid (n : Nat) := sample n == missing
    (if 53≤n then sample (n-53) else 4) (if 110≤n then sample (n-110) else 4)
    (if 127≤n then sample (n-127) else 4)

theorem prefixCheck : (List.range 777).all valid=true := by decide +kernel

theorem actual (n : Nat) (l : n<777) : nim 53 110 127 n=sample n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have v := List.all_eq_true.mp prefixCheck n (List.mem_range.mpr l)
    unfold valid at v
    have t := eq_of_beq v
    conv => lhs; rw [nim]
    simp only [show 0<53 by decide,show 0<110 by decide,show 0<127 by decide,true_and]
    rw [t]
    congr 1
    all_goals split
    all_goals first | rfl | exact ih _ (by omega) (by omega)

def entries (g : Nat → Nat) (n k r : Nat) :=
    ((List.range k).map (fun i => decide (g (n+10*i)=0))).count true -
    ((List.range r).map (fun i => decide (g (n+10*i)=0 ∧ g (n+10*i+70)=0))).count true
def panel (g : Nat → Nat) := (List.range 10).map (fun i => entries g (540+i) 18 11)

theorem ordinaryPanel : panel (nim 53 110 127) = [7,7,7,6,6,6,7,7,7,7] := by
  have h : panel (nim 53 110 127)=panel sample := by
    unfold panel
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    dsimp only [entries]
    have h1 : (List.range 18).map (fun j => decide (nim 53 110 127 (540+i+10*j)=0)) =
        (List.range 18).map (fun j => decide (sample (540+i+10*j)=0)) := by
      apply List.map_congr_left
      intro j hj
      have := List.mem_range.mp hj
      simp only [actual _ (by omega : 540+i+10*j<777)]
    have h2 : (List.range 11).map (fun j => decide (nim 53 110 127 (540+i+10*j)=0 ∧ nim 53 110 127 (540+i+10*j+70)=0)) =
        (List.range 11).map (fun j => decide (sample (540+i+10*j)=0 ∧ sample (540+i+10*j+70)=0)) := by
      apply List.map_congr_left
      intro j hj
      have := List.mem_range.mp hj
      simp only [actual _ (by omega : 540+i+10*j<777),actual _ (by omega : 540+i+10*j+70<777)]
    rw [h1,h2]
  rw [h]
  decide +kernel

def mexAt (i : Nat) := cyc i == missing (cyc (i+37)) (cyc (i+70)) (cyc (i+53))
def reverseAt (i : Nat) := zeroAt i == (!(zeroAt (i+53) || zeroAt (i+110) || zeroAt (i+127)))
def breaks (d : Nat) := (List.range 90).any (fun i => zeroAt i != zeroAt (i+d))
def red (i : Nat) := zeroAt i && !zeroAt (i+163)
def blue (i : Nat) := zeroAt (i+53) && !zeroAt (i+110)
def win (g : Nat → Nat) (s w : Nat) :=
  ((List.range s).map (fun i => decide (g (540+i)=0))).count true -
  ((List.range w).map (fun i => decide (g (540+i)=0 ∧ g (540+i+(s-w))=0))).count true

theorem counter :
    (List.range 90).all mexAt=true ∧ (List.range 90).all reverseAt=true ∧
    (List.range 89).all (fun j => breaks (j+1))=true ∧
    (List.range 90).filter red=[50,61] ∧
    (List.range 90).filter blue=[4,10,16,21,27,33,38,44,55,72,83,89] ∧
    ((List.range 90).filter zeroAt).length=38 ∧
    panel cyc=[8,8,8,6,6,8,8,8,8,8] ∧
    win cyc 163 127=66 ∧ win cyc 180 110=76 ∧ win cyc 237 53=93 ∧
    win sample 163 127=52 ∧ win sample 180 110=67 ∧ win sample 237 53=83 ∧
    cyc 2=1 ∧ sample 2=0 := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem invalidSeed : cyc 2 ≠ nim 53 110 127 2 := by
  rw [actual 2 (by decide)]
  decide +kernel

#print axioms Wedge.Control.actual
#print axioms Wedge.Control.ordinaryPanel
#print axioms Wedge.Control.counter
#print axioms Wedge.Control.invalidSeed
end Wedge.Control

