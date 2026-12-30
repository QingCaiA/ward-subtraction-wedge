import NamedFamily
namespace Wedge.Stretch.StripB

def data : Seed := ⟨26,55,67,122,912,938,0x1c71c638e38e30c71c718638e38e31c71c718e38e38c31c71c618e38e38c71c71c638e30e30c71c718638e39e318718718e38c38c31cf1ce18c38c78c61c61c638e70e70c63c638630e31e318738738e31c31c318f18e18c39c79c618e18e18c70c70c63ce3ce30c700700638638031e71ff18038038031c01c018ff8ff8c01c000000e00e0007fc7ffe00000000070000003ffffff,0xe38e38c31c71c618e38e38c71c71c638e38e30c71c718638e38e31c71c718e38c38c31c71c618e38e78c61c61c638e30e30c73c738630e31e318718718e39c39c318f18e18c38c78c61ce1ce38c70c70c63c638630e71e718638638631c31c318f38f38c31c01c018e18e00c79c7fc600e00e00c70070063fe3fe300700000038038001ff1fff8000000001c000000ffffffc000000,0x1040000082000004100000008000000410000020800001040000002000000100008009200000010000000840048040000000480000004200200210002000000000121001001080000004000800008008048400000020000001040240242000000100003008001201f9000000081800004000fc0fc0000000000000720007e07ff000000000380000003fffff80000000000000⟩
def first : Riser := ⟨42,103,9,19,23⟩
def second : Riser := ⟨42,103,9,19,23⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem checks : data.valid=true ∧ first.check data=true ∧ second.check data=true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem localSign : data.soloTest 55 67 26 993=true := by
  decide +kernel

theorem family (x y : Nat) (px : 0<x) :
    Classified (26*x+9*y) (55*x+19*y) (67*x+23*y)
      (122*x+42*y) (912*x+314*y) (938*x+323*y) := by
  have h : region (26*x+9*y) (55*x+19*y) (67*x+23*y) := by
    apply zoneTest (k:=2) <;> omega
  have bs := data.certify checks.1
  have e := expand bs checks.2.1 checks.2.2 px y 0
  have arr : Arrangement (26*x+9*y) (55*x+19*y) (67*x+23*y) (55*x+19*y) (67*x+23*y) (26*x+9*y) := by
    unfold Arrangement;omega
  have eq : (122*x+42*y)=(55*x+19*y)+(67*x+23*y) := by omega
  have moves : Along data (resize data first second x y 0) 55 67 26 (55*x+19*y) (67*x+23*y) (26*x+9*y) :=
    ⟨e.B,e.C,e.A⟩
  exact named h (lifted bs e h arr eq moves (.inr localSign)) (by omega)

end Wedge.Stretch.StripB
