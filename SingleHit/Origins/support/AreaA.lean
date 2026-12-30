import NamedFamily
namespace Wedge.Stretch.AreaA

def data : Seed := ⟨38,81,96,119,1116,1154,0x7e00fc03f807f00fe01fc03f807e00fc01f807f00fe01fc03f807f00fc01f803f00fe01fc03f807f00fe01f003f007e03fc03f807f00fe01fc03e007c00fc07f80ff00fe01fc03f807c00f801f00ff01fe03fc03f807f00f801f003e01fc03fc07f80ff00fe01f003e007c03f807c00ff01fe0ffc03e007c00f807f00f801f003fc1ff83fc00f801f003e01f003e007c03ff07fe0ff003e0000000007c00f800000ffc1fffffc0000000000001f0000000003fffffffff,0x601fc03f807f00fe01f803f007e01fc03f807f00fe01fc03f007e00fc03f807f00fe01fc03f807c00fc01f80ff00fe01fc03f807f00f801f003f01fe03fc03f807f00fe01f003e007c03fc07f80ff00fe01fc03e007c00f807f00ff01fe03fc03f807c00f801f00fe01f003fc07f83ff00f801f003e01fc03e007c00ff07fe0ff003e007c00f807c00f801f00ffc1ff83fc00f8000000001f003e000003ff07fffff00000000000007c000000000fffffffffc000000000,0x18003000400080010006000c0018003000600080010002000c00180030006000c0010002000400380030006000c001800000040008007000e000c001800300000000001000e001c0038003000600000000000001c0038007000e000c000000000000030007000e001c00f8000000000000060000001c003801f00380000000000c00000000007003e007c00e00000000000000001f0000000f801ffff80000000000003e00000000003fffffffe00000000000000000000⟩
def first : Riser := ⟨47,114,15,32,38⟩
def second : Riser := ⟨16,62,5,11,13⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem checks : data.valid=true ∧ first.check data=true ∧ second.check data=true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem localSign : data.lockTest 38 81 96 1196=true := by
  decide +kernel

theorem family (x y z : Nat) (px : 0<x) :
    Classified (38*x+15*y+5*z) (81*x+32*y+11*z) (96*x+38*y+13*z)
      (119*x+47*y+16*z) (1116*x+441*y+150*z) (1154*x+456*y+155*z) := by
  have h : region (38*x+15*y+5*z) (81*x+32*y+11*z) (96*x+38*y+13*z) := by
    apply zoneTest (k:=2) <;> omega
  have bs := data.certify checks.1
  have e := expand bs checks.2.1 checks.2.2 px y z
  have arr : Arrangement (38*x+15*y+5*z) (81*x+32*y+11*z) (96*x+38*y+13*z) (38*x+15*y+5*z) (81*x+32*y+11*z) (96*x+38*y+13*z) := by
    unfold Arrangement;omega
  have eq : (119*x+47*y+16*z)=(38*x+15*y+5*z)+(81*x+32*y+11*z) := by omega
  have moves : Along data (resize data first second x y z) 38 81 96 (38*x+15*y+5*z) (81*x+32*y+11*z) (96*x+38*y+13*z) :=
    ⟨e.A,e.B,e.C⟩
  exact named h (lifted bs e h arr eq moves (.inl localSign)) (by omega)

end Wedge.Stretch.AreaA
