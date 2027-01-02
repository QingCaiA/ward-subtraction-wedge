import NamedFamily
namespace Wedge.Stretch.AreaH

def data : Seed := ⟨35,73,88,123,581,689,0x1e0e0e1c1c3838387070e0e0f1f1e3e3c1c1c3838707070e0e1c1c1e3e3c7c7838387070e0e0e1c1c38383c7c78f8f07070e0e0c1c1c3838707078f8f1f1f0e0e001c003838707000e0f1f1ffe3e001c003800707000e001c1ffe3ffc7c003800000000e001c00003ffc7ffff8000000000001c000000007ffffffff,0x21c1c1c3838707078f8f1f1e0e0e1c1c3838387070e0e0f1f1e3e3c1c1c3838707070e0e1c1c1e3e3c7c783838707060e0e1c1c38383c7c78f8f8707000e001c1c3838007078f8fff1f000e001c003838007000e0fff1ffe3e001c000000007000e00001ffe3ffffc000000000000e000000003ffffffff800000000,0x3030206040c0c000000001000000000606040c081818000000002000000000c0c081810302000000000000000000981810302060600000000000000e000003020607fc0c0000000000e000000000607fc0ff8180000000000000003800000ff81ffff00000000000038000000001fffffffe000000000000000000⟩
def first : Riser := ⟨42,110,12,25,30⟩
def second : Riser := ⟨32,36,9,19,23⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem checks : data.valid=true ∧ first.check data=true ∧ second.check data=true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem localSign : data.lockTest 35 88 73 704=true := by
  decide +kernel

theorem family (x y z : Nat) (px : 0<x) :
    Classified (35*x+12*y+9*z) (73*x+25*y+19*z) (88*x+30*y+23*z)
      (123*x+42*y+32*z) (581*x+199*y+151*z) (689*x+236*y+179*z) := by
  have h : region (35*x+12*y+9*z) (73*x+25*y+19*z) (88*x+30*y+23*z) := by
    apply zoneTest (k:=2) <;> omega
  have bs := data.certify checks.1
  have e := expand bs checks.2.1 checks.2.2 px y z
  have arr : Arrangement (35*x+12*y+9*z) (73*x+25*y+19*z) (88*x+30*y+23*z) (35*x+12*y+9*z) (88*x+30*y+23*z) (73*x+25*y+19*z) := by
    unfold Arrangement;omega
  have eq : (123*x+42*y+32*z)=(35*x+12*y+9*z)+(88*x+30*y+23*z) := by omega
  have moves : Along data (resize data first second x y z) 35 88 73 (35*x+12*y+9*z) (88*x+30*y+23*z) (73*x+25*y+19*z) :=
    ⟨e.A,e.C,e.B⟩
  exact named h (lifted bs e h arr eq moves (.inl localSign)) (by omega)

end Wedge.Stretch.AreaH
