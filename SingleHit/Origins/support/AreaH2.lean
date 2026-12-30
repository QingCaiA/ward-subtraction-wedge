import NamedFamily
namespace Wedge.Stretch.AreaH2

def data : Seed := ⟨35,73,86,121,1011,1081,0xe00ff07f83fc01e00f007803c01e00f007f83fc1fe00f007803c01e00f007803fc1fe0ff007803c01e00f007803801fe0ff0ff803c01e00f007803801c00ff0ff87fc01e00f007803801c00e00ff87fc3fe00f007803801c00e00f007fc3fe1ff007803801c00e00f007003fe1ff1ff803801c00e00f007003801ff1ff8ff801c00e007007003801c01ff8ffc7fc00e000000003801c00000ffc7ffffe000000000001c000000007ffffffff,0x1fe00f007803c01e00f007803fc1fe0ff007803c01e00f007803c01fe0ff07f803c01e00f007803c01c00ff07f87fc01e00f007803c01c00e007f87fc3fe00f007803c01c00e007007fc3fe1ff007803c01c00e007007803fe1ff0ff803c01c00e007007803801ff0ff8ffc01c00e007007803801c00ff8ffc7fc00e007003803801c00e00ffc7fe3fe007000000001c00e000007fe3fffff000000000000e000000003ffffffff800000000,0x10008004003c01f00f807c0020010008004002001e00f807c03e0010008004002001000e007c03e03f00080040020010000007003e03f01f80040020010000000003803f01f80fc0020010000000000003c01f80fc07e0010000000000002001c00fc07e07f0000000000002000000e007e07f03f00000000020000000007007f03f81f80000000000000038000003f81ffffc0000000000038000000001fffffffe000000000000000000⟩
def first : Riser := ⟨38,119,11,23,27⟩
def second : Riser := ⟨28,62,8,17,20⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem checks : data.valid=true ∧ first.check data=true ∧ second.check data=true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem localSign : data.lockTest 35 86 73 1096=true := by
  decide +kernel

theorem family (x y z : Nat) (px : 0<x) :
    Classified (35*x+11*y+8*z) (73*x+23*y+17*z) (86*x+27*y+20*z)
      (121*x+38*y+28*z) (1011*x+318*y+234*z) (1081*x+340*y+250*z) := by
  have h : region (35*x+11*y+8*z) (73*x+23*y+17*z) (86*x+27*y+20*z) := by
    apply zoneTest (k:=2) <;> omega
  have bs := data.certify checks.1
  have e := expand bs checks.2.1 checks.2.2 px y z
  have arr : Arrangement (35*x+11*y+8*z) (73*x+23*y+17*z) (86*x+27*y+20*z) (35*x+11*y+8*z) (86*x+27*y+20*z) (73*x+23*y+17*z) := by
    unfold Arrangement;omega
  have eq : (121*x+38*y+28*z)=(35*x+11*y+8*z)+(86*x+27*y+20*z) := by omega
  have moves : Along data (resize data first second x y z) 35 86 73 (35*x+11*y+8*z) (86*x+27*y+20*z) (73*x+23*y+17*z) :=
    ⟨e.A,e.C,e.B⟩
  exact named h (lifted bs e h arr eq moves (.inl localSign)) (by omega)

end Wedge.Stretch.AreaH2
