import NamedFamily
namespace Wedge.Stretch.AreaB

def data : Seed := ⟨29,62,71,133,469,498,0x70e1e0f07870f8783c183c3e1e0c1e0f0f870f0783c387c3c1e0c1e1f0f060f0787c38783c1e0c3e1e0f060f0f87c30783c1e0c3c1e0f061f0f87c30783c00003c1e0f001f0f87ff0780000003c1e00001f0fffff0000000003c0000001fffffff,0xf0e1f0f07830787c3c183c1e1f0e1e0f07870f8783c183c3e1e0c1e0f0f870f0783c187c3c1e0c1e1f0f860f0783c18783c1e0c3e1f0f860f0780000783c1e003e1f0ffe0f0000000783c00003e1ffffe000000000780000003ffffffe0000000,0x10000080080000002600000003001000008000040040000001300000001800800004000020130000000180000000c00402010000000000000003cc0040201fc000000000007800000403fffc000000000f000000007fffffc000000000000000⟩
def first : Riser := ⟨60,18,13,28,32⟩
def second : Riser := ⟨32,89,7,15,17⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem checks : data.valid=true ∧ first.check data=true ∧ second.check data=true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem localSign : data.lockTest 62 71 29 540=true := by
  decide +kernel

theorem family (x y z : Nat) (px : 0<x) :
    Classified (29*x+13*y+7*z) (62*x+28*y+15*z) (71*x+32*y+17*z)
      (133*x+60*y+32*z) (469*x+211*y+113*z) (498*x+224*y+120*z) := by
  have h : region (29*x+13*y+7*z) (62*x+28*y+15*z) (71*x+32*y+17*z) := by
    apply zoneTest (k:=3) <;> omega
  have bs := data.certify checks.1
  have e := expand bs checks.2.1 checks.2.2 px y z
  have arr : Arrangement (29*x+13*y+7*z) (62*x+28*y+15*z) (71*x+32*y+17*z) (62*x+28*y+15*z) (71*x+32*y+17*z) (29*x+13*y+7*z) := by
    unfold Arrangement;omega
  have eq : (133*x+60*y+32*z)=(62*x+28*y+15*z)+(71*x+32*y+17*z) := by omega
  have moves : Along data (resize data first second x y z) 62 71 29 (62*x+28*y+15*z) (71*x+32*y+17*z) (29*x+13*y+7*z) :=
    ⟨e.B,e.C,e.A⟩
  exact named h (lifted bs e h arr eq moves (.inl localSign)) (by omega)

end Wedge.Stretch.AreaB
