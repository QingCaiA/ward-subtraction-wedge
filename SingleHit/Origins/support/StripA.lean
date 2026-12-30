import NamedFamily
namespace Wedge.Stretch.StripA

def data : Seed := ⟨23,48,55,71,452,475,0x264cd993264cd9b3264c99b3264c99b3664c9933664c993366cc183266cc193267cd983060cd983064cf9f3060c1833060c19f3e7cc1830000c183007cf9ff06000003060001f3fffc0000000c000007fffff,0x993266cd993264cd993264cd9b3264c99b3264c99b3660c1933660c9933e6cc183066cc183267cf983060c1983060cf9f3e60c1800060c1803e7cff83000001830000f9fffe00000006000003fffff800000,0x1020000000200000002040000000400000004080000000c0000001c100000001800000038700000003000000070e1c000000000003001c387f0000000006000070fffc0000000c000001fffff000000000000⟩
def first : Riser := ⟨31,37,10,21,24⟩
def second : Riser := ⟨31,37,10,21,24⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem checks : data.valid=true ∧ first.check data=true ∧ second.check data=true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem localSign : data.soloTest 23 48 55 508=true := by
  decide +kernel

theorem family (x y : Nat) (px : 0<x) :
    Classified (23*x+10*y) (48*x+21*y) (55*x+24*y)
      (71*x+31*y) (452*x+197*y) (475*x+207*y) := by
  have h : region (23*x+10*y) (48*x+21*y) (55*x+24*y) := by
    apply zoneTest (k:=3) <;> omega
  have bs := data.certify checks.1
  have e := expand bs checks.2.1 checks.2.2 px y 0
  have arr : Arrangement (23*x+10*y) (48*x+21*y) (55*x+24*y) (23*x+10*y) (48*x+21*y) (55*x+24*y) := by
    unfold Arrangement;omega
  have eq : (71*x+31*y)=(23*x+10*y)+(48*x+21*y) := by omega
  have moves : Along data (resize data first second x y 0) 23 48 55 (23*x+10*y) (48*x+21*y) (55*x+24*y) :=
    ⟨e.A,e.B,e.C⟩
  exact named h (lifted bs e h arr eq moves (.inr localSign)) (by omega)

end Wedge.Stretch.StripA
