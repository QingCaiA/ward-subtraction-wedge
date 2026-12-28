import AreaA
import AreaH
import AreaB
import StripA
import StripH
import StripB
import AreaH2
namespace Wedge.Stretch

theorem concrete :
    (∀ (x y z : Nat), 0<x →
    Classified (38*x+15*y+5*z) (81*x+32*y+11*z) (96*x+38*y+13*z)
      (119*x+47*y+16*z) (1116*x+441*y+150*z) (1154*x+456*y+155*z)) ∧
    (∀ (x y z : Nat), 0<x →
    Classified (35*x+12*y+9*z) (73*x+25*y+19*z) (88*x+30*y+23*z)
      (123*x+42*y+32*z) (581*x+199*y+151*z) (689*x+236*y+179*z)) ∧
    (∀ (x y z : Nat), 0<x →
    Classified (29*x+13*y+7*z) (62*x+28*y+15*z) (71*x+32*y+17*z)
      (133*x+60*y+32*z) (469*x+211*y+113*z) (498*x+224*y+120*z)) ∧
    (∀ (x y : Nat), 0<x →
    Classified (23*x+10*y) (48*x+21*y) (55*x+24*y)
      (71*x+31*y) (452*x+197*y) (475*x+207*y)) ∧
    (∀ (x y : Nat), 0<x →
    Classified (35*x+13*y) (72*x+27*y) (88*x+33*y)
      (123*x+46*y) (1396*x+522*y) (1431*x+535*y)) ∧
    (∀ (x y : Nat), 0<x →
    Classified (26*x+9*y) (55*x+19*y) (67*x+23*y)
      (122*x+42*y) (912*x+314*y) (938*x+323*y)) ∧
    (∀ (x y z : Nat), 0<x →
    Classified (35*x+11*y+8*z) (73*x+23*y+17*z) (86*x+27*y+20*z)
      (121*x+38*y+28*z) (1011*x+318*y+234*z) (1081*x+340*y+250*z)) := by
  exact ⟨AreaA.family,
    AreaH.family,
    AreaB.family,
    StripA.family,
    StripH.family,
    StripB.family,
    AreaH2.family⟩

end Wedge.Stretch
