import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R17Part00
import Zimin.F42.LabelTables.RFamily.R17Part01
import Zimin.F42.LabelTables.RFamily.R17Part02
import Zimin.F42.LabelTables.RFamily.R17Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R17
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri17.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 888427854) (l := (TTree.node 883718541 (TTree.node 879250186 (TTree.node 878501009 Tri17.s00 Tri17.s01) (TTree.node 883270279 Tri17.s02 Tri17.s03)) (TTree.node 883890885 (TTree.node 883835586 Tri17.s04 Tri17.s05) (TTree.node 885154626 Tri17.s06 Tri17.s07)))) (r := (TTree.node 899592772 (TTree.node 893659208 (TTree.node 891648518 Tri17.s08 Tri17.s09) (TTree.node 897366405 Tri17.s10 Tri17.s11)) (TTree.node 901779016 (TTree.node 900535631 Tri17.s12 Tri17.s13) (TTree.node 905033992 Tri17.s14 Tri17.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 883718541) (l := (TTree.node 879250186 (TTree.node 878501009 Tri17.s00 Tri17.s01) (TTree.node 883270279 Tri17.s02 Tri17.s03))) (r := (TTree.node 883890885 (TTree.node 883835586 Tri17.s04 Tri17.s05) (TTree.node 885154626 Tri17.s06 Tri17.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 879250186) (l := (TTree.node 878501009 Tri17.s00 Tri17.s01)) (r := (TTree.node 883270279 Tri17.s02 Tri17.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 878501009) (l := Tri17.s00) (r := Tri17.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 883270279) (l := Tri17.s02) (r := Tri17.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 883890885) (l := (TTree.node 883835586 Tri17.s04 Tri17.s05)) (r := (TTree.node 885154626 Tri17.s06 Tri17.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 883835586) (l := Tri17.s04) (r := Tri17.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 885154626) (l := Tri17.s06) (r := Tri17.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 899592772) (l := (TTree.node 893659208 (TTree.node 891648518 Tri17.s08 Tri17.s09) (TTree.node 897366405 Tri17.s10 Tri17.s11))) (r := (TTree.node 901779016 (TTree.node 900535631 Tri17.s12 Tri17.s13) (TTree.node 905033992 Tri17.s14 Tri17.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 893659208) (l := (TTree.node 891648518 Tri17.s08 Tri17.s09)) (r := (TTree.node 897366405 Tri17.s10 Tri17.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 891648518) (l := Tri17.s08) (r := Tri17.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 897366405) (l := Tri17.s10) (r := Tri17.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 901779016) (l := (TTree.node 900535631 Tri17.s12 Tri17.s13)) (r := (TTree.node 905033992 Tri17.s14 Tri17.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 900535631) (l := Tri17.s12) (r := Tri17.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 905033992) (l := Tri17.s14) (r := Tri17.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R17
