import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R05Part00
import Zimin.F42.LabelTables.RFamily.R05Part01
import Zimin.F42.LabelTables.RFamily.R05Part02
import Zimin.F42.LabelTables.RFamily.R05Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R05
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri05.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 195251081) (l := (TTree.node 178788168 (TTree.node 177062980 (TTree.node 176963208 Tri05.s00 Tri05.s01) (TTree.node 177225932 Tri05.s02 Tri05.s03)) (TTree.node 184414405 (TTree.node 182781511 Tri05.s04 Tri05.s05) (TTree.node 188351365 Tri05.s06 Tri05.s07)))) (r := (TTree.node 222595401 (TTree.node 208281217 (TTree.node 198051905 Tri05.s08 Tri05.s09) (TTree.node 215494857 Tri05.s10 Tri05.s11)) (TTree.node 231211020 (TTree.node 229005633 Tri05.s12 Tri05.s13) (TTree.node 231338309 Tri05.s14 Tri05.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 178788168) (l := (TTree.node 177062980 (TTree.node 176963208 Tri05.s00 Tri05.s01) (TTree.node 177225932 Tri05.s02 Tri05.s03))) (r := (TTree.node 184414405 (TTree.node 182781511 Tri05.s04 Tri05.s05) (TTree.node 188351365 Tri05.s06 Tri05.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 177062980) (l := (TTree.node 176963208 Tri05.s00 Tri05.s01)) (r := (TTree.node 177225932 Tri05.s02 Tri05.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 176963208) (l := Tri05.s00) (r := Tri05.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 177225932) (l := Tri05.s02) (r := Tri05.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 184414405) (l := (TTree.node 182781511 Tri05.s04 Tri05.s05)) (r := (TTree.node 188351365 Tri05.s06 Tri05.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 182781511) (l := Tri05.s04) (r := Tri05.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 188351365) (l := Tri05.s06) (r := Tri05.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 222595401) (l := (TTree.node 208281217 (TTree.node 198051905 Tri05.s08 Tri05.s09) (TTree.node 215494857 Tri05.s10 Tri05.s11))) (r := (TTree.node 231211020 (TTree.node 229005633 Tri05.s12 Tri05.s13) (TTree.node 231338309 Tri05.s14 Tri05.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 208281217) (l := (TTree.node 198051905 Tri05.s08 Tri05.s09)) (r := (TTree.node 215494857 Tri05.s10 Tri05.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 198051905) (l := Tri05.s08) (r := Tri05.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 215494857) (l := Tri05.s10) (r := Tri05.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 231211020) (l := (TTree.node 229005633 Tri05.s12 Tri05.s13)) (r := (TTree.node 231338309 Tri05.s14 Tri05.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 229005633) (l := Tri05.s12) (r := Tri05.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 231338309) (l := Tri05.s14) (r := Tri05.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R05
