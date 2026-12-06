import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R18Part00
import Zimin.F42.LabelTables.RFamily.R18Part01
import Zimin.F42.LabelTables.RFamily.R18Part02
import Zimin.F42.LabelTables.RFamily.R18Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R18
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ w25))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ (w12 ++ w13))) ++ ((((w14 ++ w15) ++ (w16 ++ w17)) ++ (w18 ++ w19)) ++ (((w20 ++ w21) ++ (w22 ++ w23)) ++ (w24 ++ w25)))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri18.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 917702725) (l := (TTree.node 917351491 (TTree.node 912955781 (TTree.node 910849541 Tri18.s00 Tri18.s01) (TTree.node 916630789 Tri18.s02 Tri18.s03)) (TTree.node 917685762 (TTree.node 917512461 Tri18.s04 Tri18.s05) Tri18.s06))) (r := (TTree.node 917865995 (TTree.node 917812105 (TTree.node 917768394 Tri18.s07 Tri18.s08) Tri18.s09) (TTree.node 917976452 (TTree.node 917936969 Tri18.s10 Tri18.s11) Tri18.s12)))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ (w12 ++ w13)))) (ss := ((((w14 ++ w15) ++ (w16 ++ w17)) ++ (w18 ++ w19)) ++ (((w20 ++ w21) ++ (w22 ++ w23)) ++ (w24 ++ w25)))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 917351491) (l := (TTree.node 912955781 (TTree.node 910849541 Tri18.s00 Tri18.s01) (TTree.node 916630789 Tri18.s02 Tri18.s03))) (r := (TTree.node 917685762 (TTree.node 917512461 Tri18.s04 Tri18.s05) Tri18.s06))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ (w12 ++ w13))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 912955781) (l := (TTree.node 910849541 Tri18.s00 Tri18.s01)) (r := (TTree.node 916630789 Tri18.s02 Tri18.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 910849541) (l := Tri18.s00) (r := Tri18.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 916630789) (l := Tri18.s02) (r := Tri18.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 917685762) (l := (TTree.node 917512461 Tri18.s04 Tri18.s05)) (r := Tri18.s06)
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := (w12 ++ w13)) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 917512461) (l := Tri18.s04) (r := Tri18.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) ok06)) (zipAll_node (f := tWit rdict wordAt3) (k := 917865995) (l := (TTree.node 917812105 (TTree.node 917768394 Tri18.s07 Tri18.s08) Tri18.s09)) (r := (TTree.node 917976452 (TTree.node 917936969 Tri18.s10 Tri18.s11) Tri18.s12))
      (rs := (((w14 ++ w15) ++ (w16 ++ w17)) ++ (w18 ++ w19))) (ss := (((w20 ++ w21) ++ (w22 ++ w23)) ++ (w24 ++ w25))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 917812105) (l := (TTree.node 917768394 Tri18.s07 Tri18.s08)) (r := Tri18.s09)
        (rs := ((w14 ++ w15) ++ (w16 ++ w17))) (ss := (w18 ++ w19)) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 917768394) (l := Tri18.s07) (r := Tri18.s08)
          (rs := (w14 ++ w15)) (ss := (w16 ++ w17)) (by decide +kernel)
          ok07 ok08) ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 917976452) (l := (TTree.node 917936969 Tri18.s10 Tri18.s11)) (r := Tri18.s12)
        (rs := ((w20 ++ w21) ++ (w22 ++ w23))) (ss := (w24 ++ w25)) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 917936969) (l := Tri18.s10) (r := Tri18.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11) ok12)))
end Zimin.F42.LabelTables.Wit.R18
