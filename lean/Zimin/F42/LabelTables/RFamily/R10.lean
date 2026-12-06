import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R10Part00
import Zimin.F42.LabelTables.RFamily.R10Part01
import Zimin.F42.LabelTables.RFamily.R10Part02
import Zimin.F42.LabelTables.RFamily.R10Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R10
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri10.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 536444422) (l := (TTree.node 519211722 (TTree.node 508099330 (TTree.node 502076744 Tri10.s00 Tri10.s01) (TTree.node 513071562 Tri10.s02 Tri10.s03)) (TTree.node 534723210 (TTree.node 527513218 Tri10.s04 Tri10.s05) (TTree.node 536346702 Tri10.s06 Tri10.s07)))) (r := (TTree.node 551958154 (TTree.node 543902415 (TTree.node 537162885 Tri10.s08 Tri10.s09) (TTree.node 549470473 Tri10.s10 Tri10.s11)) (TTree.node 560409611 (TTree.node 556382473 Tri10.s12 Tri10.s13) (TTree.node 565817474 Tri10.s14 Tri10.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 519211722) (l := (TTree.node 508099330 (TTree.node 502076744 Tri10.s00 Tri10.s01) (TTree.node 513071562 Tri10.s02 Tri10.s03))) (r := (TTree.node 534723210 (TTree.node 527513218 Tri10.s04 Tri10.s05) (TTree.node 536346702 Tri10.s06 Tri10.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 508099330) (l := (TTree.node 502076744 Tri10.s00 Tri10.s01)) (r := (TTree.node 513071562 Tri10.s02 Tri10.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 502076744) (l := Tri10.s00) (r := Tri10.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 513071562) (l := Tri10.s02) (r := Tri10.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 534723210) (l := (TTree.node 527513218 Tri10.s04 Tri10.s05)) (r := (TTree.node 536346702 Tri10.s06 Tri10.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 527513218) (l := Tri10.s04) (r := Tri10.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 536346702) (l := Tri10.s06) (r := Tri10.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 551958154) (l := (TTree.node 543902415 (TTree.node 537162885 Tri10.s08 Tri10.s09) (TTree.node 549470473 Tri10.s10 Tri10.s11))) (r := (TTree.node 560409611 (TTree.node 556382473 Tri10.s12 Tri10.s13) (TTree.node 565817474 Tri10.s14 Tri10.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 543902415) (l := (TTree.node 537162885 Tri10.s08 Tri10.s09)) (r := (TTree.node 549470473 Tri10.s10 Tri10.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 537162885) (l := Tri10.s08) (r := Tri10.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 549470473) (l := Tri10.s10) (r := Tri10.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 560409611) (l := (TTree.node 556382473 Tri10.s12 Tri10.s13)) (r := (TTree.node 565817474 Tri10.s14 Tri10.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 556382473) (l := Tri10.s12) (r := Tri10.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 565817474) (l := Tri10.s14) (r := Tri10.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R10
