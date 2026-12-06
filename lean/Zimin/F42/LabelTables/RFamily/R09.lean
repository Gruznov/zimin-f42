import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R09Part00
import Zimin.F42.LabelTables.RFamily.R09Part01
import Zimin.F42.LabelTables.RFamily.R09Part02
import Zimin.F42.LabelTables.RFamily.R09Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R09
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri09.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 469977740) (l := (TTree.node 441977099 (TTree.node 435779718 (TTree.node 435620814 Tri09.s00 Tri09.s01) (TTree.node 435885581 Tri09.s02 Tri09.s03)) (TTree.node 456325826 (TTree.node 448991878 Tri09.s04 Tri09.s05) (TTree.node 462863629 Tri09.s06 Tri09.s07)))) (r := (TTree.node 482392002 (TTree.node 482131781 (TTree.node 476453704 Tri09.s08 Tri09.s09) (TTree.node 482223494 Tri09.s10 Tri09.s11)) (TTree.node 487925003 (TTree.node 484394443 Tri09.s12 Tri09.s13) (TTree.node 492364548 Tri09.s14 Tri09.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 441977099) (l := (TTree.node 435779718 (TTree.node 435620814 Tri09.s00 Tri09.s01) (TTree.node 435885581 Tri09.s02 Tri09.s03))) (r := (TTree.node 456325826 (TTree.node 448991878 Tri09.s04 Tri09.s05) (TTree.node 462863629 Tri09.s06 Tri09.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 435779718) (l := (TTree.node 435620814 Tri09.s00 Tri09.s01)) (r := (TTree.node 435885581 Tri09.s02 Tri09.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 435620814) (l := Tri09.s00) (r := Tri09.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 435885581) (l := Tri09.s02) (r := Tri09.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 456325826) (l := (TTree.node 448991878 Tri09.s04 Tri09.s05)) (r := (TTree.node 462863629 Tri09.s06 Tri09.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 448991878) (l := Tri09.s04) (r := Tri09.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 462863629) (l := Tri09.s06) (r := Tri09.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 482392002) (l := (TTree.node 482131781 (TTree.node 476453704 Tri09.s08 Tri09.s09) (TTree.node 482223494 Tri09.s10 Tri09.s11))) (r := (TTree.node 487925003 (TTree.node 484394443 Tri09.s12 Tri09.s13) (TTree.node 492364548 Tri09.s14 Tri09.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 482131781) (l := (TTree.node 476453704 Tri09.s08 Tri09.s09)) (r := (TTree.node 482223494 Tri09.s10 Tri09.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 476453704) (l := Tri09.s08) (r := Tri09.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 482223494) (l := Tri09.s10) (r := Tri09.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 487925003) (l := (TTree.node 484394443 Tri09.s12 Tri09.s13)) (r := (TTree.node 492364548 Tri09.s14 Tri09.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 484394443) (l := Tri09.s12) (r := Tri09.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 492364548) (l := Tri09.s14) (r := Tri09.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R09
