import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R00Part00
import Zimin.F42.LabelTables.RFamily.R00Part01
import Zimin.F42.LabelTables.RFamily.R00Part02
import Zimin.F42.LabelTables.RFamily.R00Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R00
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri00.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 486023) (l := (TTree.node 180871 (TTree.node 60233 (TTree.node 16388 Tri00.s00 Tri00.s01) (TTree.node 133128 Tri00.s02 Tri00.s03)) (TTree.node 290690 (TTree.node 224018 Tri00.s04 Tri00.s05) (TTree.node 356747 Tri00.s06 Tri00.s07)))) (r := (TTree.node 7975111 (TTree.node 2146757 (TTree.node 641347 Tri00.s08 Tri00.s09) (TTree.node 5321934 Tri00.s10 Tri00.s11)) (TTree.node 13831115 (TTree.node 9661263 Tri00.s12 Tri00.s13) (TTree.node 16666115 Tri00.s14 Tri00.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 180871) (l := (TTree.node 60233 (TTree.node 16388 Tri00.s00 Tri00.s01) (TTree.node 133128 Tri00.s02 Tri00.s03))) (r := (TTree.node 290690 (TTree.node 224018 Tri00.s04 Tri00.s05) (TTree.node 356747 Tri00.s06 Tri00.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 60233) (l := (TTree.node 16388 Tri00.s00 Tri00.s01)) (r := (TTree.node 133128 Tri00.s02 Tri00.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 16388) (l := Tri00.s00) (r := Tri00.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 133128) (l := Tri00.s02) (r := Tri00.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 290690) (l := (TTree.node 224018 Tri00.s04 Tri00.s05)) (r := (TTree.node 356747 Tri00.s06 Tri00.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 224018) (l := Tri00.s04) (r := Tri00.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 356747) (l := Tri00.s06) (r := Tri00.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 7975111) (l := (TTree.node 2146757 (TTree.node 641347 Tri00.s08 Tri00.s09) (TTree.node 5321934 Tri00.s10 Tri00.s11))) (r := (TTree.node 13831115 (TTree.node 9661263 Tri00.s12 Tri00.s13) (TTree.node 16666115 Tri00.s14 Tri00.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 2146757) (l := (TTree.node 641347 Tri00.s08 Tri00.s09)) (r := (TTree.node 5321934 Tri00.s10 Tri00.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 641347) (l := Tri00.s08) (r := Tri00.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 5321934) (l := Tri00.s10) (r := Tri00.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 13831115) (l := (TTree.node 9661263 Tri00.s12 Tri00.s13)) (r := (TTree.node 16666115 Tri00.s14 Tri00.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 9661263) (l := Tri00.s12) (r := Tri00.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 16666115) (l := Tri00.s14) (r := Tri00.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R00
