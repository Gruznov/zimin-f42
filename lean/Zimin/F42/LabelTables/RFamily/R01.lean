import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R01Part00
import Zimin.F42.LabelTables.RFamily.R01Part01
import Zimin.F42.LabelTables.RFamily.R01Part02
import Zimin.F42.LabelTables.RFamily.R01Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R01
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri01.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 34157250) (l := (TTree.node 26676173 (TTree.node 21292548 (TTree.node 19144845 Tri01.s00 Tri01.s01) (TTree.node 24583561 Tri01.s02 Tri01.s03)) (TTree.node 33360898 (TTree.node 30354057 Tri01.s04 Tri01.s05) (TTree.node 34103301 Tri01.s06 Tri01.s07)))) (r := (TTree.node 39545618 (TTree.node 35389457 (TTree.node 34294472 Tri01.s08 Tri01.s09) (TTree.node 39327369 Tri01.s10 Tri01.s11)) (TTree.node 44769358 (TTree.node 42147920 Tri01.s12 Tri01.s13) (TTree.node 47585924 Tri01.s14 Tri01.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 26676173) (l := (TTree.node 21292548 (TTree.node 19144845 Tri01.s00 Tri01.s01) (TTree.node 24583561 Tri01.s02 Tri01.s03))) (r := (TTree.node 33360898 (TTree.node 30354057 Tri01.s04 Tri01.s05) (TTree.node 34103301 Tri01.s06 Tri01.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 21292548) (l := (TTree.node 19144845 Tri01.s00 Tri01.s01)) (r := (TTree.node 24583561 Tri01.s02 Tri01.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 19144845) (l := Tri01.s00) (r := Tri01.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 24583561) (l := Tri01.s02) (r := Tri01.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 33360898) (l := (TTree.node 30354057 Tri01.s04 Tri01.s05)) (r := (TTree.node 34103301 Tri01.s06 Tri01.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 30354057) (l := Tri01.s04) (r := Tri01.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 34103301) (l := Tri01.s06) (r := Tri01.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 39545618) (l := (TTree.node 35389457 (TTree.node 34294472 Tri01.s08 Tri01.s09) (TTree.node 39327369 Tri01.s10 Tri01.s11))) (r := (TTree.node 44769358 (TTree.node 42147920 Tri01.s12 Tri01.s13) (TTree.node 47585924 Tri01.s14 Tri01.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 35389457) (l := (TTree.node 34294472 Tri01.s08 Tri01.s09)) (r := (TTree.node 39327369 Tri01.s10 Tri01.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 34294472) (l := Tri01.s08) (r := Tri01.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 39327369) (l := Tri01.s10) (r := Tri01.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 44769358) (l := (TTree.node 42147920 Tri01.s12 Tri01.s13)) (r := (TTree.node 47585924 Tri01.s14 Tri01.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 42147920) (l := Tri01.s12) (r := Tri01.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 47585924) (l := Tri01.s14) (r := Tri01.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R01
