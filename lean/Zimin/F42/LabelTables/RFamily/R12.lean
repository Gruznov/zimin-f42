import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R12Part00
import Zimin.F42.LabelTables.RFamily.R12Part01
import Zimin.F42.LabelTables.RFamily.R12Part02
import Zimin.F42.LabelTables.RFamily.R12Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R12
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri12.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 665692170) (l := (TTree.node 638804556 (TTree.node 628403468 (TTree.node 627154830 Tri12.s00 Tri12.s01) (TTree.node 632029329 Tri12.s02 Tri12.s03)) (TTree.node 652954317 (TTree.node 646986436 Tri12.s04 Tri12.s05) (TTree.node 658784263 Tri12.s06 Tri12.s07)))) (r := (TTree.node 682822470 (TTree.node 671257160 (TTree.node 669570372 Tri12.s08 Tri12.s09) (TTree.node 680359684 Tri12.s10 Tri12.s11)) (TTree.node 686724228 (TTree.node 686612803 Tri12.s12 Tri12.s13) (TTree.node 686878273 Tri12.s14 Tri12.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 638804556) (l := (TTree.node 628403468 (TTree.node 627154830 Tri12.s00 Tri12.s01) (TTree.node 632029329 Tri12.s02 Tri12.s03))) (r := (TTree.node 652954317 (TTree.node 646986436 Tri12.s04 Tri12.s05) (TTree.node 658784263 Tri12.s06 Tri12.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 628403468) (l := (TTree.node 627154830 Tri12.s00 Tri12.s01)) (r := (TTree.node 632029329 Tri12.s02 Tri12.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 627154830) (l := Tri12.s00) (r := Tri12.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 632029329) (l := Tri12.s02) (r := Tri12.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 652954317) (l := (TTree.node 646986436 Tri12.s04 Tri12.s05)) (r := (TTree.node 658784263 Tri12.s06 Tri12.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 646986436) (l := Tri12.s04) (r := Tri12.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 658784263) (l := Tri12.s06) (r := Tri12.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 682822470) (l := (TTree.node 671257160 (TTree.node 669570372 Tri12.s08 Tri12.s09) (TTree.node 680359684 Tri12.s10 Tri12.s11))) (r := (TTree.node 686724228 (TTree.node 686612803 Tri12.s12 Tri12.s13) (TTree.node 686878273 Tri12.s14 Tri12.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 671257160) (l := (TTree.node 669570372 Tri12.s08 Tri12.s09)) (r := (TTree.node 680359684 Tri12.s10 Tri12.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 669570372) (l := Tri12.s08) (r := Tri12.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 680359684) (l := Tri12.s10) (r := Tri12.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 686724228) (l := (TTree.node 686612803 Tri12.s12 Tri12.s13)) (r := (TTree.node 686878273 Tri12.s14 Tri12.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 686612803) (l := Tri12.s12) (r := Tri12.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 686878273) (l := Tri12.s14) (r := Tri12.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R12
