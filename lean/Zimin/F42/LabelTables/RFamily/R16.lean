import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R16Part00
import Zimin.F42.LabelTables.RFamily.R16Part01
import Zimin.F42.LabelTables.RFamily.R16Part02
import Zimin.F42.LabelTables.RFamily.R16Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R16
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri16.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 857383816) (l := (TTree.node 849914058 (TTree.node 845607370 (TTree.node 842011139 Tri16.s00 Tri16.s01) (TTree.node 849308495 Tri16.s02 Tri16.s03)) (TTree.node 851467528 (TTree.node 850051659 Tri16.s04 Tri16.s05) (TTree.node 854178821 Tri16.s06 Tri16.s07)))) (r := (TTree.node 866145612 (TTree.node 861719940 (TTree.node 859699077 Tri16.s08 Tri16.s09) (TTree.node 862415693 Tri16.s10 Tri16.s11)) (TTree.node 870929156 (TTree.node 868240137 Tri16.s12 Tri16.s13) (TTree.node 873425745 Tri16.s14 Tri16.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 849914058) (l := (TTree.node 845607370 (TTree.node 842011139 Tri16.s00 Tri16.s01) (TTree.node 849308495 Tri16.s02 Tri16.s03))) (r := (TTree.node 851467528 (TTree.node 850051659 Tri16.s04 Tri16.s05) (TTree.node 854178821 Tri16.s06 Tri16.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 845607370) (l := (TTree.node 842011139 Tri16.s00 Tri16.s01)) (r := (TTree.node 849308495 Tri16.s02 Tri16.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 842011139) (l := Tri16.s00) (r := Tri16.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 849308495) (l := Tri16.s02) (r := Tri16.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 851467528) (l := (TTree.node 850051659 Tri16.s04 Tri16.s05)) (r := (TTree.node 854178821 Tri16.s06 Tri16.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 850051659) (l := Tri16.s04) (r := Tri16.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 854178821) (l := Tri16.s06) (r := Tri16.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 866145612) (l := (TTree.node 861719940 (TTree.node 859699077 Tri16.s08 Tri16.s09) (TTree.node 862415693 Tri16.s10 Tri16.s11))) (r := (TTree.node 870929156 (TTree.node 868240137 Tri16.s12 Tri16.s13) (TTree.node 873425745 Tri16.s14 Tri16.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 861719940) (l := (TTree.node 859699077 Tri16.s08 Tri16.s09)) (r := (TTree.node 862415693 Tri16.s10 Tri16.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 859699077) (l := Tri16.s08) (r := Tri16.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 862415693) (l := Tri16.s10) (r := Tri16.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 870929156) (l := (TTree.node 868240137 Tri16.s12 Tri16.s13)) (r := (TTree.node 873425745 Tri16.s14 Tri16.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 868240137) (l := Tri16.s12) (r := Tri16.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 873425745) (l := Tri16.s14) (r := Tri16.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R16
