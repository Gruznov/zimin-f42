import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R14Part00
import Zimin.F42.LabelTables.RFamily.R14Part01
import Zimin.F42.LabelTables.RFamily.R14Part02
import Zimin.F42.LabelTables.RFamily.R14Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R14
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri14.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 784709126) (l := (TTree.node 773359950 (TTree.node 762839303 (TTree.node 757557826 Tri14.s00 Tri14.s01) (TTree.node 768194053 Tri14.s02 Tri14.s03)) (TTree.node 774072899 (TTree.node 773928137 Tri14.s04 Tri14.s05) (TTree.node 779354376 Tri14.s06 Tri14.s07)))) (r := (TTree.node 795869449 (TTree.node 790443210 (TTree.node 789875023 Tri14.s08 Tri14.s09) (TTree.node 790587972 Tri14.s10 Tri14.s11)) (TTree.node 806390096 (TTree.node 801224199 Tri14.s12 Tri14.s13) (TTree.node 806958283 Tri14.s14 Tri14.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 773359950) (l := (TTree.node 762839303 (TTree.node 757557826 Tri14.s00 Tri14.s01) (TTree.node 768194053 Tri14.s02 Tri14.s03))) (r := (TTree.node 774072899 (TTree.node 773928137 Tri14.s04 Tri14.s05) (TTree.node 779354376 Tri14.s06 Tri14.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 762839303) (l := (TTree.node 757557826 Tri14.s00 Tri14.s01)) (r := (TTree.node 768194053 Tri14.s02 Tri14.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 757557826) (l := Tri14.s00) (r := Tri14.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 768194053) (l := Tri14.s02) (r := Tri14.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 774072899) (l := (TTree.node 773928137 Tri14.s04 Tri14.s05)) (r := (TTree.node 779354376 Tri14.s06 Tri14.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 773928137) (l := Tri14.s04) (r := Tri14.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 779354376) (l := Tri14.s06) (r := Tri14.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 795869449) (l := (TTree.node 790443210 (TTree.node 789875023 Tri14.s08 Tri14.s09) (TTree.node 790587972 Tri14.s10 Tri14.s11))) (r := (TTree.node 806390096 (TTree.node 801224199 Tri14.s12 Tri14.s13) (TTree.node 806958283 Tri14.s14 Tri14.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 790443210) (l := (TTree.node 789875023 Tri14.s08 Tri14.s09)) (r := (TTree.node 790587972 Tri14.s10 Tri14.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 789875023) (l := Tri14.s08) (r := Tri14.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 790587972) (l := Tri14.s10) (r := Tri14.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 806390096) (l := (TTree.node 801224199 Tri14.s12 Tri14.s13)) (r := (TTree.node 806958283 Tri14.s14 Tri14.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 801224199) (l := Tri14.s12) (r := Tri14.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 806958283) (l := Tri14.s14) (r := Tri14.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R14
