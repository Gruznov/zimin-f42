import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R04Part00
import Zimin.F42.LabelTables.RFamily.R04Part01
import Zimin.F42.LabelTables.RFamily.R04Part02
import Zimin.F42.LabelTables.RFamily.R04Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R04
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri04.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 144084742) (l := (TTree.node 129341962 (TTree.node 127404868 (TTree.node 122512206 Tri04.s00 Tri04.s01) (TTree.node 127569671 Tri04.s02 Tri04.s03)) (TTree.node 139027277 (TTree.node 133642887 Tri04.s04 Tri04.s05) (TTree.node 143919939 Tri04.s06 Tri04.s07)))) (r := (TTree.node 160435010 (TTree.node 150157958 (TTree.node 145857033 Tri04.s08 Tri04.s09) (TTree.node 155542348 Tri04.s10 Tri04.s11)) (TTree.node 162372104 (TTree.node 160599813 Tri04.s12 Tri04.s13) (TTree.node 166673029 Tri04.s14 Tri04.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 129341962) (l := (TTree.node 127404868 (TTree.node 122512206 Tri04.s00 Tri04.s01) (TTree.node 127569671 Tri04.s02 Tri04.s03))) (r := (TTree.node 139027277 (TTree.node 133642887 Tri04.s04 Tri04.s05) (TTree.node 143919939 Tri04.s06 Tri04.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 127404868) (l := (TTree.node 122512206 Tri04.s00 Tri04.s01)) (r := (TTree.node 127569671 Tri04.s02 Tri04.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 122512206) (l := Tri04.s00) (r := Tri04.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 127569671) (l := Tri04.s02) (r := Tri04.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 139027277) (l := (TTree.node 133642887 Tri04.s04 Tri04.s05)) (r := (TTree.node 143919939 Tri04.s06 Tri04.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 133642887) (l := Tri04.s04) (r := Tri04.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 143919939) (l := Tri04.s06) (r := Tri04.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 160435010) (l := (TTree.node 150157958 (TTree.node 145857033 Tri04.s08 Tri04.s09) (TTree.node 155542348 Tri04.s10 Tri04.s11))) (r := (TTree.node 162372104 (TTree.node 160599813 Tri04.s12 Tri04.s13) (TTree.node 166673029 Tri04.s14 Tri04.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 150157958) (l := (TTree.node 145857033 Tri04.s08 Tri04.s09)) (r := (TTree.node 155542348 Tri04.s10 Tri04.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 145857033) (l := Tri04.s08) (r := Tri04.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 155542348) (l := Tri04.s10) (r := Tri04.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 162372104) (l := (TTree.node 160599813 Tri04.s12 Tri04.s13)) (r := (TTree.node 166673029 Tri04.s14 Tri04.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 160599813) (l := Tri04.s12) (r := Tri04.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 166673029) (l := Tri04.s14) (r := Tri04.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R04
