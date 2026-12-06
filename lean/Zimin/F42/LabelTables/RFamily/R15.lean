import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R15Part00
import Zimin.F42.LabelTables.RFamily.R15Part01
import Zimin.F42.LabelTables.RFamily.R15Part02
import Zimin.F42.LabelTables.RFamily.R15Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R15
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri15.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 826755791) (l := (TTree.node 817687376 (TTree.node 814055884 (TTree.node 810729995 Tri15.s00 Tri15.s01) (TTree.node 817380870 Tri15.s02 Tri15.s03)) (TTree.node 820124808 (TTree.node 817840073 Tri15.s04 Tri15.s05) (TTree.node 823140869 Tri15.s06 Tri15.s07)))) (r := (TTree.node 832722446 (TTree.node 828541006 (TTree.node 828398725 Tri15.s08 Tri15.s09) (TTree.node 829307530 Tri15.s10 Tri15.s11)) (TTree.node 839140164 (TTree.node 836251140 Tri15.s12 Tri15.s13) (TTree.node 839229328 Tri15.s14 Tri15.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 817687376) (l := (TTree.node 814055884 (TTree.node 810729995 Tri15.s00 Tri15.s01) (TTree.node 817380870 Tri15.s02 Tri15.s03))) (r := (TTree.node 820124808 (TTree.node 817840073 Tri15.s04 Tri15.s05) (TTree.node 823140869 Tri15.s06 Tri15.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 814055884) (l := (TTree.node 810729995 Tri15.s00 Tri15.s01)) (r := (TTree.node 817380870 Tri15.s02 Tri15.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 810729995) (l := Tri15.s00) (r := Tri15.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 817380870) (l := Tri15.s02) (r := Tri15.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 820124808) (l := (TTree.node 817840073 Tri15.s04 Tri15.s05)) (r := (TTree.node 823140869 Tri15.s06 Tri15.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 817840073) (l := Tri15.s04) (r := Tri15.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 823140869) (l := Tri15.s06) (r := Tri15.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 832722446) (l := (TTree.node 828541006 (TTree.node 828398725 Tri15.s08 Tri15.s09) (TTree.node 829307530 Tri15.s10 Tri15.s11))) (r := (TTree.node 839140164 (TTree.node 836251140 Tri15.s12 Tri15.s13) (TTree.node 839229328 Tri15.s14 Tri15.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 828541006) (l := (TTree.node 828398725 Tri15.s08 Tri15.s09)) (r := (TTree.node 829307530 Tri15.s10 Tri15.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 828398725) (l := Tri15.s08) (r := Tri15.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 829307530) (l := Tri15.s10) (r := Tri15.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 839140164) (l := (TTree.node 836251140 Tri15.s12 Tri15.s13)) (r := (TTree.node 839229328 Tri15.s14 Tri15.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 836251140) (l := Tri15.s12) (r := Tri15.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 839229328) (l := Tri15.s14) (r := Tri15.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R15
