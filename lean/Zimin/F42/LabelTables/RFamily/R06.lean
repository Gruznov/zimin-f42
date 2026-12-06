import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R06Part00
import Zimin.F42.LabelTables.RFamily.R06Part01
import Zimin.F42.LabelTables.RFamily.R06Part02
import Zimin.F42.LabelTables.RFamily.R06Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R06
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri06.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 273080577) (l := (TTree.node 249564553 (TTree.node 238142856 (TTree.node 235750658 Tri06.s00 Tri06.s01) (TTree.node 246778882 Tri06.s02 Tri06.s03)) (TTree.node 260237828 (TTree.node 252357188 Tri06.s04 Tri06.s05) (TTree.node 265211713 Tri06.s06 Tri06.s07)))) (r := (TTree.node 290858704 (TTree.node 286526534 (TTree.node 280240395 Tri06.s08 Tri06.s09) (TTree.node 290407885 Tri06.s10 Tri06.s11)) (TTree.node 298605958 (TTree.node 293296713 Tri06.s12 Tri06.s13) (TTree.node 303041669 Tri06.s14 Tri06.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 249564553) (l := (TTree.node 238142856 (TTree.node 235750658 Tri06.s00 Tri06.s01) (TTree.node 246778882 Tri06.s02 Tri06.s03))) (r := (TTree.node 260237828 (TTree.node 252357188 Tri06.s04 Tri06.s05) (TTree.node 265211713 Tri06.s06 Tri06.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 238142856) (l := (TTree.node 235750658 Tri06.s00 Tri06.s01)) (r := (TTree.node 246778882 Tri06.s02 Tri06.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 235750658) (l := Tri06.s00) (r := Tri06.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 246778882) (l := Tri06.s02) (r := Tri06.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 260237828) (l := (TTree.node 252357188 Tri06.s04 Tri06.s05)) (r := (TTree.node 265211713 Tri06.s06 Tri06.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 252357188) (l := Tri06.s04) (r := Tri06.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 265211713) (l := Tri06.s06) (r := Tri06.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 290858704) (l := (TTree.node 286526534 (TTree.node 280240395 Tri06.s08 Tri06.s09) (TTree.node 290407885 Tri06.s10 Tri06.s11))) (r := (TTree.node 298605958 (TTree.node 293296713 Tri06.s12 Tri06.s13) (TTree.node 303041669 Tri06.s14 Tri06.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 286526534) (l := (TTree.node 280240395 Tri06.s08 Tri06.s09)) (r := (TTree.node 290407885 Tri06.s10 Tri06.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 280240395) (l := Tri06.s08) (r := Tri06.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 290407885) (l := Tri06.s10) (r := Tri06.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 298605958) (l := (TTree.node 293296713 Tri06.s12 Tri06.s13)) (r := (TTree.node 303041669 Tri06.s14 Tri06.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 293296713) (l := Tri06.s12) (r := Tri06.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 303041669) (l := Tri06.s14) (r := Tri06.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R06
