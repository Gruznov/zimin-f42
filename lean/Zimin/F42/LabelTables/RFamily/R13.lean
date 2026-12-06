import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R13Part00
import Zimin.F42.LabelTables.RFamily.R13Part01
import Zimin.F42.LabelTables.RFamily.R13Part02
import Zimin.F42.LabelTables.RFamily.R13Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R13
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri13.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 735245703) (l := (TTree.node 719965763 (TTree.node 703550090 (TTree.node 696297742 Tri13.s00 Tri13.s01) (TTree.node 711807169 Tri13.s02 Tri13.s03)) (TTree.node 729702090 (TTree.node 723540617 Tri13.s04 Tri13.s05) (TTree.node 734468557 Tri13.s06 Tri13.s07)))) (r := (TTree.node 741043023 (TTree.node 740819083 (TTree.node 740333836 Tri13.s08 Tri13.s09) (TTree.node 740929860 Tri13.s10 Tri13.s11)) (TTree.node 751678980 (TTree.node 746324230 Tri13.s12 Tri13.s13) (TTree.node 756844877 Tri13.s14 Tri13.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 719965763) (l := (TTree.node 703550090 (TTree.node 696297742 Tri13.s00 Tri13.s01) (TTree.node 711807169 Tri13.s02 Tri13.s03))) (r := (TTree.node 729702090 (TTree.node 723540617 Tri13.s04 Tri13.s05) (TTree.node 734468557 Tri13.s06 Tri13.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 703550090) (l := (TTree.node 696297742 Tri13.s00 Tri13.s01)) (r := (TTree.node 711807169 Tri13.s02 Tri13.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 696297742) (l := Tri13.s00) (r := Tri13.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 711807169) (l := Tri13.s02) (r := Tri13.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 729702090) (l := (TTree.node 723540617 Tri13.s04 Tri13.s05)) (r := (TTree.node 734468557 Tri13.s06 Tri13.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 723540617) (l := Tri13.s04) (r := Tri13.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 734468557) (l := Tri13.s06) (r := Tri13.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 741043023) (l := (TTree.node 740819083 (TTree.node 740333836 Tri13.s08 Tri13.s09) (TTree.node 740929860 Tri13.s10 Tri13.s11))) (r := (TTree.node 751678980 (TTree.node 746324230 Tri13.s12 Tri13.s13) (TTree.node 756844877 Tri13.s14 Tri13.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 740819083) (l := (TTree.node 740333836 Tri13.s08 Tri13.s09)) (r := (TTree.node 740929860 Tri13.s10 Tri13.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 740333836) (l := Tri13.s08) (r := Tri13.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 740929860) (l := Tri13.s10) (r := Tri13.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 751678980) (l := (TTree.node 746324230 Tri13.s12 Tri13.s13)) (r := (TTree.node 756844877 Tri13.s14 Tri13.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 746324230) (l := Tri13.s12) (r := Tri13.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 756844877) (l := Tri13.s14) (r := Tri13.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R13
