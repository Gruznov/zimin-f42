import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R03Part00
import Zimin.F42.LabelTables.RFamily.R03Part01
import Zimin.F42.LabelTables.RFamily.R03Part02
import Zimin.F42.LabelTables.RFamily.R03Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R03
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri03.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 100182227) (l := (TTree.node 89594117 (TTree.node 89164113 (TTree.node 85676740 Tri03.s00 Tri03.s01) (TTree.node 89483152 Tri03.s02 Tri03.s03)) (TTree.node 95112197 (TTree.node 91961413 Tri03.s04 Tri03.s05) (TTree.node 98525445 Tri03.s06 Tri03.s07)))) (r := (TTree.node 108061321 (TTree.node 100872006 (TTree.node 100319824 Tri03.s08 Tri03.s09) (TTree.node 104547398 Tri03.s10 Tri03.s11)) (TTree.node 111054600 (TTree.node 110889797 Tri03.s12 Tri03.s13) (TTree.node 112826891 Tri03.s14 Tri03.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 89594117) (l := (TTree.node 89164113 (TTree.node 85676740 Tri03.s00 Tri03.s01) (TTree.node 89483152 Tri03.s02 Tri03.s03))) (r := (TTree.node 95112197 (TTree.node 91961413 Tri03.s04 Tri03.s05) (TTree.node 98525445 Tri03.s06 Tri03.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 89164113) (l := (TTree.node 85676740 Tri03.s00 Tri03.s01)) (r := (TTree.node 89483152 Tri03.s02 Tri03.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 85676740) (l := Tri03.s00) (r := Tri03.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 89483152) (l := Tri03.s02) (r := Tri03.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 95112197) (l := (TTree.node 91961413 Tri03.s04 Tri03.s05)) (r := (TTree.node 98525445 Tri03.s06 Tri03.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 91961413) (l := Tri03.s04) (r := Tri03.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 98525445) (l := Tri03.s06) (r := Tri03.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 108061321) (l := (TTree.node 100872006 (TTree.node 100319824 Tri03.s08 Tri03.s09) (TTree.node 104547398 Tri03.s10 Tri03.s11))) (r := (TTree.node 111054600 (TTree.node 110889797 Tri03.s12 Tri03.s13) (TTree.node 112826891 Tri03.s14 Tri03.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 100872006) (l := (TTree.node 100319824 Tri03.s08 Tri03.s09)) (r := (TTree.node 104547398 Tri03.s10 Tri03.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 100319824) (l := Tri03.s08) (r := Tri03.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 104547398) (l := Tri03.s10) (r := Tri03.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 111054600) (l := (TTree.node 110889797 Tri03.s12 Tri03.s13)) (r := (TTree.node 112826891 Tri03.s14 Tri03.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 110889797) (l := Tri03.s12) (r := Tri03.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 112826891) (l := Tri03.s14) (r := Tri03.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R03
