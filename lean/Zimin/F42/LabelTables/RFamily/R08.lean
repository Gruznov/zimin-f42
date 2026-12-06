import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R08Part00
import Zimin.F42.LabelTables.RFamily.R08Part01
import Zimin.F42.LabelTables.RFamily.R08Part02
import Zimin.F42.LabelTables.RFamily.R08Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R08
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri08.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 392587530) (l := (TTree.node 381425486 (TTree.node 369107087 (TTree.node 366064199 Tri08.s00 Tri08.s01) (TTree.node 376979659 Tri08.s02 Tri08.s03)) (TTree.node 381703500 (TTree.node 381548422 Tri08.s04 Tri08.s05) (TTree.node 384245701 Tri08.s06 Tri08.s07)))) (r := (TTree.node 415960013 (TTree.node 405165580 (TTree.node 399133250 Tri08.s08 Tri08.s09) (TTree.node 411347910 Tri08.s10 Tri08.s11)) (TTree.node 426648966 (TTree.node 424159303 Tri08.s12 Tri08.s13) (TTree.node 430095620 Tri08.s14 Tri08.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 381425486) (l := (TTree.node 369107087 (TTree.node 366064199 Tri08.s00 Tri08.s01) (TTree.node 376979659 Tri08.s02 Tri08.s03))) (r := (TTree.node 381703500 (TTree.node 381548422 Tri08.s04 Tri08.s05) (TTree.node 384245701 Tri08.s06 Tri08.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 369107087) (l := (TTree.node 366064199 Tri08.s00 Tri08.s01)) (r := (TTree.node 376979659 Tri08.s02 Tri08.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 366064199) (l := Tri08.s00) (r := Tri08.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 376979659) (l := Tri08.s02) (r := Tri08.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 381703500) (l := (TTree.node 381548422 Tri08.s04 Tri08.s05)) (r := (TTree.node 384245701 Tri08.s06 Tri08.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 381548422) (l := Tri08.s04) (r := Tri08.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 384245701) (l := Tri08.s06) (r := Tri08.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 415960013) (l := (TTree.node 405165580 (TTree.node 399133250 Tri08.s08 Tri08.s09) (TTree.node 411347910 Tri08.s10 Tri08.s11))) (r := (TTree.node 426648966 (TTree.node 424159303 Tri08.s12 Tri08.s13) (TTree.node 430095620 Tri08.s14 Tri08.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 405165580) (l := (TTree.node 399133250 Tri08.s08 Tri08.s09)) (r := (TTree.node 411347910 Tri08.s10 Tri08.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 399133250) (l := Tri08.s08) (r := Tri08.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 411347910) (l := Tri08.s10) (r := Tri08.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 426648966) (l := (TTree.node 424159303 Tri08.s12 Tri08.s13)) (r := (TTree.node 430095620 Tri08.s14 Tri08.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 424159303) (l := Tri08.s12) (r := Tri08.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 430095620) (l := Tri08.s14) (r := Tri08.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R08
