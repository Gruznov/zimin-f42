import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R11Part00
import Zimin.F42.LabelTables.RFamily.R11Part01
import Zimin.F42.LabelTables.RFamily.R11Part02
import Zimin.F42.LabelTables.RFamily.R11Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R11
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri11.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 595373002) (l := (TTree.node 582389832 (TTree.node 577608203 (TTree.node 576283464 Tri11.s00 Tri11.s01) (TTree.node 578857926 Tri11.s02 Tri11.s03)) (TTree.node 592798541 (TTree.node 587521171 Tri11.s04 Tri11.s05) (TTree.node 594124680 Tri11.s06 Tri11.s07)))) (r := (TTree.node 610639756 (TTree.node 604068044 (TTree.node 598959428 Tri11.s08 Tri11.s09) (TTree.node 609314698 Tri11.s10 Tri11.s11)) (TTree.node 615474565 (TTree.node 611888392 Tri11.s12 Tri11.s13) (TTree.node 620584205 Tri11.s14 Tri11.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 582389832) (l := (TTree.node 577608203 (TTree.node 576283464 Tri11.s00 Tri11.s01) (TTree.node 578857926 Tri11.s02 Tri11.s03))) (r := (TTree.node 592798541 (TTree.node 587521171 Tri11.s04 Tri11.s05) (TTree.node 594124680 Tri11.s06 Tri11.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 577608203) (l := (TTree.node 576283464 Tri11.s00 Tri11.s01)) (r := (TTree.node 578857926 Tri11.s02 Tri11.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 576283464) (l := Tri11.s00) (r := Tri11.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 578857926) (l := Tri11.s02) (r := Tri11.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 592798541) (l := (TTree.node 587521171 Tri11.s04 Tri11.s05)) (r := (TTree.node 594124680 Tri11.s06 Tri11.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 587521171) (l := Tri11.s04) (r := Tri11.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 594124680) (l := Tri11.s06) (r := Tri11.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 610639756) (l := (TTree.node 604068044 (TTree.node 598959428 Tri11.s08 Tri11.s09) (TTree.node 609314698 Tri11.s10 Tri11.s11))) (r := (TTree.node 615474565 (TTree.node 611888392 Tri11.s12 Tri11.s13) (TTree.node 620584205 Tri11.s14 Tri11.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 604068044) (l := (TTree.node 598959428 Tri11.s08 Tri11.s09)) (r := (TTree.node 609314698 Tri11.s10 Tri11.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 598959428) (l := Tri11.s08) (r := Tri11.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 609314698) (l := Tri11.s10) (r := Tri11.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 615474565) (l := (TTree.node 611888392 Tri11.s12 Tri11.s13)) (r := (TTree.node 620584205 Tri11.s14 Tri11.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 611888392) (l := Tri11.s12) (r := Tri11.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 620584205) (l := Tri11.s14) (r := Tri11.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R11
