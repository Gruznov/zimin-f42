import Zimin.F42.LabelTables.Glue
import Zimin.F42.LabelTables.RFamily.R07Part00
import Zimin.F42.LabelTables.RFamily.R07Part01
import Zimin.F42.LabelTables.RFamily.R07Part02
import Zimin.F42.LabelTables.RFamily.R07Part03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.R07
open Words Z3Full

def rows : List (ℕ × Bool × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ w31))))))))))))))))))))))))))))))
theorem rows_tree : rows = (((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) ++ ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) := by
  simp only [rows, List.append_assoc]
theorem ok : zipAll (tWit rdict wordAt3) Tri07.sub.cont rows = true := by
  rw [rows_tree]
  exact (zipAll_node (f := tWit rdict wordAt3) (k := 331636228) (l := (TTree.node 319556804 (TTree.node 309811848 (TTree.node 307373777 Tri07.s00 Tri07.s01) (TTree.node 315121093 Tri07.s02 Tri07.s03)) (TTree.node 323889160 (TTree.node 323493956 Tri07.s04 Tri07.s05) (TTree.node 326387844 Tri07.s06 Tri07.s07)))) (r := (TTree.node 342902979 (TTree.node 340070021 (TTree.node 336071939 Tri07.s08 Tri07.s09) (TTree.node 340404235 Tri07.s10 Tri07.s11)) (TTree.node 352697922 (TTree.node 348151363 Tri07.s12 Tri07.s13) (TTree.node 358385223 Tri07.s14 Tri07.s15))))
    (rs := ((((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07))) ++ (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15))))) (ss := ((((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23))) ++ (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31))))) (by decide +kernel)
    (zipAll_node (f := tWit rdict wordAt3) (k := 319556804) (l := (TTree.node 309811848 (TTree.node 307373777 Tri07.s00 Tri07.s01) (TTree.node 315121093 Tri07.s02 Tri07.s03))) (r := (TTree.node 323889160 (TTree.node 323493956 Tri07.s04 Tri07.s05) (TTree.node 326387844 Tri07.s06 Tri07.s07)))
      (rs := (((w00 ++ w01) ++ (w02 ++ w03)) ++ ((w04 ++ w05) ++ (w06 ++ w07)))) (ss := (((w08 ++ w09) ++ (w10 ++ w11)) ++ ((w12 ++ w13) ++ (w14 ++ w15)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 309811848) (l := (TTree.node 307373777 Tri07.s00 Tri07.s01)) (r := (TTree.node 315121093 Tri07.s02 Tri07.s03))
        (rs := ((w00 ++ w01) ++ (w02 ++ w03))) (ss := ((w04 ++ w05) ++ (w06 ++ w07))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 307373777) (l := Tri07.s00) (r := Tri07.s01)
          (rs := (w00 ++ w01)) (ss := (w02 ++ w03)) (by decide +kernel)
          ok00 ok01) (zipAll_node (f := tWit rdict wordAt3) (k := 315121093) (l := Tri07.s02) (r := Tri07.s03)
          (rs := (w04 ++ w05)) (ss := (w06 ++ w07)) (by decide +kernel)
          ok02 ok03)) (zipAll_node (f := tWit rdict wordAt3) (k := 323889160) (l := (TTree.node 323493956 Tri07.s04 Tri07.s05)) (r := (TTree.node 326387844 Tri07.s06 Tri07.s07))
        (rs := ((w08 ++ w09) ++ (w10 ++ w11))) (ss := ((w12 ++ w13) ++ (w14 ++ w15))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 323493956) (l := Tri07.s04) (r := Tri07.s05)
          (rs := (w08 ++ w09)) (ss := (w10 ++ w11)) (by decide +kernel)
          ok04 ok05) (zipAll_node (f := tWit rdict wordAt3) (k := 326387844) (l := Tri07.s06) (r := Tri07.s07)
          (rs := (w12 ++ w13)) (ss := (w14 ++ w15)) (by decide +kernel)
          ok06 ok07))) (zipAll_node (f := tWit rdict wordAt3) (k := 342902979) (l := (TTree.node 340070021 (TTree.node 336071939 Tri07.s08 Tri07.s09) (TTree.node 340404235 Tri07.s10 Tri07.s11))) (r := (TTree.node 352697922 (TTree.node 348151363 Tri07.s12 Tri07.s13) (TTree.node 358385223 Tri07.s14 Tri07.s15)))
      (rs := (((w16 ++ w17) ++ (w18 ++ w19)) ++ ((w20 ++ w21) ++ (w22 ++ w23)))) (ss := (((w24 ++ w25) ++ (w26 ++ w27)) ++ ((w28 ++ w29) ++ (w30 ++ w31)))) (by decide +kernel)
      (zipAll_node (f := tWit rdict wordAt3) (k := 340070021) (l := (TTree.node 336071939 Tri07.s08 Tri07.s09)) (r := (TTree.node 340404235 Tri07.s10 Tri07.s11))
        (rs := ((w16 ++ w17) ++ (w18 ++ w19))) (ss := ((w20 ++ w21) ++ (w22 ++ w23))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 336071939) (l := Tri07.s08) (r := Tri07.s09)
          (rs := (w16 ++ w17)) (ss := (w18 ++ w19)) (by decide +kernel)
          ok08 ok09) (zipAll_node (f := tWit rdict wordAt3) (k := 340404235) (l := Tri07.s10) (r := Tri07.s11)
          (rs := (w20 ++ w21)) (ss := (w22 ++ w23)) (by decide +kernel)
          ok10 ok11)) (zipAll_node (f := tWit rdict wordAt3) (k := 352697922) (l := (TTree.node 348151363 Tri07.s12 Tri07.s13)) (r := (TTree.node 358385223 Tri07.s14 Tri07.s15))
        (rs := ((w24 ++ w25) ++ (w26 ++ w27))) (ss := ((w28 ++ w29) ++ (w30 ++ w31))) (by decide +kernel)
        (zipAll_node (f := tWit rdict wordAt3) (k := 348151363) (l := Tri07.s12) (r := Tri07.s13)
          (rs := (w24 ++ w25)) (ss := (w26 ++ w27)) (by decide +kernel)
          ok12 ok13) (zipAll_node (f := tWit rdict wordAt3) (k := 358385223) (l := Tri07.s14) (r := Tri07.s15)
          (rs := (w28 ++ w29)) (ss := (w30 ++ w31)) (by decide +kernel)
          ok14 ok15))))
end Zimin.F42.LabelTables.Wit.R07
