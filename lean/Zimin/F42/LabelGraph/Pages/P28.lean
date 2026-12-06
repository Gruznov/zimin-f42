import Zimin.Data.Full.B028
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r114688 := (B028.c0896.take 6).map toRow

def r114694 := (B028.c0896.drop 6).map toRow

private theorem chunk0896_rows : B028.c0896.map toRow = r114688 ++ r114694 := rfl

def r114816 := B028.c0897.map toRow

private theorem chunk0897_rows : B028.c0897.map toRow = r114816 := rfl

def r114944 := (B028.c0898.take 6).map toRow

def r114950 := (B028.c0898.drop 6).map toRow

private theorem chunk0898_rows : B028.c0898.map toRow = r114944 ++ r114950 := rfl

def r115072 := B028.c0899.map toRow

private theorem chunk0899_rows : B028.c0899.map toRow = r115072 := rfl

def r115200 := (B028.c0900.take 6).map toRow

def r115206 := (B028.c0900.drop 6).map toRow

private theorem chunk0900_rows : B028.c0900.map toRow = r115200 ++ r115206 := rfl

def r115328 := B028.c0901.map toRow

private theorem chunk0901_rows : B028.c0901.map toRow = r115328 := rfl

def r115456 := (B028.c0902.take 6).map toRow

def r115462 := (B028.c0902.drop 6).map toRow

private theorem chunk0902_rows : B028.c0902.map toRow = r115456 ++ r115462 := rfl

def r115584 := B028.c0903.map toRow

private theorem chunk0903_rows : B028.c0903.map toRow = r115584 := rfl

def r115712 := (B028.c0904.take 6).map toRow

def r115718 := (B028.c0904.drop 6).map toRow

private theorem chunk0904_rows : B028.c0904.map toRow = r115712 ++ r115718 := rfl

def r115840 := B028.c0905.map toRow

private theorem chunk0905_rows : B028.c0905.map toRow = r115840 := rfl

def r115968 := (B028.c0906.take 6).map toRow

def r115974 := (B028.c0906.drop 6).map toRow

private theorem chunk0906_rows : B028.c0906.map toRow = r115968 ++ r115974 := rfl

def r116096 := B028.c0907.map toRow

private theorem chunk0907_rows : B028.c0907.map toRow = r116096 := rfl

def r116224 := (B028.c0908.take 6).map toRow

def r116230 := (B028.c0908.drop 6).map toRow

private theorem chunk0908_rows : B028.c0908.map toRow = r116224 ++ r116230 := rfl

def r116352 := B028.c0909.map toRow

private theorem chunk0909_rows : B028.c0909.map toRow = r116352 := rfl

def r116480 := (B028.c0910.take 6).map toRow

def r116486 := (B028.c0910.drop 6).map toRow

private theorem chunk0910_rows : B028.c0910.map toRow = r116480 ++ r116486 := rfl

def r116608 := B028.c0911.map toRow

private theorem chunk0911_rows : B028.c0911.map toRow = r116608 := rfl

def r116736 := (B028.c0912.take 6).map toRow

def r116742 := (B028.c0912.drop 6).map toRow

private theorem chunk0912_rows : B028.c0912.map toRow = r116736 ++ r116742 := rfl

def r116864 := B028.c0913.map toRow

private theorem chunk0913_rows : B028.c0913.map toRow = r116864 := rfl

def r116992 := (B028.c0914.take 6).map toRow

def r116998 := (B028.c0914.drop 6).map toRow

private theorem chunk0914_rows : B028.c0914.map toRow = r116992 ++ r116998 := rfl

def r117120 := B028.c0915.map toRow

private theorem chunk0915_rows : B028.c0915.map toRow = r117120 := rfl

def r117248 := (B028.c0916.take 6).map toRow

def r117254 := (B028.c0916.drop 6).map toRow

private theorem chunk0916_rows : B028.c0916.map toRow = r117248 ++ r117254 := rfl

def r117376 := B028.c0917.map toRow

private theorem chunk0917_rows : B028.c0917.map toRow = r117376 := rfl

def r117504 := (B028.c0918.take 6).map toRow

def r117510 := (B028.c0918.drop 6).map toRow

private theorem chunk0918_rows : B028.c0918.map toRow = r117504 ++ r117510 := rfl

def r117632 := B028.c0919.map toRow

private theorem chunk0919_rows : B028.c0919.map toRow = r117632 := rfl

def r117760 := (B028.c0920.take 6).map toRow

def r117766 := (B028.c0920.drop 6).map toRow

private theorem chunk0920_rows : B028.c0920.map toRow = r117760 ++ r117766 := rfl

def r117888 := B028.c0921.map toRow

private theorem chunk0921_rows : B028.c0921.map toRow = r117888 := rfl

def r118016 := (B028.c0922.take 6).map toRow

def r118022 := (B028.c0922.drop 6).map toRow

private theorem chunk0922_rows : B028.c0922.map toRow = r118016 ++ r118022 := rfl

def r118144 := B028.c0923.map toRow

private theorem chunk0923_rows : B028.c0923.map toRow = r118144 := rfl

def r118272 := (B028.c0924.take 6).map toRow

def r118278 := (B028.c0924.drop 6).map toRow

private theorem chunk0924_rows : B028.c0924.map toRow = r118272 ++ r118278 := rfl

def r118400 := B028.c0925.map toRow

private theorem chunk0925_rows : B028.c0925.map toRow = r118400 := rfl

def r118528 := (B028.c0926.take 6).map toRow

def r118534 := (B028.c0926.drop 6).map toRow

private theorem chunk0926_rows : B028.c0926.map toRow = r118528 ++ r118534 := rfl

def r118656 := B028.c0927.map toRow

private theorem chunk0927_rows : B028.c0927.map toRow = r118656 := rfl

def seg114688 := r114688 ++ r114694 ++ r114816 ++ r114944 ++ r114950 ++ r115072 ++ r115200 ++ r115206 ++ r115328 ++ r115456 ++ r115462 ++ r115584 ++ r115712 ++ r115718 ++ r115840 ++ r115968 ++ r115974 ++ r116096 ++ r116224 ++ r116230 ++ r116352 ++ r116480 ++ r116486 ++ r116608 ++ r116736 ++ r116742 ++ r116864 ++ r116992 ++ r116998 ++ r117120 ++ r117248

def seg117254 := r117254 ++ r117376 ++ r117504 ++ r117510 ++ r117632 ++ r117760 ++ r117766 ++ r117888 ++ r118016 ++ r118022 ++ r118144 ++ r118272 ++ r118278 ++ r118400 ++ r118528 ++ r118534 ++ r118656

theorem page28_rows : B028.arcs.map toRow = seg114688 ++ seg117254 := by
  simp only [B028.arcs, List.map_append, chunk0896_rows, chunk0897_rows, chunk0898_rows, chunk0899_rows, chunk0900_rows, chunk0901_rows, chunk0902_rows, chunk0903_rows, chunk0904_rows, chunk0905_rows, chunk0906_rows, chunk0907_rows, chunk0908_rows, chunk0909_rows, chunk0910_rows, chunk0911_rows, chunk0912_rows, chunk0913_rows, chunk0914_rows, chunk0915_rows, chunk0916_rows, chunk0917_rows, chunk0918_rows, chunk0919_rows, chunk0920_rows, chunk0921_rows, chunk0922_rows, chunk0923_rows, chunk0924_rows, chunk0925_rows, chunk0926_rows, chunk0927_rows, seg114688, seg117254, List.append_assoc]

end Zimin.F42.LabelGraph
