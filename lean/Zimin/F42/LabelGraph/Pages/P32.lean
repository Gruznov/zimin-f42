import Zimin.Data.Full.B032
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r131072 := (B032.c1024.take 6).map toRow

def r131078 := (B032.c1024.drop 6).map toRow

private theorem chunk1024_rows : B032.c1024.map toRow = r131072 ++ r131078 := rfl

def r131200 := B032.c1025.map toRow

private theorem chunk1025_rows : B032.c1025.map toRow = r131200 := rfl

def r131328 := (B032.c1026.take 6).map toRow

def r131334 := (B032.c1026.drop 6).map toRow

private theorem chunk1026_rows : B032.c1026.map toRow = r131328 ++ r131334 := rfl

def r131456 := B032.c1027.map toRow

private theorem chunk1027_rows : B032.c1027.map toRow = r131456 := rfl

def r131584 := (B032.c1028.take 6).map toRow

def r131590 := (B032.c1028.drop 6).map toRow

private theorem chunk1028_rows : B032.c1028.map toRow = r131584 ++ r131590 := rfl

def r131712 := B032.c1029.map toRow

private theorem chunk1029_rows : B032.c1029.map toRow = r131712 := rfl

def r131840 := (B032.c1030.take 6).map toRow

def r131846 := (B032.c1030.drop 6).map toRow

private theorem chunk1030_rows : B032.c1030.map toRow = r131840 ++ r131846 := rfl

def r131968 := B032.c1031.map toRow

private theorem chunk1031_rows : B032.c1031.map toRow = r131968 := rfl

def r132096 := (B032.c1032.take 6).map toRow

def r132102 := (B032.c1032.drop 6).map toRow

private theorem chunk1032_rows : B032.c1032.map toRow = r132096 ++ r132102 := rfl

def r132224 := B032.c1033.map toRow

private theorem chunk1033_rows : B032.c1033.map toRow = r132224 := rfl

def r132352 := (B032.c1034.take 6).map toRow

def r132358 := (B032.c1034.drop 6).map toRow

private theorem chunk1034_rows : B032.c1034.map toRow = r132352 ++ r132358 := rfl

def r132480 := B032.c1035.map toRow

private theorem chunk1035_rows : B032.c1035.map toRow = r132480 := rfl

def r132608 := (B032.c1036.take 6).map toRow

def r132614 := (B032.c1036.drop 6).map toRow

private theorem chunk1036_rows : B032.c1036.map toRow = r132608 ++ r132614 := rfl

def r132736 := (B032.c1037.take 94).map toRow

def r132830 := (B032.c1037.drop 94).map toRow

private theorem chunk1037_rows : B032.c1037.map toRow = r132736 ++ r132830 := rfl

def r132864 := (B032.c1038.take 94).map toRow

def r132958 := (B032.c1038.drop 94).map toRow

private theorem chunk1038_rows : B032.c1038.map toRow = r132864 ++ r132958 := rfl

def r132992 := (B032.c1039.take 94).map toRow

def r133086 := (B032.c1039.drop 94).map toRow

private theorem chunk1039_rows : B032.c1039.map toRow = r132992 ++ r133086 := rfl

def r133120 := (B032.c1040.take 94).map toRow

def r133214 := (B032.c1040.drop 94).map toRow

private theorem chunk1040_rows : B032.c1040.map toRow = r133120 ++ r133214 := rfl

def r133248 := (B032.c1041.take 94).map toRow

def r133342 := (B032.c1041.drop 94).map toRow

private theorem chunk1041_rows : B032.c1041.map toRow = r133248 ++ r133342 := rfl

def r133376 := (B032.c1042.take 94).map toRow

def r133470 := (B032.c1042.drop 94).map toRow

private theorem chunk1042_rows : B032.c1042.map toRow = r133376 ++ r133470 := rfl

def r133504 := (B032.c1043.take 94).map toRow

def r133598 := (B032.c1043.drop 94).map toRow

private theorem chunk1043_rows : B032.c1043.map toRow = r133504 ++ r133598 := rfl

def r133632 := (B032.c1044.take 94).map toRow

def r133726 := (B032.c1044.drop 94).map toRow

private theorem chunk1044_rows : B032.c1044.map toRow = r133632 ++ r133726 := rfl

def r133760 := (B032.c1045.take 94).map toRow

def r133854 := (B032.c1045.drop 94).map toRow

private theorem chunk1045_rows : B032.c1045.map toRow = r133760 ++ r133854 := rfl

def r133888 := (B032.c1046.take 94).map toRow

def r133982 := (B032.c1046.drop 94).map toRow

private theorem chunk1046_rows : B032.c1046.map toRow = r133888 ++ r133982 := rfl

def r134016 := (B032.c1047.take 94).map toRow

def r134110 := (B032.c1047.drop 94).map toRow

private theorem chunk1047_rows : B032.c1047.map toRow = r134016 ++ r134110 := rfl

def r134144 := (B032.c1048.take 94).map toRow

def r134238 := (B032.c1048.drop 94).map toRow

private theorem chunk1048_rows : B032.c1048.map toRow = r134144 ++ r134238 := rfl

def r134272 := (B032.c1049.take 94).map toRow

def r134366 := (B032.c1049.drop 94).map toRow

private theorem chunk1049_rows : B032.c1049.map toRow = r134272 ++ r134366 := rfl

def r134400 := (B032.c1050.take 94).map toRow

def r134494 := (B032.c1050.drop 94).map toRow

private theorem chunk1050_rows : B032.c1050.map toRow = r134400 ++ r134494 := rfl

def r134528 := (B032.c1051.take 94).map toRow

def r134622 := (B032.c1051.drop 94).map toRow

private theorem chunk1051_rows : B032.c1051.map toRow = r134528 ++ r134622 := rfl

def r134656 := (B032.c1052.take 94).map toRow

def r134750 := (B032.c1052.drop 94).map toRow

private theorem chunk1052_rows : B032.c1052.map toRow = r134656 ++ r134750 := rfl

def r134784 := (B032.c1053.take 94).map toRow

def r134878 := (B032.c1053.drop 94).map toRow

private theorem chunk1053_rows : B032.c1053.map toRow = r134784 ++ r134878 := rfl

def r134912 := (B032.c1054.take 94).map toRow

def r135006 := (B032.c1054.drop 94).map toRow

private theorem chunk1054_rows : B032.c1054.map toRow = r134912 ++ r135006 := rfl

def r135040 := (B032.c1055.take 94).map toRow

def r135134 := (B032.c1055.drop 94).map toRow

private theorem chunk1055_rows : B032.c1055.map toRow = r135040 ++ r135134 := rfl

def seg131072 := r131072 ++ r131078 ++ r131200 ++ r131328 ++ r131334 ++ r131456 ++ r131584 ++ r131590 ++ r131712 ++ r131840 ++ r131846 ++ r131968 ++ r132096 ++ r132102 ++ r132224 ++ r132352 ++ r132358 ++ r132480 ++ r132608 ++ r132614 ++ r132736

def seg132830 := r132830 ++ r132864 ++ r132958 ++ r132992 ++ r133086 ++ r133120 ++ r133214 ++ r133248 ++ r133342 ++ r133376 ++ r133470 ++ r133504 ++ r133598 ++ r133632 ++ r133726 ++ r133760 ++ r133854 ++ r133888 ++ r133982 ++ r134016 ++ r134110 ++ r134144 ++ r134238 ++ r134272 ++ r134366 ++ r134400 ++ r134494 ++ r134528 ++ r134622 ++ r134656 ++ r134750 ++ r134784 ++ r134878 ++ r134912 ++ r135006 ++ r135040 ++ r135134

theorem page32_rows : B032.arcs.map toRow = seg131072 ++ seg132830 := by
  simp only [B032.arcs, List.map_append, chunk1024_rows, chunk1025_rows, chunk1026_rows, chunk1027_rows, chunk1028_rows, chunk1029_rows, chunk1030_rows, chunk1031_rows, chunk1032_rows, chunk1033_rows, chunk1034_rows, chunk1035_rows, chunk1036_rows, chunk1037_rows, chunk1038_rows, chunk1039_rows, chunk1040_rows, chunk1041_rows, chunk1042_rows, chunk1043_rows, chunk1044_rows, chunk1045_rows, chunk1046_rows, chunk1047_rows, chunk1048_rows, chunk1049_rows, chunk1050_rows, chunk1051_rows, chunk1052_rows, chunk1053_rows, chunk1054_rows, chunk1055_rows, seg131072, seg132830, List.append_assoc]

end Zimin.F42.LabelGraph
