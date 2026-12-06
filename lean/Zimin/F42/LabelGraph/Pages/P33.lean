import Zimin.Data.Full.B033
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r135168 := (B033.c1056.take 94).map toRow

def r135262 := (B033.c1056.drop 94).map toRow

private theorem chunk1056_rows : B033.c1056.map toRow = r135168 ++ r135262 := rfl

def r135296 := (B033.c1057.take 94).map toRow

def r135390 := (B033.c1057.drop 94).map toRow

private theorem chunk1057_rows : B033.c1057.map toRow = r135296 ++ r135390 := rfl

def r135424 := (B033.c1058.take 94).map toRow

def r135518 := (B033.c1058.drop 94).map toRow

private theorem chunk1058_rows : B033.c1058.map toRow = r135424 ++ r135518 := rfl

def r135552 := (B033.c1059.take 94).map toRow

def r135646 := (B033.c1059.drop 94).map toRow

private theorem chunk1059_rows : B033.c1059.map toRow = r135552 ++ r135646 := rfl

def r135680 := (B033.c1060.take 94).map toRow

def r135774 := (B033.c1060.drop 94).map toRow

private theorem chunk1060_rows : B033.c1060.map toRow = r135680 ++ r135774 := rfl

def r135808 := (B033.c1061.take 94).map toRow

def r135902 := (B033.c1061.drop 94).map toRow

private theorem chunk1061_rows : B033.c1061.map toRow = r135808 ++ r135902 := rfl

def r135936 := (B033.c1062.take 94).map toRow

def r136030 := (B033.c1062.drop 94).map toRow

private theorem chunk1062_rows : B033.c1062.map toRow = r135936 ++ r136030 := rfl

def r136064 := (B033.c1063.take 94).map toRow

def r136158 := (B033.c1063.drop 94).map toRow

private theorem chunk1063_rows : B033.c1063.map toRow = r136064 ++ r136158 := rfl

def r136192 := (B033.c1064.take 94).map toRow

def r136286 := (B033.c1064.drop 94).map toRow

private theorem chunk1064_rows : B033.c1064.map toRow = r136192 ++ r136286 := rfl

def r136320 := (B033.c1065.take 12).map toRow

def r136332 := (B033.c1065.drop 12).map toRow

private theorem chunk1065_rows : B033.c1065.map toRow = r136320 ++ r136332 := rfl

def r136448 := (B033.c1066.take 12).map toRow

def r136460 := (B033.c1066.drop 12).map toRow

private theorem chunk1066_rows : B033.c1066.map toRow = r136448 ++ r136460 := rfl

def r136576 := (B033.c1067.take 12).map toRow

def r136588 := (B033.c1067.drop 12).map toRow

private theorem chunk1067_rows : B033.c1067.map toRow = r136576 ++ r136588 := rfl

def r136704 := (B033.c1068.take 12).map toRow

def r136716 := (B033.c1068.drop 12).map toRow

private theorem chunk1068_rows : B033.c1068.map toRow = r136704 ++ r136716 := rfl

def r136832 := (B033.c1069.take 12).map toRow

def r136844 := (B033.c1069.drop 12).map toRow

private theorem chunk1069_rows : B033.c1069.map toRow = r136832 ++ r136844 := rfl

def r136960 := (B033.c1070.take 12).map toRow

def r136972 := (B033.c1070.drop 12).map toRow

private theorem chunk1070_rows : B033.c1070.map toRow = r136960 ++ r136972 := rfl

def r137088 := (B033.c1071.take 12).map toRow

def r137100 := (B033.c1071.drop 12).map toRow

private theorem chunk1071_rows : B033.c1071.map toRow = r137088 ++ r137100 := rfl

def r137216 := (B033.c1072.take 12).map toRow

def r137228 := (B033.c1072.drop 12).map toRow

private theorem chunk1072_rows : B033.c1072.map toRow = r137216 ++ r137228 := rfl

def r137344 := (B033.c1073.take 12).map toRow

def r137356 := (B033.c1073.drop 12).map toRow

private theorem chunk1073_rows : B033.c1073.map toRow = r137344 ++ r137356 := rfl

def r137472 := (B033.c1074.take 12).map toRow

def r137484 := (B033.c1074.drop 12).map toRow

private theorem chunk1074_rows : B033.c1074.map toRow = r137472 ++ r137484 := rfl

def r137600 := (B033.c1075.take 12).map toRow

def r137612 := (B033.c1075.drop 12).map toRow

private theorem chunk1075_rows : B033.c1075.map toRow = r137600 ++ r137612 := rfl

def r137728 := (B033.c1076.take 12).map toRow

def r137740 := (B033.c1076.drop 12).map toRow

private theorem chunk1076_rows : B033.c1076.map toRow = r137728 ++ r137740 := rfl

def r137856 := (B033.c1077.take 12).map toRow

def r137868 := (B033.c1077.drop 12).map toRow

private theorem chunk1077_rows : B033.c1077.map toRow = r137856 ++ r137868 := rfl

def r137984 := (B033.c1078.take 12).map toRow

def r137996 := (B033.c1078.drop 12).map toRow

private theorem chunk1078_rows : B033.c1078.map toRow = r137984 ++ r137996 := rfl

def r138112 := (B033.c1079.take 12).map toRow

def r138124 := (B033.c1079.drop 12).map toRow

private theorem chunk1079_rows : B033.c1079.map toRow = r138112 ++ r138124 := rfl

def r138240 := (B033.c1080.take 12).map toRow

def r138252 := (B033.c1080.drop 12).map toRow

private theorem chunk1080_rows : B033.c1080.map toRow = r138240 ++ r138252 := rfl

def r138368 := (B033.c1081.take 12).map toRow

def r138380 := (B033.c1081.drop 12).map toRow

private theorem chunk1081_rows : B033.c1081.map toRow = r138368 ++ r138380 := rfl

def r138496 := (B033.c1082.take 12).map toRow

def r138508 := (B033.c1082.drop 12).map toRow

private theorem chunk1082_rows : B033.c1082.map toRow = r138496 ++ r138508 := rfl

def r138624 := (B033.c1083.take 12).map toRow

def r138636 := (B033.c1083.drop 12).map toRow

private theorem chunk1083_rows : B033.c1083.map toRow = r138624 ++ r138636 := rfl

def r138752 := (B033.c1084.take 12).map toRow

def r138764 := (B033.c1084.drop 12).map toRow

private theorem chunk1084_rows : B033.c1084.map toRow = r138752 ++ r138764 := rfl

def r138880 := (B033.c1085.take 12).map toRow

def r138892 := (B033.c1085.drop 12).map toRow

private theorem chunk1085_rows : B033.c1085.map toRow = r138880 ++ r138892 := rfl

def r139008 := (B033.c1086.take 12).map toRow

def r139020 := (B033.c1086.drop 12).map toRow

private theorem chunk1086_rows : B033.c1086.map toRow = r139008 ++ r139020 := rfl

def r139136 := (B033.c1087.take 12).map toRow

def r139148 := (B033.c1087.drop 12).map toRow

private theorem chunk1087_rows : B033.c1087.map toRow = r139136 ++ r139148 := rfl

def seg135168 := r135168 ++ r135262 ++ r135296 ++ r135390 ++ r135424 ++ r135518 ++ r135552 ++ r135646 ++ r135680 ++ r135774 ++ r135808 ++ r135902 ++ r135936 ++ r136030 ++ r136064 ++ r136158 ++ r136192 ++ r136286 ++ r136320

def seg136332 := r136332 ++ r136448 ++ r136460 ++ r136576 ++ r136588 ++ r136704 ++ r136716 ++ r136832 ++ r136844 ++ r136960 ++ r136972 ++ r137088 ++ r137100 ++ r137216 ++ r137228 ++ r137344 ++ r137356 ++ r137472 ++ r137484 ++ r137600 ++ r137612 ++ r137728 ++ r137740 ++ r137856 ++ r137868 ++ r137984 ++ r137996 ++ r138112 ++ r138124 ++ r138240 ++ r138252 ++ r138368 ++ r138380 ++ r138496 ++ r138508 ++ r138624 ++ r138636 ++ r138752 ++ r138764 ++ r138880 ++ r138892 ++ r139008 ++ r139020 ++ r139136 ++ r139148

theorem page33_rows : B033.arcs.map toRow = seg135168 ++ seg136332 := by
  simp only [B033.arcs, List.map_append, chunk1056_rows, chunk1057_rows, chunk1058_rows, chunk1059_rows, chunk1060_rows, chunk1061_rows, chunk1062_rows, chunk1063_rows, chunk1064_rows, chunk1065_rows, chunk1066_rows, chunk1067_rows, chunk1068_rows, chunk1069_rows, chunk1070_rows, chunk1071_rows, chunk1072_rows, chunk1073_rows, chunk1074_rows, chunk1075_rows, chunk1076_rows, chunk1077_rows, chunk1078_rows, chunk1079_rows, chunk1080_rows, chunk1081_rows, chunk1082_rows, chunk1083_rows, chunk1084_rows, chunk1085_rows, chunk1086_rows, chunk1087_rows, seg135168, seg136332, List.append_assoc]

end Zimin.F42.LabelGraph
