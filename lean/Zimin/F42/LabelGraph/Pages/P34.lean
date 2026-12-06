import Zimin.Data.Full.B034
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r139264 := (B034.c1088.take 12).map toRow

def r139276 := (B034.c1088.drop 12).map toRow

private theorem chunk1088_rows : B034.c1088.map toRow = r139264 ++ r139276 := rfl

def r139392 := (B034.c1089.take 12).map toRow

def r139404 := (B034.c1089.drop 12).map toRow

private theorem chunk1089_rows : B034.c1089.map toRow = r139392 ++ r139404 := rfl

def r139520 := (B034.c1090.take 12).map toRow

def r139532 := (B034.c1090.drop 12).map toRow

private theorem chunk1090_rows : B034.c1090.map toRow = r139520 ++ r139532 := rfl

def r139648 := (B034.c1091.take 12).map toRow

def r139660 := (B034.c1091.drop 12).map toRow

private theorem chunk1091_rows : B034.c1091.map toRow = r139648 ++ r139660 := rfl

def r139776 := (B034.c1092.take 12).map toRow

def r139788 := (B034.c1092.drop 12).map toRow

private theorem chunk1092_rows : B034.c1092.map toRow = r139776 ++ r139788 := rfl

def seg139264 := r139264 ++ r139276 ++ r139392 ++ r139404 ++ r139520 ++ r139532 ++ r139648 ++ r139660 ++ r139776 ++ r139788

theorem page34_rows : B034.arcs.map toRow = seg139264 := by
  simp only [B034.arcs, List.map_append, chunk1088_rows, chunk1089_rows, chunk1090_rows, chunk1091_rows, chunk1092_rows, seg139264, List.append_assoc]

end Zimin.F42.LabelGraph
