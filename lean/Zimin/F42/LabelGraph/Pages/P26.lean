import Zimin.Data.Full.B026
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r106496 := (B026.c0832.take 6).map toRow

def r106502 := (B026.c0832.drop 6).map toRow

private theorem chunk0832_rows : B026.c0832.map toRow = r106496 ++ r106502 := rfl

def r106624 := B026.c0833.map toRow

private theorem chunk0833_rows : B026.c0833.map toRow = r106624 := rfl

def r106752 := (B026.c0834.take 6).map toRow

def r106758 := (B026.c0834.drop 6).map toRow

private theorem chunk0834_rows : B026.c0834.map toRow = r106752 ++ r106758 := rfl

def r106880 := B026.c0835.map toRow

private theorem chunk0835_rows : B026.c0835.map toRow = r106880 := rfl

def r107008 := (B026.c0836.take 6).map toRow

def r107014 := (B026.c0836.drop 6).map toRow

private theorem chunk0836_rows : B026.c0836.map toRow = r107008 ++ r107014 := rfl

def r107136 := B026.c0837.map toRow

private theorem chunk0837_rows : B026.c0837.map toRow = r107136 := rfl

def r107264 := (B026.c0838.take 6).map toRow

def r107270 := (B026.c0838.drop 6).map toRow

private theorem chunk0838_rows : B026.c0838.map toRow = r107264 ++ r107270 := rfl

def r107392 := B026.c0839.map toRow

private theorem chunk0839_rows : B026.c0839.map toRow = r107392 := rfl

def r107520 := (B026.c0840.take 6).map toRow

def r107526 := (B026.c0840.drop 6).map toRow

private theorem chunk0840_rows : B026.c0840.map toRow = r107520 ++ r107526 := rfl

def r107648 := B026.c0841.map toRow

private theorem chunk0841_rows : B026.c0841.map toRow = r107648 := rfl

def r107776 := (B026.c0842.take 6).map toRow

def r107782 := (B026.c0842.drop 6).map toRow

private theorem chunk0842_rows : B026.c0842.map toRow = r107776 ++ r107782 := rfl

def r107904 := B026.c0843.map toRow

private theorem chunk0843_rows : B026.c0843.map toRow = r107904 := rfl

def r108032 := (B026.c0844.take 6).map toRow

def r108038 := (B026.c0844.drop 6).map toRow

private theorem chunk0844_rows : B026.c0844.map toRow = r108032 ++ r108038 := rfl

def r108160 := B026.c0845.map toRow

private theorem chunk0845_rows : B026.c0845.map toRow = r108160 := rfl

def r108288 := (B026.c0846.take 6).map toRow

def r108294 := (B026.c0846.drop 6).map toRow

private theorem chunk0846_rows : B026.c0846.map toRow = r108288 ++ r108294 := rfl

def r108416 := B026.c0847.map toRow

private theorem chunk0847_rows : B026.c0847.map toRow = r108416 := rfl

def r108544 := (B026.c0848.take 6).map toRow

def r108550 := (B026.c0848.drop 6).map toRow

private theorem chunk0848_rows : B026.c0848.map toRow = r108544 ++ r108550 := rfl

def r108672 := B026.c0849.map toRow

private theorem chunk0849_rows : B026.c0849.map toRow = r108672 := rfl

def r108800 := (B026.c0850.take 6).map toRow

def r108806 := (B026.c0850.drop 6).map toRow

private theorem chunk0850_rows : B026.c0850.map toRow = r108800 ++ r108806 := rfl

def r108928 := B026.c0851.map toRow

private theorem chunk0851_rows : B026.c0851.map toRow = r108928 := rfl

def r109056 := (B026.c0852.take 6).map toRow

def r109062 := (B026.c0852.drop 6).map toRow

private theorem chunk0852_rows : B026.c0852.map toRow = r109056 ++ r109062 := rfl

def r109184 := B026.c0853.map toRow

private theorem chunk0853_rows : B026.c0853.map toRow = r109184 := rfl

def r109312 := (B026.c0854.take 6).map toRow

def r109318 := (B026.c0854.drop 6).map toRow

private theorem chunk0854_rows : B026.c0854.map toRow = r109312 ++ r109318 := rfl

def r109440 := B026.c0855.map toRow

private theorem chunk0855_rows : B026.c0855.map toRow = r109440 := rfl

def r109568 := (B026.c0856.take 6).map toRow

def r109574 := (B026.c0856.drop 6).map toRow

private theorem chunk0856_rows : B026.c0856.map toRow = r109568 ++ r109574 := rfl

def r109696 := B026.c0857.map toRow

private theorem chunk0857_rows : B026.c0857.map toRow = r109696 := rfl

def r109824 := (B026.c0858.take 6).map toRow

def r109830 := (B026.c0858.drop 6).map toRow

private theorem chunk0858_rows : B026.c0858.map toRow = r109824 ++ r109830 := rfl

def r109952 := B026.c0859.map toRow

private theorem chunk0859_rows : B026.c0859.map toRow = r109952 := rfl

def r110080 := (B026.c0860.take 6).map toRow

def r110086 := (B026.c0860.drop 6).map toRow

private theorem chunk0860_rows : B026.c0860.map toRow = r110080 ++ r110086 := rfl

def r110208 := B026.c0861.map toRow

private theorem chunk0861_rows : B026.c0861.map toRow = r110208 := rfl

def r110336 := (B026.c0862.take 6).map toRow

def r110342 := (B026.c0862.drop 6).map toRow

private theorem chunk0862_rows : B026.c0862.map toRow = r110336 ++ r110342 := rfl

def r110464 := B026.c0863.map toRow

private theorem chunk0863_rows : B026.c0863.map toRow = r110464 := rfl

def seg106496 := r106496 ++ r106502 ++ r106624 ++ r106752 ++ r106758 ++ r106880 ++ r107008 ++ r107014 ++ r107136 ++ r107264 ++ r107270 ++ r107392 ++ r107520 ++ r107526 ++ r107648 ++ r107776 ++ r107782 ++ r107904 ++ r108032 ++ r108038 ++ r108160 ++ r108288 ++ r108294 ++ r108416 ++ r108544 ++ r108550 ++ r108672 ++ r108800 ++ r108806 ++ r108928 ++ r109056

def seg109062 := r109062 ++ r109184 ++ r109312 ++ r109318 ++ r109440 ++ r109568 ++ r109574 ++ r109696 ++ r109824 ++ r109830 ++ r109952 ++ r110080 ++ r110086 ++ r110208 ++ r110336 ++ r110342 ++ r110464

theorem page26_rows : B026.arcs.map toRow = seg106496 ++ seg109062 := by
  simp only [B026.arcs, List.map_append, chunk0832_rows, chunk0833_rows, chunk0834_rows, chunk0835_rows, chunk0836_rows, chunk0837_rows, chunk0838_rows, chunk0839_rows, chunk0840_rows, chunk0841_rows, chunk0842_rows, chunk0843_rows, chunk0844_rows, chunk0845_rows, chunk0846_rows, chunk0847_rows, chunk0848_rows, chunk0849_rows, chunk0850_rows, chunk0851_rows, chunk0852_rows, chunk0853_rows, chunk0854_rows, chunk0855_rows, chunk0856_rows, chunk0857_rows, chunk0858_rows, chunk0859_rows, chunk0860_rows, chunk0861_rows, chunk0862_rows, chunk0863_rows, seg106496, seg109062, List.append_assoc]

end Zimin.F42.LabelGraph
