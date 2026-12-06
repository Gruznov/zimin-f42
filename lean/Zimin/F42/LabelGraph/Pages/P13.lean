import Zimin.Data.Full.B013
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r053248 := B013.c0416.map toRow

private theorem r053248_length : r053248.length = 128 := rfl

private theorem r053248_block : r053248.all blockOK = true := by decide +kernel

private theorem chunk0416_rows : B013.c0416.map toRow = r053248 := rfl

def r053376 := B013.c0417.map toRow

private theorem r053376_length : r053376.length = 128 := rfl

private theorem r053376_block : r053376.all blockOK = true := by decide +kernel

private theorem chunk0417_rows : B013.c0417.map toRow = r053376 := rfl

def r053504 := B013.c0418.map toRow

private theorem r053504_length : r053504.length = 128 := rfl

private theorem r053504_block : r053504.all blockOK = true := by decide +kernel

private theorem chunk0418_rows : B013.c0418.map toRow = r053504 := rfl

def r053632 := B013.c0419.map toRow

private theorem r053632_length : r053632.length = 128 := rfl

private theorem r053632_block : r053632.all blockOK = true := by decide +kernel

private theorem chunk0419_rows : B013.c0419.map toRow = r053632 := rfl

def r053760 := B013.c0420.map toRow

private theorem r053760_length : r053760.length = 128 := rfl

private theorem r053760_block : r053760.all blockOK = true := by decide +kernel

private theorem chunk0420_rows : B013.c0420.map toRow = r053760 := rfl

def r053888 := B013.c0421.map toRow

private theorem r053888_length : r053888.length = 128 := rfl

private theorem r053888_block : r053888.all blockOK = true := by decide +kernel

private theorem chunk0421_rows : B013.c0421.map toRow = r053888 := rfl

def r054016 := B013.c0422.map toRow

private theorem r054016_length : r054016.length = 128 := rfl

private theorem r054016_block : r054016.all blockOK = true := by decide +kernel

private theorem chunk0422_rows : B013.c0422.map toRow = r054016 := rfl

def r054144 := B013.c0423.map toRow

private theorem r054144_length : r054144.length = 128 := rfl

private theorem r054144_block : r054144.all blockOK = true := by decide +kernel

private theorem chunk0423_rows : B013.c0423.map toRow = r054144 := rfl

def r054272 := B013.c0424.map toRow

private theorem r054272_length : r054272.length = 128 := rfl

private theorem r054272_block : r054272.all blockOK = true := by decide +kernel

private theorem chunk0424_rows : B013.c0424.map toRow = r054272 := rfl

def r054400 := B013.c0425.map toRow

private theorem r054400_length : r054400.length = 128 := rfl

private theorem r054400_block : r054400.all blockOK = true := by decide +kernel

private theorem chunk0425_rows : B013.c0425.map toRow = r054400 := rfl

def r054528 := B013.c0426.map toRow

private theorem r054528_length : r054528.length = 128 := rfl

private theorem r054528_block : r054528.all blockOK = true := by decide +kernel

private theorem chunk0426_rows : B013.c0426.map toRow = r054528 := rfl

def r054656 := B013.c0427.map toRow

private theorem r054656_length : r054656.length = 128 := rfl

private theorem r054656_block : r054656.all blockOK = true := by decide +kernel

private theorem chunk0427_rows : B013.c0427.map toRow = r054656 := rfl

def r054784 := B013.c0428.map toRow

private theorem r054784_length : r054784.length = 128 := rfl

private theorem r054784_block : r054784.all blockOK = true := by decide +kernel

private theorem chunk0428_rows : B013.c0428.map toRow = r054784 := rfl

def r054912 := B013.c0429.map toRow

private theorem r054912_length : r054912.length = 128 := rfl

private theorem r054912_block : r054912.all blockOK = true := by decide +kernel

private theorem chunk0429_rows : B013.c0429.map toRow = r054912 := rfl

def r055040 := B013.c0430.map toRow

private theorem r055040_length : r055040.length = 128 := rfl

private theorem r055040_block : r055040.all blockOK = true := by decide +kernel

private theorem chunk0430_rows : B013.c0430.map toRow = r055040 := rfl

def r055168 := B013.c0431.map toRow

private theorem r055168_length : r055168.length = 128 := rfl

private theorem r055168_block : r055168.all blockOK = true := by decide +kernel

private theorem chunk0431_rows : B013.c0431.map toRow = r055168 := rfl

def r055296 := B013.c0432.map toRow

private theorem r055296_length : r055296.length = 128 := rfl

private theorem r055296_block : r055296.all blockOK = true := by decide +kernel

private theorem chunk0432_rows : B013.c0432.map toRow = r055296 := rfl

def r055424 := B013.c0433.map toRow

private theorem r055424_length : r055424.length = 128 := rfl

private theorem r055424_block : r055424.all blockOK = true := by decide +kernel

private theorem chunk0433_rows : B013.c0433.map toRow = r055424 := rfl

def r055552 := B013.c0434.map toRow

private theorem r055552_length : r055552.length = 128 := rfl

private theorem r055552_block : r055552.all blockOK = true := by decide +kernel

private theorem chunk0434_rows : B013.c0434.map toRow = r055552 := rfl

def r055680 := B013.c0435.map toRow

private theorem r055680_length : r055680.length = 128 := rfl

private theorem r055680_block : r055680.all blockOK = true := by decide +kernel

private theorem chunk0435_rows : B013.c0435.map toRow = r055680 := rfl

def r055808 := (B013.c0436.take 6).map toRow

private theorem r055808_length : r055808.length = 6 := rfl

private theorem r055808_block : r055808.all blockOK = true := by decide +kernel

def r055814 := (B013.c0436.drop 6).map toRow

private theorem chunk0436_rows : B013.c0436.map toRow = r055808 ++ r055814 := rfl

def r055936 := B013.c0437.map toRow

private theorem chunk0437_rows : B013.c0437.map toRow = r055936 := rfl

def r056064 := (B013.c0438.take 6).map toRow

def r056070 := (B013.c0438.drop 6).map toRow

private theorem chunk0438_rows : B013.c0438.map toRow = r056064 ++ r056070 := rfl

def r056192 := B013.c0439.map toRow

private theorem chunk0439_rows : B013.c0439.map toRow = r056192 := rfl

def r056320 := (B013.c0440.take 6).map toRow

def r056326 := (B013.c0440.drop 6).map toRow

private theorem chunk0440_rows : B013.c0440.map toRow = r056320 ++ r056326 := rfl

def r056448 := B013.c0441.map toRow

private theorem chunk0441_rows : B013.c0441.map toRow = r056448 := rfl

def r056576 := (B013.c0442.take 6).map toRow

def r056582 := (B013.c0442.drop 6).map toRow

private theorem chunk0442_rows : B013.c0442.map toRow = r056576 ++ r056582 := rfl

def r056704 := B013.c0443.map toRow

private theorem chunk0443_rows : B013.c0443.map toRow = r056704 := rfl

def r056832 := (B013.c0444.take 6).map toRow

def r056838 := (B013.c0444.drop 6).map toRow

private theorem chunk0444_rows : B013.c0444.map toRow = r056832 ++ r056838 := rfl

def r056960 := B013.c0445.map toRow

private theorem chunk0445_rows : B013.c0445.map toRow = r056960 := rfl

def r057088 := (B013.c0446.take 6).map toRow

def r057094 := (B013.c0446.drop 6).map toRow

private theorem chunk0446_rows : B013.c0446.map toRow = r057088 ++ r057094 := rfl

def r057216 := B013.c0447.map toRow

private theorem chunk0447_rows : B013.c0447.map toRow = r057216 := rfl

def seg053248 := r053248 ++ r053376 ++ r053504 ++ r053632 ++ r053760 ++ r053888 ++ r054016 ++ r054144 ++ r054272 ++ r054400 ++ r054528 ++ r054656 ++ r054784 ++ r054912 ++ r055040 ++ r055168 ++ r055296 ++ r055424 ++ r055552 ++ r055680 ++ r055808

theorem seg053248_length : seg053248.length = 2566 := by
  simp only [seg053248, List.length_append, r053248_length, r053376_length, r053504_length, r053632_length, r053760_length, r053888_length, r054016_length, r054144_length, r054272_length, r054400_length, r054528_length, r054656_length, r054784_length, r054912_length, r055040_length, r055168_length, r055296_length, r055424_length, r055552_length, r055680_length, r055808_length, Nat.reduceAdd]

theorem seg053248_block : seg053248.all blockOK = true := by
  simp only [seg053248, List.all_append, r053248_block, r053376_block, r053504_block, r053632_block, r053760_block, r053888_block, r054016_block, r054144_block, r054272_block, r054400_block, r054528_block, r054656_block, r054784_block, r054912_block, r055040_block, r055168_block, r055296_block, r055424_block, r055552_block, r055680_block, r055808_block, Bool.and_true]

def seg055814 := r055814 ++ r055936 ++ r056064 ++ r056070 ++ r056192 ++ r056320 ++ r056326 ++ r056448 ++ r056576 ++ r056582 ++ r056704 ++ r056832 ++ r056838 ++ r056960 ++ r057088 ++ r057094 ++ r057216

theorem page13_rows : B013.arcs.map toRow = seg053248 ++ seg055814 := by
  simp only [B013.arcs, List.map_append, chunk0416_rows, chunk0417_rows, chunk0418_rows, chunk0419_rows, chunk0420_rows, chunk0421_rows, chunk0422_rows, chunk0423_rows, chunk0424_rows, chunk0425_rows, chunk0426_rows, chunk0427_rows, chunk0428_rows, chunk0429_rows, chunk0430_rows, chunk0431_rows, chunk0432_rows, chunk0433_rows, chunk0434_rows, chunk0435_rows, chunk0436_rows, chunk0437_rows, chunk0438_rows, chunk0439_rows, chunk0440_rows, chunk0441_rows, chunk0442_rows, chunk0443_rows, chunk0444_rows, chunk0445_rows, chunk0446_rows, chunk0447_rows, seg053248, seg055814, List.append_assoc]

end Zimin.F42.LabelGraph
