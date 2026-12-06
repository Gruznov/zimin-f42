import Zimin.Data.Full.B010
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r040960 := B010.c0320.map toRow

private theorem r040960_length : r040960.length = 128 := rfl

private theorem r040960_block : r040960.all blockOK = true := by decide +kernel

private theorem chunk0320_rows : B010.c0320.map toRow = r040960 := rfl

def r041088 := B010.c0321.map toRow

private theorem r041088_length : r041088.length = 128 := rfl

private theorem r041088_block : r041088.all blockOK = true := by decide +kernel

private theorem chunk0321_rows : B010.c0321.map toRow = r041088 := rfl

def r041216 := B010.c0322.map toRow

private theorem r041216_length : r041216.length = 128 := rfl

private theorem r041216_block : r041216.all blockOK = true := by decide +kernel

private theorem chunk0322_rows : B010.c0322.map toRow = r041216 := rfl

def r041344 := B010.c0323.map toRow

private theorem r041344_length : r041344.length = 128 := rfl

private theorem r041344_block : r041344.all blockOK = true := by decide +kernel

private theorem chunk0323_rows : B010.c0323.map toRow = r041344 := rfl

def r041472 := B010.c0324.map toRow

private theorem r041472_length : r041472.length = 128 := rfl

private theorem r041472_block : r041472.all blockOK = true := by decide +kernel

private theorem chunk0324_rows : B010.c0324.map toRow = r041472 := rfl

def r041600 := B010.c0325.map toRow

private theorem r041600_length : r041600.length = 128 := rfl

private theorem r041600_block : r041600.all blockOK = true := by decide +kernel

private theorem chunk0325_rows : B010.c0325.map toRow = r041600 := rfl

def r041728 := B010.c0326.map toRow

private theorem r041728_length : r041728.length = 128 := rfl

private theorem r041728_block : r041728.all blockOK = true := by decide +kernel

private theorem chunk0326_rows : B010.c0326.map toRow = r041728 := rfl

def r041856 := B010.c0327.map toRow

private theorem r041856_length : r041856.length = 128 := rfl

private theorem r041856_block : r041856.all blockOK = true := by decide +kernel

private theorem chunk0327_rows : B010.c0327.map toRow = r041856 := rfl

def r041984 := B010.c0328.map toRow

private theorem r041984_length : r041984.length = 128 := rfl

private theorem r041984_block : r041984.all blockOK = true := by decide +kernel

private theorem chunk0328_rows : B010.c0328.map toRow = r041984 := rfl

def r042112 := B010.c0329.map toRow

private theorem r042112_length : r042112.length = 128 := rfl

private theorem r042112_block : r042112.all blockOK = true := by decide +kernel

private theorem chunk0329_rows : B010.c0329.map toRow = r042112 := rfl

def r042240 := B010.c0330.map toRow

private theorem r042240_length : r042240.length = 128 := rfl

private theorem r042240_block : r042240.all blockOK = true := by decide +kernel

private theorem chunk0330_rows : B010.c0330.map toRow = r042240 := rfl

def r042368 := B010.c0331.map toRow

private theorem r042368_length : r042368.length = 128 := rfl

private theorem r042368_block : r042368.all blockOK = true := by decide +kernel

private theorem chunk0331_rows : B010.c0331.map toRow = r042368 := rfl

def r042496 := B010.c0332.map toRow

private theorem r042496_length : r042496.length = 128 := rfl

private theorem r042496_block : r042496.all blockOK = true := by decide +kernel

private theorem chunk0332_rows : B010.c0332.map toRow = r042496 := rfl

def r042624 := B010.c0333.map toRow

private theorem r042624_length : r042624.length = 128 := rfl

private theorem r042624_block : r042624.all blockOK = true := by decide +kernel

private theorem chunk0333_rows : B010.c0333.map toRow = r042624 := rfl

def r042752 := B010.c0334.map toRow

private theorem r042752_length : r042752.length = 128 := rfl

private theorem r042752_block : r042752.all blockOK = true := by decide +kernel

private theorem chunk0334_rows : B010.c0334.map toRow = r042752 := rfl

def r042880 := B010.c0335.map toRow

private theorem r042880_length : r042880.length = 128 := rfl

private theorem r042880_block : r042880.all blockOK = true := by decide +kernel

private theorem chunk0335_rows : B010.c0335.map toRow = r042880 := rfl

def r043008 := B010.c0336.map toRow

private theorem r043008_length : r043008.length = 128 := rfl

private theorem r043008_block : r043008.all blockOK = true := by decide +kernel

private theorem chunk0336_rows : B010.c0336.map toRow = r043008 := rfl

def r043136 := B010.c0337.map toRow

private theorem r043136_length : r043136.length = 128 := rfl

private theorem r043136_block : r043136.all blockOK = true := by decide +kernel

private theorem chunk0337_rows : B010.c0337.map toRow = r043136 := rfl

def r043264 := B010.c0338.map toRow

private theorem r043264_length : r043264.length = 128 := rfl

private theorem r043264_block : r043264.all blockOK = true := by decide +kernel

private theorem chunk0338_rows : B010.c0338.map toRow = r043264 := rfl

def r043392 := B010.c0339.map toRow

private theorem r043392_length : r043392.length = 128 := rfl

private theorem r043392_block : r043392.all blockOK = true := by decide +kernel

private theorem chunk0339_rows : B010.c0339.map toRow = r043392 := rfl

def r043520 := B010.c0340.map toRow

private theorem r043520_length : r043520.length = 128 := rfl

private theorem r043520_block : r043520.all blockOK = true := by decide +kernel

private theorem chunk0340_rows : B010.c0340.map toRow = r043520 := rfl

def r043648 := B010.c0341.map toRow

private theorem r043648_length : r043648.length = 128 := rfl

private theorem r043648_block : r043648.all blockOK = true := by decide +kernel

private theorem chunk0341_rows : B010.c0341.map toRow = r043648 := rfl

def r043776 := B010.c0342.map toRow

private theorem r043776_length : r043776.length = 128 := rfl

private theorem r043776_block : r043776.all blockOK = true := by decide +kernel

private theorem chunk0342_rows : B010.c0342.map toRow = r043776 := rfl

def r043904 := B010.c0343.map toRow

private theorem r043904_length : r043904.length = 128 := rfl

private theorem r043904_block : r043904.all blockOK = true := by decide +kernel

private theorem chunk0343_rows : B010.c0343.map toRow = r043904 := rfl

def r044032 := B010.c0344.map toRow

private theorem r044032_length : r044032.length = 128 := rfl

private theorem r044032_block : r044032.all blockOK = true := by decide +kernel

private theorem chunk0344_rows : B010.c0344.map toRow = r044032 := rfl

def r044160 := B010.c0345.map toRow

private theorem r044160_length : r044160.length = 128 := rfl

private theorem r044160_block : r044160.all blockOK = true := by decide +kernel

private theorem chunk0345_rows : B010.c0345.map toRow = r044160 := rfl

def r044288 := B010.c0346.map toRow

private theorem r044288_length : r044288.length = 128 := rfl

private theorem r044288_block : r044288.all blockOK = true := by decide +kernel

private theorem chunk0346_rows : B010.c0346.map toRow = r044288 := rfl

def r044416 := B010.c0347.map toRow

private theorem r044416_length : r044416.length = 128 := rfl

private theorem r044416_block : r044416.all blockOK = true := by decide +kernel

private theorem chunk0347_rows : B010.c0347.map toRow = r044416 := rfl

def r044544 := B010.c0348.map toRow

private theorem r044544_length : r044544.length = 128 := rfl

private theorem r044544_block : r044544.all blockOK = true := by decide +kernel

private theorem chunk0348_rows : B010.c0348.map toRow = r044544 := rfl

def r044672 := B010.c0349.map toRow

private theorem r044672_length : r044672.length = 128 := rfl

private theorem r044672_block : r044672.all blockOK = true := by decide +kernel

private theorem chunk0349_rows : B010.c0349.map toRow = r044672 := rfl

def r044800 := B010.c0350.map toRow

private theorem r044800_length : r044800.length = 128 := rfl

private theorem r044800_block : r044800.all blockOK = true := by decide +kernel

private theorem chunk0350_rows : B010.c0350.map toRow = r044800 := rfl

def r044928 := B010.c0351.map toRow

private theorem r044928_length : r044928.length = 128 := rfl

private theorem r044928_block : r044928.all blockOK = true := by decide +kernel

private theorem chunk0351_rows : B010.c0351.map toRow = r044928 := rfl

def seg040960 := r040960 ++ r041088 ++ r041216 ++ r041344 ++ r041472 ++ r041600 ++ r041728 ++ r041856 ++ r041984 ++ r042112 ++ r042240 ++ r042368 ++ r042496 ++ r042624 ++ r042752 ++ r042880 ++ r043008 ++ r043136 ++ r043264 ++ r043392 ++ r043520 ++ r043648 ++ r043776 ++ r043904 ++ r044032 ++ r044160 ++ r044288 ++ r044416 ++ r044544 ++ r044672 ++ r044800 ++ r044928

theorem seg040960_length : seg040960.length = 4096 := by
  simp only [seg040960, List.length_append, r040960_length, r041088_length, r041216_length, r041344_length, r041472_length, r041600_length, r041728_length, r041856_length, r041984_length, r042112_length, r042240_length, r042368_length, r042496_length, r042624_length, r042752_length, r042880_length, r043008_length, r043136_length, r043264_length, r043392_length, r043520_length, r043648_length, r043776_length, r043904_length, r044032_length, r044160_length, r044288_length, r044416_length, r044544_length, r044672_length, r044800_length, r044928_length, Nat.reduceAdd]

theorem seg040960_block : seg040960.all blockOK = true := by
  simp only [seg040960, List.all_append, r040960_block, r041088_block, r041216_block, r041344_block, r041472_block, r041600_block, r041728_block, r041856_block, r041984_block, r042112_block, r042240_block, r042368_block, r042496_block, r042624_block, r042752_block, r042880_block, r043008_block, r043136_block, r043264_block, r043392_block, r043520_block, r043648_block, r043776_block, r043904_block, r044032_block, r044160_block, r044288_block, r044416_block, r044544_block, r044672_block, r044800_block, r044928_block, Bool.and_true]

theorem page10_rows : B010.arcs.map toRow = seg040960 := by
  simp only [B010.arcs, List.map_append, chunk0320_rows, chunk0321_rows, chunk0322_rows, chunk0323_rows, chunk0324_rows, chunk0325_rows, chunk0326_rows, chunk0327_rows, chunk0328_rows, chunk0329_rows, chunk0330_rows, chunk0331_rows, chunk0332_rows, chunk0333_rows, chunk0334_rows, chunk0335_rows, chunk0336_rows, chunk0337_rows, chunk0338_rows, chunk0339_rows, chunk0340_rows, chunk0341_rows, chunk0342_rows, chunk0343_rows, chunk0344_rows, chunk0345_rows, chunk0346_rows, chunk0347_rows, chunk0348_rows, chunk0349_rows, chunk0350_rows, chunk0351_rows, seg040960, List.append_assoc]

end Zimin.F42.LabelGraph
