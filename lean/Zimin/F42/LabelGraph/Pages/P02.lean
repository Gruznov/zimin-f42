import Zimin.Data.Full.B002
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r008192 := B002.c0064.map toRow

private theorem r008192_length : r008192.length = 128 := rfl

private theorem r008192_block : r008192.all blockOK = true := by decide +kernel

private theorem chunk0064_rows : B002.c0064.map toRow = r008192 := rfl

def r008320 := B002.c0065.map toRow

private theorem r008320_length : r008320.length = 128 := rfl

private theorem r008320_block : r008320.all blockOK = true := by decide +kernel

private theorem chunk0065_rows : B002.c0065.map toRow = r008320 := rfl

def r008448 := B002.c0066.map toRow

private theorem r008448_length : r008448.length = 128 := rfl

private theorem r008448_block : r008448.all blockOK = true := by decide +kernel

private theorem chunk0066_rows : B002.c0066.map toRow = r008448 := rfl

def r008576 := B002.c0067.map toRow

private theorem r008576_length : r008576.length = 128 := rfl

private theorem r008576_block : r008576.all blockOK = true := by decide +kernel

private theorem chunk0067_rows : B002.c0067.map toRow = r008576 := rfl

def r008704 := B002.c0068.map toRow

private theorem r008704_length : r008704.length = 128 := rfl

private theorem r008704_block : r008704.all blockOK = true := by decide +kernel

private theorem chunk0068_rows : B002.c0068.map toRow = r008704 := rfl

def r008832 := B002.c0069.map toRow

private theorem r008832_length : r008832.length = 128 := rfl

private theorem r008832_block : r008832.all blockOK = true := by decide +kernel

private theorem chunk0069_rows : B002.c0069.map toRow = r008832 := rfl

def r008960 := B002.c0070.map toRow

private theorem r008960_length : r008960.length = 128 := rfl

private theorem r008960_block : r008960.all blockOK = true := by decide +kernel

private theorem chunk0070_rows : B002.c0070.map toRow = r008960 := rfl

def r009088 := B002.c0071.map toRow

private theorem r009088_length : r009088.length = 128 := rfl

private theorem r009088_block : r009088.all blockOK = true := by decide +kernel

private theorem chunk0071_rows : B002.c0071.map toRow = r009088 := rfl

def r009216 := B002.c0072.map toRow

private theorem r009216_length : r009216.length = 128 := rfl

private theorem r009216_block : r009216.all blockOK = true := by decide +kernel

private theorem chunk0072_rows : B002.c0072.map toRow = r009216 := rfl

def r009344 := B002.c0073.map toRow

private theorem r009344_length : r009344.length = 128 := rfl

private theorem r009344_block : r009344.all blockOK = true := by decide +kernel

private theorem chunk0073_rows : B002.c0073.map toRow = r009344 := rfl

def r009472 := B002.c0074.map toRow

private theorem r009472_length : r009472.length = 128 := rfl

private theorem r009472_block : r009472.all blockOK = true := by decide +kernel

private theorem chunk0074_rows : B002.c0074.map toRow = r009472 := rfl

def r009600 := B002.c0075.map toRow

private theorem r009600_length : r009600.length = 128 := rfl

private theorem r009600_block : r009600.all blockOK = true := by decide +kernel

private theorem chunk0075_rows : B002.c0075.map toRow = r009600 := rfl

def r009728 := B002.c0076.map toRow

private theorem r009728_length : r009728.length = 128 := rfl

private theorem r009728_block : r009728.all blockOK = true := by decide +kernel

private theorem chunk0076_rows : B002.c0076.map toRow = r009728 := rfl

def r009856 := B002.c0077.map toRow

private theorem r009856_length : r009856.length = 128 := rfl

private theorem r009856_block : r009856.all blockOK = true := by decide +kernel

private theorem chunk0077_rows : B002.c0077.map toRow = r009856 := rfl

def r009984 := B002.c0078.map toRow

private theorem r009984_length : r009984.length = 128 := rfl

private theorem r009984_block : r009984.all blockOK = true := by decide +kernel

private theorem chunk0078_rows : B002.c0078.map toRow = r009984 := rfl

def r010112 := B002.c0079.map toRow

private theorem r010112_length : r010112.length = 128 := rfl

private theorem r010112_block : r010112.all blockOK = true := by decide +kernel

private theorem chunk0079_rows : B002.c0079.map toRow = r010112 := rfl

def r010240 := B002.c0080.map toRow

private theorem r010240_length : r010240.length = 128 := rfl

private theorem r010240_block : r010240.all blockOK = true := by decide +kernel

private theorem chunk0080_rows : B002.c0080.map toRow = r010240 := rfl

def r010368 := B002.c0081.map toRow

private theorem r010368_length : r010368.length = 128 := rfl

private theorem r010368_block : r010368.all blockOK = true := by decide +kernel

private theorem chunk0081_rows : B002.c0081.map toRow = r010368 := rfl

def r010496 := B002.c0082.map toRow

private theorem r010496_length : r010496.length = 128 := rfl

private theorem r010496_block : r010496.all blockOK = true := by decide +kernel

private theorem chunk0082_rows : B002.c0082.map toRow = r010496 := rfl

def r010624 := B002.c0083.map toRow

private theorem r010624_length : r010624.length = 128 := rfl

private theorem r010624_block : r010624.all blockOK = true := by decide +kernel

private theorem chunk0083_rows : B002.c0083.map toRow = r010624 := rfl

def r010752 := B002.c0084.map toRow

private theorem r010752_length : r010752.length = 128 := rfl

private theorem r010752_block : r010752.all blockOK = true := by decide +kernel

private theorem chunk0084_rows : B002.c0084.map toRow = r010752 := rfl

def r010880 := B002.c0085.map toRow

private theorem r010880_length : r010880.length = 128 := rfl

private theorem r010880_block : r010880.all blockOK = true := by decide +kernel

private theorem chunk0085_rows : B002.c0085.map toRow = r010880 := rfl

def r011008 := B002.c0086.map toRow

private theorem r011008_length : r011008.length = 128 := rfl

private theorem r011008_block : r011008.all blockOK = true := by decide +kernel

private theorem chunk0086_rows : B002.c0086.map toRow = r011008 := rfl

def r011136 := B002.c0087.map toRow

private theorem r011136_length : r011136.length = 128 := rfl

private theorem r011136_block : r011136.all blockOK = true := by decide +kernel

private theorem chunk0087_rows : B002.c0087.map toRow = r011136 := rfl

def r011264 := B002.c0088.map toRow

private theorem r011264_length : r011264.length = 128 := rfl

private theorem r011264_block : r011264.all blockOK = true := by decide +kernel

private theorem chunk0088_rows : B002.c0088.map toRow = r011264 := rfl

def r011392 := B002.c0089.map toRow

private theorem r011392_length : r011392.length = 128 := rfl

private theorem r011392_block : r011392.all blockOK = true := by decide +kernel

private theorem chunk0089_rows : B002.c0089.map toRow = r011392 := rfl

def r011520 := B002.c0090.map toRow

private theorem r011520_length : r011520.length = 128 := rfl

private theorem r011520_block : r011520.all blockOK = true := by decide +kernel

private theorem chunk0090_rows : B002.c0090.map toRow = r011520 := rfl

def r011648 := B002.c0091.map toRow

private theorem r011648_length : r011648.length = 128 := rfl

private theorem r011648_block : r011648.all blockOK = true := by decide +kernel

private theorem chunk0091_rows : B002.c0091.map toRow = r011648 := rfl

def r011776 := B002.c0092.map toRow

private theorem r011776_length : r011776.length = 128 := rfl

private theorem r011776_block : r011776.all blockOK = true := by decide +kernel

private theorem chunk0092_rows : B002.c0092.map toRow = r011776 := rfl

def r011904 := B002.c0093.map toRow

private theorem r011904_length : r011904.length = 128 := rfl

private theorem r011904_block : r011904.all blockOK = true := by decide +kernel

private theorem chunk0093_rows : B002.c0093.map toRow = r011904 := rfl

def r012032 := B002.c0094.map toRow

private theorem r012032_length : r012032.length = 128 := rfl

private theorem r012032_block : r012032.all blockOK = true := by decide +kernel

private theorem chunk0094_rows : B002.c0094.map toRow = r012032 := rfl

def r012160 := B002.c0095.map toRow

private theorem r012160_length : r012160.length = 128 := rfl

private theorem r012160_block : r012160.all blockOK = true := by decide +kernel

private theorem chunk0095_rows : B002.c0095.map toRow = r012160 := rfl

def seg008192 := r008192 ++ r008320 ++ r008448 ++ r008576 ++ r008704 ++ r008832 ++ r008960 ++ r009088 ++ r009216 ++ r009344 ++ r009472 ++ r009600 ++ r009728 ++ r009856 ++ r009984 ++ r010112 ++ r010240 ++ r010368 ++ r010496 ++ r010624 ++ r010752 ++ r010880 ++ r011008 ++ r011136 ++ r011264 ++ r011392 ++ r011520 ++ r011648 ++ r011776 ++ r011904 ++ r012032 ++ r012160

theorem seg008192_length : seg008192.length = 4096 := by
  simp only [seg008192, List.length_append, r008192_length, r008320_length, r008448_length, r008576_length, r008704_length, r008832_length, r008960_length, r009088_length, r009216_length, r009344_length, r009472_length, r009600_length, r009728_length, r009856_length, r009984_length, r010112_length, r010240_length, r010368_length, r010496_length, r010624_length, r010752_length, r010880_length, r011008_length, r011136_length, r011264_length, r011392_length, r011520_length, r011648_length, r011776_length, r011904_length, r012032_length, r012160_length, Nat.reduceAdd]

theorem seg008192_block : seg008192.all blockOK = true := by
  simp only [seg008192, List.all_append, r008192_block, r008320_block, r008448_block, r008576_block, r008704_block, r008832_block, r008960_block, r009088_block, r009216_block, r009344_block, r009472_block, r009600_block, r009728_block, r009856_block, r009984_block, r010112_block, r010240_block, r010368_block, r010496_block, r010624_block, r010752_block, r010880_block, r011008_block, r011136_block, r011264_block, r011392_block, r011520_block, r011648_block, r011776_block, r011904_block, r012032_block, r012160_block, Bool.and_true]

theorem page02_rows : B002.arcs.map toRow = seg008192 := by
  simp only [B002.arcs, List.map_append, chunk0064_rows, chunk0065_rows, chunk0066_rows, chunk0067_rows, chunk0068_rows, chunk0069_rows, chunk0070_rows, chunk0071_rows, chunk0072_rows, chunk0073_rows, chunk0074_rows, chunk0075_rows, chunk0076_rows, chunk0077_rows, chunk0078_rows, chunk0079_rows, chunk0080_rows, chunk0081_rows, chunk0082_rows, chunk0083_rows, chunk0084_rows, chunk0085_rows, chunk0086_rows, chunk0087_rows, chunk0088_rows, chunk0089_rows, chunk0090_rows, chunk0091_rows, chunk0092_rows, chunk0093_rows, chunk0094_rows, chunk0095_rows, seg008192, List.append_assoc]

end Zimin.F42.LabelGraph
