import Zimin.Data.Full.B008
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r032768 := B008.c0256.map toRow

private theorem r032768_length : r032768.length = 128 := rfl

private theorem r032768_block : r032768.all blockOK = true := by decide +kernel

private theorem chunk0256_rows : B008.c0256.map toRow = r032768 := rfl

def r032896 := B008.c0257.map toRow

private theorem r032896_length : r032896.length = 128 := rfl

private theorem r032896_block : r032896.all blockOK = true := by decide +kernel

private theorem chunk0257_rows : B008.c0257.map toRow = r032896 := rfl

def r033024 := B008.c0258.map toRow

private theorem r033024_length : r033024.length = 128 := rfl

private theorem r033024_block : r033024.all blockOK = true := by decide +kernel

private theorem chunk0258_rows : B008.c0258.map toRow = r033024 := rfl

def r033152 := B008.c0259.map toRow

private theorem r033152_length : r033152.length = 128 := rfl

private theorem r033152_block : r033152.all blockOK = true := by decide +kernel

private theorem chunk0259_rows : B008.c0259.map toRow = r033152 := rfl

def r033280 := B008.c0260.map toRow

private theorem r033280_length : r033280.length = 128 := rfl

private theorem r033280_block : r033280.all blockOK = true := by decide +kernel

private theorem chunk0260_rows : B008.c0260.map toRow = r033280 := rfl

def r033408 := B008.c0261.map toRow

private theorem r033408_length : r033408.length = 128 := rfl

private theorem r033408_block : r033408.all blockOK = true := by decide +kernel

private theorem chunk0261_rows : B008.c0261.map toRow = r033408 := rfl

def r033536 := B008.c0262.map toRow

private theorem r033536_length : r033536.length = 128 := rfl

private theorem r033536_block : r033536.all blockOK = true := by decide +kernel

private theorem chunk0262_rows : B008.c0262.map toRow = r033536 := rfl

def r033664 := B008.c0263.map toRow

private theorem r033664_length : r033664.length = 128 := rfl

private theorem r033664_block : r033664.all blockOK = true := by decide +kernel

private theorem chunk0263_rows : B008.c0263.map toRow = r033664 := rfl

def r033792 := B008.c0264.map toRow

private theorem r033792_length : r033792.length = 128 := rfl

private theorem r033792_block : r033792.all blockOK = true := by decide +kernel

private theorem chunk0264_rows : B008.c0264.map toRow = r033792 := rfl

def r033920 := B008.c0265.map toRow

private theorem r033920_length : r033920.length = 128 := rfl

private theorem r033920_block : r033920.all blockOK = true := by decide +kernel

private theorem chunk0265_rows : B008.c0265.map toRow = r033920 := rfl

def r034048 := B008.c0266.map toRow

private theorem r034048_length : r034048.length = 128 := rfl

private theorem r034048_block : r034048.all blockOK = true := by decide +kernel

private theorem chunk0266_rows : B008.c0266.map toRow = r034048 := rfl

def r034176 := B008.c0267.map toRow

private theorem r034176_length : r034176.length = 128 := rfl

private theorem r034176_block : r034176.all blockOK = true := by decide +kernel

private theorem chunk0267_rows : B008.c0267.map toRow = r034176 := rfl

def r034304 := B008.c0268.map toRow

private theorem r034304_length : r034304.length = 128 := rfl

private theorem r034304_block : r034304.all blockOK = true := by decide +kernel

private theorem chunk0268_rows : B008.c0268.map toRow = r034304 := rfl

def r034432 := B008.c0269.map toRow

private theorem r034432_length : r034432.length = 128 := rfl

private theorem r034432_block : r034432.all blockOK = true := by decide +kernel

private theorem chunk0269_rows : B008.c0269.map toRow = r034432 := rfl

def r034560 := B008.c0270.map toRow

private theorem r034560_length : r034560.length = 128 := rfl

private theorem r034560_block : r034560.all blockOK = true := by decide +kernel

private theorem chunk0270_rows : B008.c0270.map toRow = r034560 := rfl

def r034688 := B008.c0271.map toRow

private theorem r034688_length : r034688.length = 128 := rfl

private theorem r034688_block : r034688.all blockOK = true := by decide +kernel

private theorem chunk0271_rows : B008.c0271.map toRow = r034688 := rfl

def r034816 := B008.c0272.map toRow

private theorem r034816_length : r034816.length = 128 := rfl

private theorem r034816_block : r034816.all blockOK = true := by decide +kernel

private theorem chunk0272_rows : B008.c0272.map toRow = r034816 := rfl

def r034944 := B008.c0273.map toRow

private theorem r034944_length : r034944.length = 128 := rfl

private theorem r034944_block : r034944.all blockOK = true := by decide +kernel

private theorem chunk0273_rows : B008.c0273.map toRow = r034944 := rfl

def r035072 := B008.c0274.map toRow

private theorem r035072_length : r035072.length = 128 := rfl

private theorem r035072_block : r035072.all blockOK = true := by decide +kernel

private theorem chunk0274_rows : B008.c0274.map toRow = r035072 := rfl

def r035200 := B008.c0275.map toRow

private theorem r035200_length : r035200.length = 128 := rfl

private theorem r035200_block : r035200.all blockOK = true := by decide +kernel

private theorem chunk0275_rows : B008.c0275.map toRow = r035200 := rfl

def r035328 := B008.c0276.map toRow

private theorem r035328_length : r035328.length = 128 := rfl

private theorem r035328_block : r035328.all blockOK = true := by decide +kernel

private theorem chunk0276_rows : B008.c0276.map toRow = r035328 := rfl

def r035456 := B008.c0277.map toRow

private theorem r035456_length : r035456.length = 128 := rfl

private theorem r035456_block : r035456.all blockOK = true := by decide +kernel

private theorem chunk0277_rows : B008.c0277.map toRow = r035456 := rfl

def r035584 := B008.c0278.map toRow

private theorem r035584_length : r035584.length = 128 := rfl

private theorem r035584_block : r035584.all blockOK = true := by decide +kernel

private theorem chunk0278_rows : B008.c0278.map toRow = r035584 := rfl

def r035712 := B008.c0279.map toRow

private theorem r035712_length : r035712.length = 128 := rfl

private theorem r035712_block : r035712.all blockOK = true := by decide +kernel

private theorem chunk0279_rows : B008.c0279.map toRow = r035712 := rfl

def r035840 := B008.c0280.map toRow

private theorem r035840_length : r035840.length = 128 := rfl

private theorem r035840_block : r035840.all blockOK = true := by decide +kernel

private theorem chunk0280_rows : B008.c0280.map toRow = r035840 := rfl

def r035968 := B008.c0281.map toRow

private theorem r035968_length : r035968.length = 128 := rfl

private theorem r035968_block : r035968.all blockOK = true := by decide +kernel

private theorem chunk0281_rows : B008.c0281.map toRow = r035968 := rfl

def r036096 := B008.c0282.map toRow

private theorem r036096_length : r036096.length = 128 := rfl

private theorem r036096_block : r036096.all blockOK = true := by decide +kernel

private theorem chunk0282_rows : B008.c0282.map toRow = r036096 := rfl

def r036224 := B008.c0283.map toRow

private theorem r036224_length : r036224.length = 128 := rfl

private theorem r036224_block : r036224.all blockOK = true := by decide +kernel

private theorem chunk0283_rows : B008.c0283.map toRow = r036224 := rfl

def r036352 := B008.c0284.map toRow

private theorem r036352_length : r036352.length = 128 := rfl

private theorem r036352_block : r036352.all blockOK = true := by decide +kernel

private theorem chunk0284_rows : B008.c0284.map toRow = r036352 := rfl

def r036480 := B008.c0285.map toRow

private theorem r036480_length : r036480.length = 128 := rfl

private theorem r036480_block : r036480.all blockOK = true := by decide +kernel

private theorem chunk0285_rows : B008.c0285.map toRow = r036480 := rfl

def r036608 := B008.c0286.map toRow

private theorem r036608_length : r036608.length = 128 := rfl

private theorem r036608_block : r036608.all blockOK = true := by decide +kernel

private theorem chunk0286_rows : B008.c0286.map toRow = r036608 := rfl

def r036736 := B008.c0287.map toRow

private theorem r036736_length : r036736.length = 128 := rfl

private theorem r036736_block : r036736.all blockOK = true := by decide +kernel

private theorem chunk0287_rows : B008.c0287.map toRow = r036736 := rfl

def seg032768 := r032768 ++ r032896 ++ r033024 ++ r033152 ++ r033280 ++ r033408 ++ r033536 ++ r033664 ++ r033792 ++ r033920 ++ r034048 ++ r034176 ++ r034304 ++ r034432 ++ r034560 ++ r034688 ++ r034816 ++ r034944 ++ r035072 ++ r035200 ++ r035328 ++ r035456 ++ r035584 ++ r035712 ++ r035840 ++ r035968 ++ r036096 ++ r036224 ++ r036352 ++ r036480 ++ r036608 ++ r036736

theorem seg032768_length : seg032768.length = 4096 := by
  simp only [seg032768, List.length_append, r032768_length, r032896_length, r033024_length, r033152_length, r033280_length, r033408_length, r033536_length, r033664_length, r033792_length, r033920_length, r034048_length, r034176_length, r034304_length, r034432_length, r034560_length, r034688_length, r034816_length, r034944_length, r035072_length, r035200_length, r035328_length, r035456_length, r035584_length, r035712_length, r035840_length, r035968_length, r036096_length, r036224_length, r036352_length, r036480_length, r036608_length, r036736_length, Nat.reduceAdd]

theorem seg032768_block : seg032768.all blockOK = true := by
  simp only [seg032768, List.all_append, r032768_block, r032896_block, r033024_block, r033152_block, r033280_block, r033408_block, r033536_block, r033664_block, r033792_block, r033920_block, r034048_block, r034176_block, r034304_block, r034432_block, r034560_block, r034688_block, r034816_block, r034944_block, r035072_block, r035200_block, r035328_block, r035456_block, r035584_block, r035712_block, r035840_block, r035968_block, r036096_block, r036224_block, r036352_block, r036480_block, r036608_block, r036736_block, Bool.and_true]

theorem page08_rows : B008.arcs.map toRow = seg032768 := by
  simp only [B008.arcs, List.map_append, chunk0256_rows, chunk0257_rows, chunk0258_rows, chunk0259_rows, chunk0260_rows, chunk0261_rows, chunk0262_rows, chunk0263_rows, chunk0264_rows, chunk0265_rows, chunk0266_rows, chunk0267_rows, chunk0268_rows, chunk0269_rows, chunk0270_rows, chunk0271_rows, chunk0272_rows, chunk0273_rows, chunk0274_rows, chunk0275_rows, chunk0276_rows, chunk0277_rows, chunk0278_rows, chunk0279_rows, chunk0280_rows, chunk0281_rows, chunk0282_rows, chunk0283_rows, chunk0284_rows, chunk0285_rows, chunk0286_rows, chunk0287_rows, seg032768, List.append_assoc]

end Zimin.F42.LabelGraph
