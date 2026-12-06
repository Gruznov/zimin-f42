import Zimin.Data.Full.B004
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r016384 := B004.c0128.map toRow

private theorem r016384_length : r016384.length = 128 := rfl

private theorem r016384_block : r016384.all blockOK = true := by decide +kernel

private theorem chunk0128_rows : B004.c0128.map toRow = r016384 := rfl

def r016512 := B004.c0129.map toRow

private theorem r016512_length : r016512.length = 128 := rfl

private theorem r016512_block : r016512.all blockOK = true := by decide +kernel

private theorem chunk0129_rows : B004.c0129.map toRow = r016512 := rfl

def r016640 := B004.c0130.map toRow

private theorem r016640_length : r016640.length = 128 := rfl

private theorem r016640_block : r016640.all blockOK = true := by decide +kernel

private theorem chunk0130_rows : B004.c0130.map toRow = r016640 := rfl

def r016768 := B004.c0131.map toRow

private theorem r016768_length : r016768.length = 128 := rfl

private theorem r016768_block : r016768.all blockOK = true := by decide +kernel

private theorem chunk0131_rows : B004.c0131.map toRow = r016768 := rfl

def r016896 := B004.c0132.map toRow

private theorem r016896_length : r016896.length = 128 := rfl

private theorem r016896_block : r016896.all blockOK = true := by decide +kernel

private theorem chunk0132_rows : B004.c0132.map toRow = r016896 := rfl

def r017024 := B004.c0133.map toRow

private theorem r017024_length : r017024.length = 128 := rfl

private theorem r017024_block : r017024.all blockOK = true := by decide +kernel

private theorem chunk0133_rows : B004.c0133.map toRow = r017024 := rfl

def r017152 := B004.c0134.map toRow

private theorem r017152_length : r017152.length = 128 := rfl

private theorem r017152_block : r017152.all blockOK = true := by decide +kernel

private theorem chunk0134_rows : B004.c0134.map toRow = r017152 := rfl

def r017280 := B004.c0135.map toRow

private theorem r017280_length : r017280.length = 128 := rfl

private theorem r017280_block : r017280.all blockOK = true := by decide +kernel

private theorem chunk0135_rows : B004.c0135.map toRow = r017280 := rfl

def r017408 := B004.c0136.map toRow

private theorem r017408_length : r017408.length = 128 := rfl

private theorem r017408_block : r017408.all blockOK = true := by decide +kernel

private theorem chunk0136_rows : B004.c0136.map toRow = r017408 := rfl

def r017536 := B004.c0137.map toRow

private theorem r017536_length : r017536.length = 128 := rfl

private theorem r017536_block : r017536.all blockOK = true := by decide +kernel

private theorem chunk0137_rows : B004.c0137.map toRow = r017536 := rfl

def r017664 := B004.c0138.map toRow

private theorem r017664_length : r017664.length = 128 := rfl

private theorem r017664_block : r017664.all blockOK = true := by decide +kernel

private theorem chunk0138_rows : B004.c0138.map toRow = r017664 := rfl

def r017792 := B004.c0139.map toRow

private theorem r017792_length : r017792.length = 128 := rfl

private theorem r017792_block : r017792.all blockOK = true := by decide +kernel

private theorem chunk0139_rows : B004.c0139.map toRow = r017792 := rfl

def r017920 := B004.c0140.map toRow

private theorem r017920_length : r017920.length = 128 := rfl

private theorem r017920_block : r017920.all blockOK = true := by decide +kernel

private theorem chunk0140_rows : B004.c0140.map toRow = r017920 := rfl

def r018048 := B004.c0141.map toRow

private theorem r018048_length : r018048.length = 128 := rfl

private theorem r018048_block : r018048.all blockOK = true := by decide +kernel

private theorem chunk0141_rows : B004.c0141.map toRow = r018048 := rfl

def r018176 := B004.c0142.map toRow

private theorem r018176_length : r018176.length = 128 := rfl

private theorem r018176_block : r018176.all blockOK = true := by decide +kernel

private theorem chunk0142_rows : B004.c0142.map toRow = r018176 := rfl

def r018304 := B004.c0143.map toRow

private theorem r018304_length : r018304.length = 128 := rfl

private theorem r018304_block : r018304.all blockOK = true := by decide +kernel

private theorem chunk0143_rows : B004.c0143.map toRow = r018304 := rfl

def r018432 := B004.c0144.map toRow

private theorem r018432_length : r018432.length = 128 := rfl

private theorem r018432_block : r018432.all blockOK = true := by decide +kernel

private theorem chunk0144_rows : B004.c0144.map toRow = r018432 := rfl

def r018560 := B004.c0145.map toRow

private theorem r018560_length : r018560.length = 128 := rfl

private theorem r018560_block : r018560.all blockOK = true := by decide +kernel

private theorem chunk0145_rows : B004.c0145.map toRow = r018560 := rfl

def r018688 := B004.c0146.map toRow

private theorem r018688_length : r018688.length = 128 := rfl

private theorem r018688_block : r018688.all blockOK = true := by decide +kernel

private theorem chunk0146_rows : B004.c0146.map toRow = r018688 := rfl

def r018816 := B004.c0147.map toRow

private theorem r018816_length : r018816.length = 128 := rfl

private theorem r018816_block : r018816.all blockOK = true := by decide +kernel

private theorem chunk0147_rows : B004.c0147.map toRow = r018816 := rfl

def r018944 := B004.c0148.map toRow

private theorem r018944_length : r018944.length = 128 := rfl

private theorem r018944_block : r018944.all blockOK = true := by decide +kernel

private theorem chunk0148_rows : B004.c0148.map toRow = r018944 := rfl

def r019072 := B004.c0149.map toRow

private theorem r019072_length : r019072.length = 128 := rfl

private theorem r019072_block : r019072.all blockOK = true := by decide +kernel

private theorem chunk0149_rows : B004.c0149.map toRow = r019072 := rfl

def r019200 := B004.c0150.map toRow

private theorem r019200_length : r019200.length = 128 := rfl

private theorem r019200_block : r019200.all blockOK = true := by decide +kernel

private theorem chunk0150_rows : B004.c0150.map toRow = r019200 := rfl

def r019328 := B004.c0151.map toRow

private theorem r019328_length : r019328.length = 128 := rfl

private theorem r019328_block : r019328.all blockOK = true := by decide +kernel

private theorem chunk0151_rows : B004.c0151.map toRow = r019328 := rfl

def r019456 := B004.c0152.map toRow

private theorem r019456_length : r019456.length = 128 := rfl

private theorem r019456_block : r019456.all blockOK = true := by decide +kernel

private theorem chunk0152_rows : B004.c0152.map toRow = r019456 := rfl

def r019584 := B004.c0153.map toRow

private theorem r019584_length : r019584.length = 128 := rfl

private theorem r019584_block : r019584.all blockOK = true := by decide +kernel

private theorem chunk0153_rows : B004.c0153.map toRow = r019584 := rfl

def r019712 := B004.c0154.map toRow

private theorem r019712_length : r019712.length = 128 := rfl

private theorem r019712_block : r019712.all blockOK = true := by decide +kernel

private theorem chunk0154_rows : B004.c0154.map toRow = r019712 := rfl

def r019840 := B004.c0155.map toRow

private theorem r019840_length : r019840.length = 128 := rfl

private theorem r019840_block : r019840.all blockOK = true := by decide +kernel

private theorem chunk0155_rows : B004.c0155.map toRow = r019840 := rfl

def r019968 := B004.c0156.map toRow

private theorem r019968_length : r019968.length = 128 := rfl

private theorem r019968_block : r019968.all blockOK = true := by decide +kernel

private theorem chunk0156_rows : B004.c0156.map toRow = r019968 := rfl

def r020096 := B004.c0157.map toRow

private theorem r020096_length : r020096.length = 128 := rfl

private theorem r020096_block : r020096.all blockOK = true := by decide +kernel

private theorem chunk0157_rows : B004.c0157.map toRow = r020096 := rfl

def r020224 := B004.c0158.map toRow

private theorem r020224_length : r020224.length = 128 := rfl

private theorem r020224_block : r020224.all blockOK = true := by decide +kernel

private theorem chunk0158_rows : B004.c0158.map toRow = r020224 := rfl

def r020352 := B004.c0159.map toRow

private theorem r020352_length : r020352.length = 128 := rfl

private theorem r020352_block : r020352.all blockOK = true := by decide +kernel

private theorem chunk0159_rows : B004.c0159.map toRow = r020352 := rfl

def seg016384 := r016384 ++ r016512 ++ r016640 ++ r016768 ++ r016896 ++ r017024 ++ r017152 ++ r017280 ++ r017408 ++ r017536 ++ r017664 ++ r017792 ++ r017920 ++ r018048 ++ r018176 ++ r018304 ++ r018432 ++ r018560 ++ r018688 ++ r018816 ++ r018944 ++ r019072 ++ r019200 ++ r019328 ++ r019456 ++ r019584 ++ r019712 ++ r019840 ++ r019968 ++ r020096 ++ r020224 ++ r020352

theorem seg016384_length : seg016384.length = 4096 := by
  simp only [seg016384, List.length_append, r016384_length, r016512_length, r016640_length, r016768_length, r016896_length, r017024_length, r017152_length, r017280_length, r017408_length, r017536_length, r017664_length, r017792_length, r017920_length, r018048_length, r018176_length, r018304_length, r018432_length, r018560_length, r018688_length, r018816_length, r018944_length, r019072_length, r019200_length, r019328_length, r019456_length, r019584_length, r019712_length, r019840_length, r019968_length, r020096_length, r020224_length, r020352_length, Nat.reduceAdd]

theorem seg016384_block : seg016384.all blockOK = true := by
  simp only [seg016384, List.all_append, r016384_block, r016512_block, r016640_block, r016768_block, r016896_block, r017024_block, r017152_block, r017280_block, r017408_block, r017536_block, r017664_block, r017792_block, r017920_block, r018048_block, r018176_block, r018304_block, r018432_block, r018560_block, r018688_block, r018816_block, r018944_block, r019072_block, r019200_block, r019328_block, r019456_block, r019584_block, r019712_block, r019840_block, r019968_block, r020096_block, r020224_block, r020352_block, Bool.and_true]

theorem page04_rows : B004.arcs.map toRow = seg016384 := by
  simp only [B004.arcs, List.map_append, chunk0128_rows, chunk0129_rows, chunk0130_rows, chunk0131_rows, chunk0132_rows, chunk0133_rows, chunk0134_rows, chunk0135_rows, chunk0136_rows, chunk0137_rows, chunk0138_rows, chunk0139_rows, chunk0140_rows, chunk0141_rows, chunk0142_rows, chunk0143_rows, chunk0144_rows, chunk0145_rows, chunk0146_rows, chunk0147_rows, chunk0148_rows, chunk0149_rows, chunk0150_rows, chunk0151_rows, chunk0152_rows, chunk0153_rows, chunk0154_rows, chunk0155_rows, chunk0156_rows, chunk0157_rows, chunk0158_rows, chunk0159_rows, seg016384, List.append_assoc]

end Zimin.F42.LabelGraph
