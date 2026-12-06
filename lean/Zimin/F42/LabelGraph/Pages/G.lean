import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelGraph.Pages.P32
import Zimin.F42.LabelGraph.Pages.P33

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem gChunk00_length : gL00.length = 128 := rfl

private theorem gChunk00_rows : weightRows startRow 0 gL00 =
    r132830 ++ r132864 := rfl

private theorem gChunk01_length : gL01.length = 128 := rfl

private theorem gChunk01_rows : weightRows startRow 128 gL01 =
    r132958 ++ r132992 := rfl

private theorem gChunk02_length : gL02.length = 128 := rfl

private theorem gChunk02_rows : weightRows startRow 256 gL02 =
    r133086 ++ r133120 := rfl

private theorem gChunk03_length : gL03.length = 128 := rfl

private theorem gChunk03_rows : weightRows startRow 384 gL03 =
    r133214 ++ r133248 := rfl

private theorem gChunk04_length : gL04.length = 128 := rfl

private theorem gChunk04_rows : weightRows startRow 512 gL04 =
    r133342 ++ r133376 := rfl

private theorem gChunk05_length : gL05.length = 128 := rfl

private theorem gChunk05_rows : weightRows startRow 640 gL05 =
    r133470 ++ r133504 := rfl

private theorem gChunk06_length : gL06.length = 128 := rfl

private theorem gChunk06_rows : weightRows startRow 768 gL06 =
    r133598 ++ r133632 := rfl

private theorem gChunk07_length : gL07.length = 128 := rfl

private theorem gChunk07_rows : weightRows startRow 896 gL07 =
    r133726 ++ r133760 := rfl

private theorem gChunk08_length : gL08.length = 128 := rfl

private theorem gChunk08_rows : weightRows startRow 1024 gL08 =
    r133854 ++ r133888 := rfl

private theorem gChunk09_length : gL09.length = 128 := rfl

private theorem gChunk09_rows : weightRows startRow 1152 gL09 =
    r133982 ++ r134016 := rfl

private theorem gChunk10_length : gL10.length = 128 := rfl

private theorem gChunk10_rows : weightRows startRow 1280 gL10 =
    r134110 ++ r134144 := rfl

private theorem gChunk11_length : gL11.length = 128 := rfl

private theorem gChunk11_rows : weightRows startRow 1408 gL11 =
    r134238 ++ r134272 := rfl

private theorem gChunk12_length : gL12.length = 128 := rfl

private theorem gChunk12_rows : weightRows startRow 1536 gL12 =
    r134366 ++ r134400 := rfl

private theorem gChunk13_length : gL13.length = 128 := rfl

private theorem gChunk13_rows : weightRows startRow 1664 gL13 =
    r134494 ++ r134528 := rfl

private theorem gChunk14_length : gL14.length = 128 := rfl

private theorem gChunk14_rows : weightRows startRow 1792 gL14 =
    r134622 ++ r134656 := rfl

private theorem gChunk15_length : gL15.length = 128 := rfl

private theorem gChunk15_rows : weightRows startRow 1920 gL15 =
    r134750 ++ r134784 := rfl

private theorem gChunk16_length : gL16.length = 128 := rfl

private theorem gChunk16_rows : weightRows startRow 2048 gL16 =
    r134878 ++ r134912 := rfl

private theorem gChunk17_length : gL17.length = 128 := rfl

private theorem gChunk17_rows : weightRows startRow 2176 gL17 =
    r135006 ++ r135040 := rfl

private theorem gChunk18_length : gL18.length = 128 := rfl

private theorem gChunk18_rows : weightRows startRow 2304 gL18 =
    r135134 ++ r135168 := rfl

private theorem gChunk19_length : gL19.length = 128 := rfl

private theorem gChunk19_rows : weightRows startRow 2432 gL19 =
    r135262 ++ r135296 := rfl

private theorem gChunk20_length : gL20.length = 128 := rfl

private theorem gChunk20_rows : weightRows startRow 2560 gL20 =
    r135390 ++ r135424 := rfl

private theorem gChunk21_length : gL21.length = 128 := rfl

private theorem gChunk21_rows : weightRows startRow 2688 gL21 =
    r135518 ++ r135552 := rfl

private theorem gChunk22_length : gL22.length = 128 := rfl

private theorem gChunk22_rows : weightRows startRow 2816 gL22 =
    r135646 ++ r135680 := rfl

private theorem gChunk23_length : gL23.length = 128 := rfl

private theorem gChunk23_rows : weightRows startRow 2944 gL23 =
    r135774 ++ r135808 := rfl

private theorem gChunk24_length : gL24.length = 128 := rfl

private theorem gChunk24_rows : weightRows startRow 3072 gL24 =
    r135902 ++ r135936 := rfl

private theorem gChunk25_length : gL25.length = 128 := rfl

private theorem gChunk25_rows : weightRows startRow 3200 gL25 =
    r136030 ++ r136064 := rfl

private theorem gChunk26_length : gL26.length = 128 := rfl

private theorem gChunk26_rows : weightRows startRow 3328 gL26 =
    r136158 ++ r136192 := rfl

private theorem gChunk27_length : gL27.length = 46 := rfl

private theorem gChunk27_rows : weightRows startRow 3456 gL27 =
    r136286 ++ r136320 := rfl

theorem start_rows : (List.range 3502).map (fun t => startRow t (gList.getD t 0)) =
    seg132830 ++ seg135168 := by
  have hl := cntIs_sound gList 3502 tables_gcnt
  have h := weightRows_range startRow gList
  rw [hl] at h
  rw [← h]
  simp only [gList, weightRows_append, gChunk00_length, gChunk01_length, gChunk02_length, gChunk03_length, gChunk04_length, gChunk05_length, gChunk06_length, gChunk07_length, gChunk08_length, gChunk09_length, gChunk10_length, gChunk11_length, gChunk12_length, gChunk13_length, gChunk14_length, gChunk15_length, gChunk16_length, gChunk17_length, gChunk18_length, gChunk19_length, gChunk20_length, gChunk21_length, gChunk22_length, gChunk23_length, gChunk24_length, gChunk25_length, gChunk26_length, gChunk27_length, Nat.reduceAdd, gChunk00_rows, gChunk01_rows, gChunk02_rows, gChunk03_rows, gChunk04_rows, gChunk05_rows, gChunk06_rows, gChunk07_rows, gChunk08_rows, gChunk09_rows, gChunk10_rows, gChunk11_rows, gChunk12_rows, gChunk13_rows, gChunk14_rows, gChunk15_rows, gChunk16_rows, gChunk17_rows, gChunk18_rows, gChunk19_rows, gChunk20_rows, gChunk21_rows, gChunk22_rows, gChunk23_rows, gChunk24_rows, gChunk25_rows, gChunk26_rows, gChunk27_rows, seg132830, seg135168, List.append_assoc]

end Zimin.F42.LabelGraph
