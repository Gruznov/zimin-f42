import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelGraph.Pages.P33
import Zimin.F42.LabelGraph.Pages.P34

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tChunk00_length : tL00.length = 128 := rfl

private theorem tChunk00_rows : weightRows endRow 0 tL00 =
    r136332 ++ r136448 := rfl

private theorem tChunk01_length : tL01.length = 128 := rfl

private theorem tChunk01_rows : weightRows endRow 128 tL01 =
    r136460 ++ r136576 := rfl

private theorem tChunk02_length : tL02.length = 128 := rfl

private theorem tChunk02_rows : weightRows endRow 256 tL02 =
    r136588 ++ r136704 := rfl

private theorem tChunk03_length : tL03.length = 128 := rfl

private theorem tChunk03_rows : weightRows endRow 384 tL03 =
    r136716 ++ r136832 := rfl

private theorem tChunk04_length : tL04.length = 128 := rfl

private theorem tChunk04_rows : weightRows endRow 512 tL04 =
    r136844 ++ r136960 := rfl

private theorem tChunk05_length : tL05.length = 128 := rfl

private theorem tChunk05_rows : weightRows endRow 640 tL05 =
    r136972 ++ r137088 := rfl

private theorem tChunk06_length : tL06.length = 128 := rfl

private theorem tChunk06_rows : weightRows endRow 768 tL06 =
    r137100 ++ r137216 := rfl

private theorem tChunk07_length : tL07.length = 128 := rfl

private theorem tChunk07_rows : weightRows endRow 896 tL07 =
    r137228 ++ r137344 := rfl

private theorem tChunk08_length : tL08.length = 128 := rfl

private theorem tChunk08_rows : weightRows endRow 1024 tL08 =
    r137356 ++ r137472 := rfl

private theorem tChunk09_length : tL09.length = 128 := rfl

private theorem tChunk09_rows : weightRows endRow 1152 tL09 =
    r137484 ++ r137600 := rfl

private theorem tChunk10_length : tL10.length = 128 := rfl

private theorem tChunk10_rows : weightRows endRow 1280 tL10 =
    r137612 ++ r137728 := rfl

private theorem tChunk11_length : tL11.length = 128 := rfl

private theorem tChunk11_rows : weightRows endRow 1408 tL11 =
    r137740 ++ r137856 := rfl

private theorem tChunk12_length : tL12.length = 128 := rfl

private theorem tChunk12_rows : weightRows endRow 1536 tL12 =
    r137868 ++ r137984 := rfl

private theorem tChunk13_length : tL13.length = 128 := rfl

private theorem tChunk13_rows : weightRows endRow 1664 tL13 =
    r137996 ++ r138112 := rfl

private theorem tChunk14_length : tL14.length = 128 := rfl

private theorem tChunk14_rows : weightRows endRow 1792 tL14 =
    r138124 ++ r138240 := rfl

private theorem tChunk15_length : tL15.length = 128 := rfl

private theorem tChunk15_rows : weightRows endRow 1920 tL15 =
    r138252 ++ r138368 := rfl

private theorem tChunk16_length : tL16.length = 128 := rfl

private theorem tChunk16_rows : weightRows endRow 2048 tL16 =
    r138380 ++ r138496 := rfl

private theorem tChunk17_length : tL17.length = 128 := rfl

private theorem tChunk17_rows : weightRows endRow 2176 tL17 =
    r138508 ++ r138624 := rfl

private theorem tChunk18_length : tL18.length = 128 := rfl

private theorem tChunk18_rows : weightRows endRow 2304 tL18 =
    r138636 ++ r138752 := rfl

private theorem tChunk19_length : tL19.length = 128 := rfl

private theorem tChunk19_rows : weightRows endRow 2432 tL19 =
    r138764 ++ r138880 := rfl

private theorem tChunk20_length : tL20.length = 128 := rfl

private theorem tChunk20_rows : weightRows endRow 2560 tL20 =
    r138892 ++ r139008 := rfl

private theorem tChunk21_length : tL21.length = 128 := rfl

private theorem tChunk21_rows : weightRows endRow 2688 tL21 =
    r139020 ++ r139136 := rfl

private theorem tChunk22_length : tL22.length = 128 := rfl

private theorem tChunk22_rows : weightRows endRow 2816 tL22 =
    r139148 ++ r139264 := rfl

private theorem tChunk23_length : tL23.length = 128 := rfl

private theorem tChunk23_rows : weightRows endRow 2944 tL23 =
    r139276 ++ r139392 := rfl

private theorem tChunk24_length : tL24.length = 128 := rfl

private theorem tChunk24_rows : weightRows endRow 3072 tL24 =
    r139404 ++ r139520 := rfl

private theorem tChunk25_length : tL25.length = 128 := rfl

private theorem tChunk25_rows : weightRows endRow 3200 tL25 =
    r139532 ++ r139648 := rfl

private theorem tChunk26_length : tL26.length = 128 := rfl

private theorem tChunk26_rows : weightRows endRow 3328 tL26 =
    r139660 ++ r139776 := rfl

private theorem tChunk27_length : tL27.length = 46 := rfl

private theorem tChunk27_rows : weightRows endRow 3456 tL27 =
    r139788 := rfl

theorem end_rows : (List.range 3502).map (fun t => endRow t (tList.getD t 0)) =
    seg136332 ++ seg139264 := by
  have hl := cntIs_sound tList 3502 tables_tcnt
  have h := weightRows_range endRow tList
  rw [hl] at h
  rw [← h]
  simp only [tList, weightRows_append, tChunk00_length, tChunk01_length, tChunk02_length, tChunk03_length, tChunk04_length, tChunk05_length, tChunk06_length, tChunk07_length, tChunk08_length, tChunk09_length, tChunk10_length, tChunk11_length, tChunk12_length, tChunk13_length, tChunk14_length, tChunk15_length, tChunk16_length, tChunk17_length, tChunk18_length, tChunk19_length, tChunk20_length, tChunk21_length, tChunk22_length, tChunk23_length, tChunk24_length, tChunk25_length, tChunk26_length, tChunk27_length, Nat.reduceAdd, tChunk00_rows, tChunk01_rows, tChunk02_rows, tChunk03_rows, tChunk04_rows, tChunk05_rows, tChunk06_rows, tChunk07_rows, tChunk08_rows, tChunk09_rows, tChunk10_rows, tChunk11_rows, tChunk12_rows, tChunk13_rows, tChunk14_rows, tChunk15_rows, tChunk16_rows, tChunk17_rows, tChunk18_rows, tChunk19_rows, tChunk20_rows, tChunk21_rows, tChunk22_rows, tChunk23_rows, tChunk24_rows, tChunk25_rows, tChunk26_rows, tChunk27_rows, seg136332, seg139264, List.append_assoc]

end Zimin.F42.LabelGraph
