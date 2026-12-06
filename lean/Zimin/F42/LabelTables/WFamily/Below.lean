import Zimin.F42.LabelDictionary.G.Below
import Zimin.F42.LabelTables.WFamily.EntryGlue
import Zimin.F42.LabelTables.WFamily.BelowParts00
import Zimin.F42.LabelTables.WFamily.BelowParts01
import Zimin.F42.LabelTables.WFamily.BelowParts02
import Zimin.F42.LabelTables.WFamily.BelowParts03
import Zimin.F42.LabelTables.WFamily.BelowParts04

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WFamily.Below
open Z3Full

theorem domFrom18 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 2304 255).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 2304) (m := 128) (n := 127) dom18 dom19
theorem domFrom17 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 2176 383).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 2176) (m := 128) (n := 255) dom17 domFrom18
theorem domFrom16 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 2048 511).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 2048) (m := 128) (n := 383) dom16 domFrom17
theorem domFrom15 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1920 639).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 1920) (m := 128) (n := 511) dom15 domFrom16
theorem domFrom14 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1792 767).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 1792) (m := 128) (n := 639) dom14 domFrom15
theorem domFrom13 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1664 895).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 1664) (m := 128) (n := 767) dom13 domFrom14
theorem domFrom12 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1536 1023).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 1536) (m := 128) (n := 895) dom12 domFrom13
theorem domFrom11 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1408 1151).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 1408) (m := 128) (n := 1023) dom11 domFrom12
theorem domFrom10 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1280 1279).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 1280) (m := 128) (n := 1151) dom10 domFrom11
theorem domFrom09 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1152 1407).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 1152) (m := 128) (n := 1279) dom09 domFrom10
theorem domFrom08 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1024 1535).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 1024) (m := 128) (n := 1407) dom08 domFrom09
theorem domFrom07 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 896 1663).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 896) (m := 128) (n := 1535) dom07 domFrom08
theorem domFrom06 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 768 1791).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 768) (m := 128) (n := 1663) dom06 domFrom07
theorem domFrom05 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 640 1919).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 640) (m := 128) (n := 1791) dom05 domFrom06
theorem domFrom04 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 512 2047).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 512) (m := 128) (n := 1919) dom04 domFrom05
theorem domFrom03 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 384 2175).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 384) (m := 128) (n := 2047) dom03 domFrom04
theorem domFrom02 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 256 2303).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 256) (m := 128) (n := 2175) dom02 domFrom03
theorem domFrom01 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 128 2431).all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 128) (m := 128) (n := 2303) dom01 domFrom02
theorem dom : LabelDictionary.G.Below.segEntries.all (domRow rdict triTree) = true :=
  WFamily.all_entriesOf_split (w := wordAt3) (d := LabelDictionary.br3N) (f := (domRow rdict triTree)) (s := 0) (m := 128) (n := 2431) dom00 domFrom01
theorem tlFrom18 : (List.range' 2304 255).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 2304) (n₁ := 128) (n₂ := 127) tl18 tl19
theorem tlFrom17 : (List.range' 2176 383).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 2176) (n₁ := 128) (n₂ := 255) tl17 tlFrom18
theorem tlFrom16 : (List.range' 2048 511).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 2048) (n₁ := 128) (n₂ := 383) tl16 tlFrom17
theorem tlFrom15 : (List.range' 1920 639).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1920) (n₁ := 128) (n₂ := 511) tl15 tlFrom16
theorem tlFrom14 : (List.range' 1792 767).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1792) (n₁ := 128) (n₂ := 639) tl14 tlFrom15
theorem tlFrom13 : (List.range' 1664 895).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1664) (n₁ := 128) (n₂ := 767) tl13 tlFrom14
theorem tlFrom12 : (List.range' 1536 1023).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1536) (n₁ := 128) (n₂ := 895) tl12 tlFrom13
theorem tlFrom11 : (List.range' 1408 1151).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1408) (n₁ := 128) (n₂ := 1023) tl11 tlFrom12
theorem tlFrom10 : (List.range' 1280 1279).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1280) (n₁ := 128) (n₂ := 1151) tl10 tlFrom11
theorem tlFrom09 : (List.range' 1152 1407).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1152) (n₁ := 128) (n₂ := 1279) tl09 tlFrom10
theorem tlFrom08 : (List.range' 1024 1535).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1024) (n₁ := 128) (n₂ := 1407) tl08 tlFrom09
theorem tlFrom07 : (List.range' 896 1663).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 896) (n₁ := 128) (n₂ := 1535) tl07 tlFrom08
theorem tlFrom06 : (List.range' 768 1791).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 768) (n₁ := 128) (n₂ := 1663) tl06 tlFrom07
theorem tlFrom05 : (List.range' 640 1919).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 640) (n₁ := 128) (n₂ := 1791) tl05 tlFrom06
theorem tlFrom04 : (List.range' 512 2047).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 512) (n₁ := 128) (n₂ := 1919) tl04 tlFrom05
theorem tlFrom03 : (List.range' 384 2175).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 384) (n₁ := 128) (n₂ := 2047) tl03 tlFrom04
theorem tlFrom02 : (List.range' 256 2303).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 256) (n₁ := 128) (n₂ := 2175) tl02 tlFrom03
theorem tlFrom01 : (List.range' 128 2431).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 128) (n₁ := 128) (n₂ := 2303) tl01 tlFrom02
theorem tl : (List.range' 0 2559).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 0) (n₁ := 128) (n₂ := 2431) tl00 tlFrom01
end Zimin.F42.LabelTables.WFamily.Below
