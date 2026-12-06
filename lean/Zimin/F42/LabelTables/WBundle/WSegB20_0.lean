import Zimin.F42.LabelTables.WBundle.WParts00
import Zimin.F42.LabelTables.WBundle.WParts01
import Zimin.F42.LabelTables.WBundle.WParts02
import Zimin.F42.LabelTables.WBundle.WParts03
import Zimin.F42.LabelTables.WBundle.WParts04
import Zimin.F42.LabelTables.WBundle.WParts05
import Zimin.F42.LabelTables.WBundle.WParts06

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WBundle.WSegB20_0
open Z3Full

theorem dom : LabelDictionary.G.SegB20_0.segEntries.all (domRow rdict triTree) = true :=
  all_app dom00
    (all_app dom01
    (all_app dom02
    (all_app dom03
    (all_app dom04
    (all_app dom05
    (all_app dom06
    (all_app dom07
    (all_app dom08
    (all_app dom09
    (all_app dom10
    (all_app dom11
    (all_app dom12
    (all_app dom13
    (all_app dom14
    (all_app dom15
    (all_app dom16
    (all_app dom17
    (all_app dom18
    (all_app dom19
    (all_app dom20
    (all_app dom21
    (all_app dom22
    (all_app dom23 dom24)))))))))))))))))))))))
theorem tlFrom23 : (List.range' 40291 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 40291) (m := 128) (n := 128) tl23 tl24
theorem tlFrom22 : (List.range' 40163 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 40163) (m := 128) (n := 256) tl22 tlFrom23
theorem tlFrom21 : (List.range' 40035 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 40035) (m := 128) (n := 384) tl21 tlFrom22
theorem tlFrom20 : (List.range' 39907 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 39907) (m := 128) (n := 512) tl20 tlFrom21
theorem tlFrom19 : (List.range' 39779 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 39779) (m := 128) (n := 640) tl19 tlFrom20
theorem tlFrom18 : (List.range' 39651 896).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 39651) (m := 128) (n := 768) tl18 tlFrom19
theorem tlFrom17 : (List.range' 39523 1024).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 39523) (m := 128) (n := 896) tl17 tlFrom18
theorem tlFrom16 : (List.range' 39395 1152).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 39395) (m := 128) (n := 1024) tl16 tlFrom17
theorem tlFrom15 : (List.range' 39267 1280).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 39267) (m := 128) (n := 1152) tl15 tlFrom16
theorem tlFrom14 : (List.range' 39139 1408).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 39139) (m := 128) (n := 1280) tl14 tlFrom15
theorem tlFrom13 : (List.range' 39011 1536).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 39011) (m := 128) (n := 1408) tl13 tlFrom14
theorem tlFrom12 : (List.range' 38883 1664).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 38883) (m := 128) (n := 1536) tl12 tlFrom13
theorem tlFrom11 : (List.range' 38755 1792).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 38755) (m := 128) (n := 1664) tl11 tlFrom12
theorem tlFrom10 : (List.range' 38627 1920).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 38627) (m := 128) (n := 1792) tl10 tlFrom11
theorem tlFrom09 : (List.range' 38499 2048).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 38499) (m := 128) (n := 1920) tl09 tlFrom10
theorem tlFrom08 : (List.range' 38371 2176).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 38371) (m := 128) (n := 2048) tl08 tlFrom09
theorem tlFrom07 : (List.range' 38243 2304).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 38243) (m := 128) (n := 2176) tl07 tlFrom08
theorem tlFrom06 : (List.range' 38115 2432).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 38115) (m := 128) (n := 2304) tl06 tlFrom07
theorem tlFrom05 : (List.range' 37987 2560).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 37987) (m := 128) (n := 2432) tl05 tlFrom06
theorem tlFrom04 : (List.range' 37859 2688).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 37859) (m := 128) (n := 2560) tl04 tlFrom05
theorem tlFrom03 : (List.range' 37731 2816).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 37731) (m := 128) (n := 2688) tl03 tlFrom04
theorem tlFrom02 : (List.range' 37603 2944).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 37603) (m := 128) (n := 2816) tl02 tlFrom03
theorem tlFrom01 : (List.range' 37475 3072).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 37475) (m := 128) (n := 2944) tl01 tlFrom02
theorem tl : (List.range' 37411 3136).all (fun k => tailRow rdict (wordAt3 k)) = true :=
  all_range'_append (s := 37411) (m := 64) (n := 3072) tl00 tlFrom01
end Zimin.F42.LabelTables.WBundle.WSegB20_0
