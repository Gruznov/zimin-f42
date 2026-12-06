import Zimin.F42.LabelDictionary.Pairs
import Zimin.F42.LabelTables.GRange.Below
import Zimin.F42.LabelTables.GRange.SegB13_0
import Zimin.F42.LabelTables.GRange.SegB14_0
import Zimin.F42.LabelTables.GRange.SegB15_0
import Zimin.F42.LabelTables.GRange.SegB15_1
import Zimin.F42.LabelTables.GRange.SegB16_0
import Zimin.F42.LabelTables.GRange.SegB16_1
import Zimin.F42.LabelTables.GRange.SegB17_0
import Zimin.F42.LabelTables.GRange.SegB17_1
import Zimin.F42.LabelTables.GRange.SegB17_2
import Zimin.F42.LabelTables.GRange.SegB18_0
import Zimin.F42.LabelTables.GRange.SegB18_1
import Zimin.F42.LabelTables.GRange.SegB18_2
import Zimin.F42.LabelTables.GRange.SegB19_0
import Zimin.F42.LabelTables.GRange.SegB19_1
import Zimin.F42.LabelTables.GRange.SegB19_2
import Zimin.F42.LabelTables.GRange.SegB20_0
import Zimin.F42.LabelTables.GRange.SegB20_1
import Zimin.F42.LabelTables.GRange.SegB20_2
import Zimin.F42.LabelTables.GRange.SegB21_0
import Zimin.F42.LabelTables.GRange.SegB21_1
import Zimin.F42.LabelTables.GRange.SegB21_2
import Zimin.F42.LabelTables.GRange.SegB21_3
import Zimin.F42.LabelTables.GRange.SegB21_4
import Zimin.F42.LabelTables.GRange.SegB21_5
import Zimin.F42.LabelTables.GRange.SegB22_0
import Zimin.F42.LabelTables.GRange.SegB22_1
import Zimin.F42.LabelTables.GRange.SegB22_2
import Zimin.F42.LabelTables.GRange.SegB22_3
import Zimin.F42.LabelTables.GRange.SegB22_4
import Zimin.F42.LabelTables.GRange.SegB23_0
import Zimin.F42.LabelTables.GRange.SegB23_1
import Zimin.F42.LabelTables.GRange.SegB23_2
import Zimin.F42.LabelTables.GRange.SegB23_3
import Zimin.F42.LabelTables.GRange.SegB24_0
import Zimin.F42.LabelTables.GRange.SegB24_1
import Zimin.F42.LabelTables.GRange.SegB24_2
import Zimin.F42.LabelTables.GRange.SegB25_0
import Zimin.F42.LabelTables.GRange.SegB25_1
import Zimin.F42.LabelTables.GRange.SegB25_2
import Zimin.F42.LabelTables.GRange.SegB25_3
import Zimin.F42.LabelTables.GRange.SegB26_0
import Zimin.F42.LabelTables.GRange.SegB26_1
import Zimin.F42.LabelTables.GRange.SegB27_0
import Zimin.F42.LabelTables.GRange.SegB28_0
import Zimin.F42.LabelTables.GRange.Term

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange
open Words Z3Full

theorem upper_all (hlen : AccurateLengths) : LabelDictionary.boundaryEntries.all (gRow rdict) = true := by
  have h45 := Term.upper hlen
  have h44 := all_app (f := gRow rdict) (SegB28_0.upper hlen) h45
  have h43 := all_app (f := gRow rdict) (SegB27_0.upper hlen) h44
  have h42 := all_app (f := gRow rdict) (SegB26_1.upper hlen) h43
  have h41 := all_app (f := gRow rdict) (SegB26_0.upper hlen) h42
  have h40 := all_app (f := gRow rdict) (SegB25_3.upper hlen) h41
  have h39 := all_app (f := gRow rdict) (SegB25_2.upper hlen) h40
  have h38 := all_app (f := gRow rdict) (SegB25_1.upper hlen) h39
  have h37 := all_app (f := gRow rdict) (SegB25_0.upper hlen) h38
  have h36 := all_app (f := gRow rdict) (SegB24_2.upper hlen) h37
  have h35 := all_app (f := gRow rdict) (SegB24_1.upper hlen) h36
  have h34 := all_app (f := gRow rdict) (SegB24_0.upper hlen) h35
  have h33 := all_app (f := gRow rdict) (SegB23_3.upper hlen) h34
  have h32 := all_app (f := gRow rdict) (SegB23_2.upper hlen) h33
  have h31 := all_app (f := gRow rdict) (SegB23_1.upper hlen) h32
  have h30 := all_app (f := gRow rdict) (SegB23_0.upper hlen) h31
  have h29 := all_app (f := gRow rdict) (SegB22_4.upper hlen) h30
  have h28 := all_app (f := gRow rdict) (SegB22_3.upper hlen) h29
  have h27 := all_app (f := gRow rdict) (SegB22_2.upper hlen) h28
  have h26 := all_app (f := gRow rdict) (SegB22_1.upper hlen) h27
  have h25 := all_app (f := gRow rdict) (SegB22_0.upper hlen) h26
  have h24 := all_app (f := gRow rdict) (SegB21_5.upper hlen) h25
  have h23 := all_app (f := gRow rdict) (SegB21_4.upper hlen) h24
  have h22 := all_app (f := gRow rdict) (SegB21_3.upper hlen) h23
  have h21 := all_app (f := gRow rdict) (SegB21_2.upper hlen) h22
  have h20 := all_app (f := gRow rdict) (SegB21_1.upper hlen) h21
  have h19 := all_app (f := gRow rdict) (SegB21_0.upper hlen) h20
  have h18 := all_app (f := gRow rdict) (SegB20_2.upper hlen) h19
  have h17 := all_app (f := gRow rdict) (SegB20_1.upper hlen) h18
  have h16 := all_app (f := gRow rdict) (SegB20_0.upper hlen) h17
  have h15 := all_app (f := gRow rdict) (SegB19_2.upper hlen) h16
  have h14 := all_app (f := gRow rdict) (SegB19_1.upper hlen) h15
  have h13 := all_app (f := gRow rdict) (SegB19_0.upper hlen) h14
  have h12 := all_app (f := gRow rdict) (SegB18_2.upper hlen) h13
  have h11 := all_app (f := gRow rdict) (SegB18_1.upper hlen) h12
  have h10 := all_app (f := gRow rdict) (SegB18_0.upper hlen) h11
  have h9 := all_app (f := gRow rdict) (SegB17_2.upper hlen) h10
  have h8 := all_app (f := gRow rdict) (SegB17_1.upper hlen) h9
  have h7 := all_app (f := gRow rdict) (SegB17_0.upper hlen) h8
  have h6 := all_app (f := gRow rdict) (SegB16_1.upper hlen) h7
  have h5 := all_app (f := gRow rdict) (SegB16_0.upper hlen) h6
  have h4 := all_app (f := gRow rdict) (SegB15_1.upper hlen) h5
  have h3 := all_app (f := gRow rdict) (SegB15_0.upper hlen) h4
  have h2 := all_app (f := gRow rdict) (SegB14_0.upper hlen) h3
  have h1 := all_app (f := gRow rdict) (SegB13_0.upper hlen) h2
  have h0 := all_app (f := gRow rdict) (Below.upper hlen) h1
  exact h0
end Zimin.F42.LabelTables.GRange
