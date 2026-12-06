import Zimin.F42.LabelDictionary.Pairs
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelTables.WFamily.Below
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB13_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB14_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB15_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB15_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB16_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB16_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB17_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB17_1
import Zimin.F42.LabelTables.W.SegB17_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB18_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB18_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB18_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB19_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB19_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB19_2
import Zimin.F42.LabelTables.WBundle.WSegB20_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB20_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB20_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB21_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB21_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB21_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB21_3
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB21_4
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB21_5
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB22_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB22_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB22_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB22_3
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB22_4
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB23_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB23_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB23_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB23_3
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB24_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB24_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB24_2
import Zimin.F42.LabelTables.W.SegB25_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB25_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB25_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB25_3
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB26_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB26_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB27_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Result.SegB28_0
import Zimin.F42.LabelTables.W.Term

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents
open Words Z3Full

theorem all_cuts (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.boundaryEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (of_full (covers_dom Zimin.F42.LabelTables.WFamily.Below.dom)) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (of_full (covers_dom Zimin.F42.LabelTables.W.SegB17_2.dom)) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_2.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_2.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (of_full (covers_dom Zimin.F42.LabelTables.WBundle.WSegB20_0.dom)) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_2.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_3.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_4.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_5.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_2.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_3.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_4.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_2.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_3.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_2.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (of_full (covers_dom Zimin.F42.LabelTables.W.SegB25_0.dom)) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_2.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_3.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_1.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB27_0.upper hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB28_0.upper hlen) (of_full (covers_dom Zimin.F42.LabelTables.W.Term.dom)))))))))))))))))))))))))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents
