import Zimin.F42.LabelTables.WitParts.GParts00
import Zimin.F42.LabelTables.WitParts.GParts01
import Zimin.F42.LabelTables.WitParts.GParts02
import Zimin.F42.LabelTables.WitParts.GParts03
import Zimin.F42.LabelTables.WitParts.GParts04
import Zimin.F42.LabelTables.WitParts.GParts05
import Zimin.F42.LabelTables.WitParts.GParts06

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Wit.G
open Z3Full

def rows : List (ℕ × Bool × ℕ) := w00 ++ (w01 ++ (w02 ++ (w03 ++ (w04 ++ (w05 ++ (w06 ++ (w07 ++ (w08 ++ (w09 ++ (w10 ++ (w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24 ++ (w25 ++ (w26 ++ w27))))))))))))))))))))))))))
theorem ok : seqAll (gWit rdict wordAt3) 3502 0 rows = true :=
  pass00 (pass01 (pass02 (pass03 (pass04 (pass05 (pass06 (pass07 (pass08 (pass09 (pass10 (pass11 (pass12 (pass13 (pass14 (pass15 (pass16 (pass17 (pass18 (pass19 (pass20 (pass21 (pass22 (pass23 (pass24 (pass25 (pass26 (pass27)))))))))))))))))))))))))))
end Zimin.F42.LabelTables.Wit.G
