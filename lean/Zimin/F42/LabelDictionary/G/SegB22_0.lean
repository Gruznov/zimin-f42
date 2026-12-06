import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B21_54811
import Zimin.F42.Z3Tree.Checks.B21_54875
import Zimin.F42.Z3Tree.Checks.B21_54939
import Zimin.F42.Z3Tree.Checks.B21_55003
import Zimin.F42.Z3Tree.Checks.B21_55067
import Zimin.F42.Z3Tree.Checks.B21_55131
import Zimin.F42.Z3Tree.Checks.B21_55195
import Zimin.F42.Z3Tree.Checks.B21_55259
import Zimin.F42.Z3Tree.Checks.B21_55323
import Zimin.F42.Z3Tree.Checks.B21_55387
import Zimin.F42.Z3Tree.Checks.B21_55451
import Zimin.F42.Z3Tree.Checks.B21_55515
import Zimin.F42.Z3Tree.Checks.B21_55579
import Zimin.F42.Z3Tree.Checks.B21_55643
import Zimin.F42.Z3Tree.Checks.B21_55707
import Zimin.F42.Z3Tree.Checks.B21_55771
import Zimin.F42.Z3Tree.Checks.B21_55835
import Zimin.F42.Z3Tree.Checks.B21_55899
import Zimin.F42.Z3Tree.Checks.B21_55963
import Zimin.F42.Z3Tree.Checks.B21_56027
import Zimin.F42.Z3Tree.Checks.B21_56091
import Zimin.F42.Z3Tree.Checks.B21_56155
import Zimin.F42.Z3Tree.Checks.B21_56219
import Zimin.F42.Z3Tree.Checks.B21_56283

/-!
# Boundary and dictionary — G.SegB22_0: the check (C) and the pairs of the group SegB22_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 54811 … 56346, 1849 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB22_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B21_54811 : (List.range' 54811 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_54811.desc k)) = true := by decide +kernel
theorem cuts_B21_54875 : (List.range' 54875 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_54875.desc k)) = true := by decide +kernel
theorem cuts_B21_54939 : (List.range' 54939 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_54939.desc k)) = true := by decide +kernel
theorem cuts_B21_55003 : (List.range' 55003 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55003.desc k)) = true := by decide +kernel
theorem cuts_B21_55067 : (List.range' 55067 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55067.desc k)) = true := by decide +kernel
theorem cuts_B21_55131 : (List.range' 55131 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55131.desc k)) = true := by decide +kernel
theorem cuts_B21_55195 : (List.range' 55195 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55195.desc k)) = true := by decide +kernel
theorem cuts_B21_55259 : (List.range' 55259 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55259.desc k)) = true := by decide +kernel
theorem cuts_B21_55323 : (List.range' 55323 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55323.desc k)) = true := by decide +kernel
theorem cuts_B21_55387 : (List.range' 55387 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55387.desc k)) = true := by decide +kernel
theorem cuts_B21_55451 : (List.range' 55451 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55451.desc k)) = true := by decide +kernel
theorem cuts_B21_55515 : (List.range' 55515 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55515.desc k)) = true := by decide +kernel
theorem cuts_B21_55579 : (List.range' 55579 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55579.desc k)) = true := by decide +kernel
theorem cuts_B21_55643 : (List.range' 55643 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55643.desc k)) = true := by decide +kernel
theorem cuts_B21_55707 : (List.range' 55707 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55707.desc k)) = true := by decide +kernel
theorem cuts_B21_55771 : (List.range' 55771 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55771.desc k)) = true := by decide +kernel
theorem cuts_B21_55835 : (List.range' 55835 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55835.desc k)) = true := by decide +kernel
theorem cuts_B21_55899 : (List.range' 55899 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55899.desc k)) = true := by decide +kernel
theorem cuts_B21_55963 : (List.range' 55963 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_55963.desc k)) = true := by decide +kernel
theorem cuts_B21_56027 : (List.range' 56027 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56027.desc k)) = true := by decide +kernel
theorem cuts_B21_56091 : (List.range' 56091 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56091.desc k)) = true := by decide +kernel
theorem cuts_B21_56155 : (List.range' 56155 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56155.desc k)) = true := by decide +kernel
theorem cuts_B21_56219 : (List.range' 56219 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56219.desc k)) = true := by decide +kernel
theorem cuts_B21_56283 : (List.range' 56283 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56283.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B21_54811.desc 54811 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_54875.desc 54875 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_54939.desc 54939 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55003.desc 55003 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55067.desc 55067 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55131.desc 55131 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55195.desc 55195 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55259.desc 55259 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55323.desc 55323 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55387.desc 55387 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55451.desc 55451 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55515.desc 55515 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55579.desc 55579 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55643.desc 55643 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55707.desc 55707 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55771.desc 55771 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55835.desc 55835 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55899.desc 55899 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_55963.desc 55963 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56027.desc 56027 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56091.desc 56091 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56155.desc 56155 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56219.desc 56219 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56283.desc 56283 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 54811 56347 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_54811.desc 68187 54811 64 Z3Tree.Checks.B21_54811.chunk_checked hfree) (csem_of_cuts cuts_B21_54811))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_54875.desc 68187 54875 64 Z3Tree.Checks.B21_54875.chunk_checked hfree) (csem_of_cuts cuts_B21_54875))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_54939.desc 68187 54939 64 Z3Tree.Checks.B21_54939.chunk_checked hfree) (csem_of_cuts cuts_B21_54939))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55003.desc 68187 55003 64 Z3Tree.Checks.B21_55003.chunk_checked hfree) (csem_of_cuts cuts_B21_55003))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55067.desc 68187 55067 64 Z3Tree.Checks.B21_55067.chunk_checked hfree) (csem_of_cuts cuts_B21_55067))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55131.desc 68187 55131 64 Z3Tree.Checks.B21_55131.chunk_checked hfree) (csem_of_cuts cuts_B21_55131))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55195.desc 68187 55195 64 Z3Tree.Checks.B21_55195.chunk_checked hfree) (csem_of_cuts cuts_B21_55195))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55259.desc 68187 55259 64 Z3Tree.Checks.B21_55259.chunk_checked hfree) (csem_of_cuts cuts_B21_55259))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55323.desc 68187 55323 64 Z3Tree.Checks.B21_55323.chunk_checked hfree) (csem_of_cuts cuts_B21_55323))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55387.desc 68187 55387 64 Z3Tree.Checks.B21_55387.chunk_checked hfree) (csem_of_cuts cuts_B21_55387))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55451.desc 68187 55451 64 Z3Tree.Checks.B21_55451.chunk_checked hfree) (csem_of_cuts cuts_B21_55451))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55515.desc 68187 55515 64 Z3Tree.Checks.B21_55515.chunk_checked hfree) (csem_of_cuts cuts_B21_55515))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55579.desc 68187 55579 64 Z3Tree.Checks.B21_55579.chunk_checked hfree) (csem_of_cuts cuts_B21_55579))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55643.desc 68187 55643 64 Z3Tree.Checks.B21_55643.chunk_checked hfree) (csem_of_cuts cuts_B21_55643))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55707.desc 68187 55707 64 Z3Tree.Checks.B21_55707.chunk_checked hfree) (csem_of_cuts cuts_B21_55707))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55771.desc 68187 55771 64 Z3Tree.Checks.B21_55771.chunk_checked hfree) (csem_of_cuts cuts_B21_55771))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55835.desc 68187 55835 64 Z3Tree.Checks.B21_55835.chunk_checked hfree) (csem_of_cuts cuts_B21_55835))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55899.desc 68187 55899 64 Z3Tree.Checks.B21_55899.chunk_checked hfree) (csem_of_cuts cuts_B21_55899))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_55963.desc 68187 55963 64 Z3Tree.Checks.B21_55963.chunk_checked hfree) (csem_of_cuts cuts_B21_55963))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56027.desc 68187 56027 64 Z3Tree.Checks.B21_56027.chunk_checked hfree) (csem_of_cuts cuts_B21_56027))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56091.desc 68187 56091 64 Z3Tree.Checks.B21_56091.chunk_checked hfree) (csem_of_cuts cuts_B21_56091))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56155.desc 68187 56155 64 Z3Tree.Checks.B21_56155.chunk_checked hfree) (csem_of_cuts cuts_B21_56155))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56219.desc 68187 56219 64 Z3Tree.Checks.B21_56219.chunk_checked hfree) (csem_of_cuts cuts_B21_56219))
    (bsem_mk (psem_of_all Z3Tree.Checks.B21_56283.desc 68187 56283 64 Z3Tree.Checks.B21_56283.chunk_checked hfree) (csem_of_cuts cuts_B21_56283))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB22_0
