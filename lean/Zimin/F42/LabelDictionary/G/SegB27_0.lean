import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B26_76469
import Zimin.F42.Z3Tree.Checks.B26_76501
import Zimin.F42.Z3Tree.Checks.B26_76533
import Zimin.F42.Z3Tree.Checks.B26_76565
import Zimin.F42.Z3Tree.Checks.B26_76597
import Zimin.F42.Z3Tree.Checks.B26_76629
import Zimin.F42.Z3Tree.Checks.B26_76661
import Zimin.F42.Z3Tree.Checks.B26_76693
import Zimin.F42.Z3Tree.Checks.B26_76725
import Zimin.F42.Z3Tree.Checks.B26_76757
import Zimin.F42.Z3Tree.Checks.B26_76789
import Zimin.F42.Z3Tree.Checks.B26_76821
import Zimin.F42.Z3Tree.Checks.B26_76853
import Zimin.F42.Z3Tree.Checks.B26_76885
import Zimin.F42.Z3Tree.Checks.B26_76917
import Zimin.F42.Z3Tree.Checks.B26_76949
import Zimin.F42.Z3Tree.Checks.B26_76981
import Zimin.F42.Z3Tree.Checks.B26_77013
import Zimin.F42.Z3Tree.Checks.B26_77045
import Zimin.F42.Z3Tree.Checks.B26_77077

/-!
# Boundary and dictionary — G.SegB27_0: the check (C) and the pairs of the group SegB27_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 20
pieces, IDs 76469 … 77108, 1056 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB27_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B26_76469 : (List.range' 76469 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76469.desc k)) = true := by decide +kernel
theorem cuts_B26_76501 : (List.range' 76501 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76501.desc k)) = true := by decide +kernel
theorem cuts_B26_76533 : (List.range' 76533 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76533.desc k)) = true := by decide +kernel
theorem cuts_B26_76565 : (List.range' 76565 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76565.desc k)) = true := by decide +kernel
theorem cuts_B26_76597 : (List.range' 76597 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76597.desc k)) = true := by decide +kernel
theorem cuts_B26_76629 : (List.range' 76629 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76629.desc k)) = true := by decide +kernel
theorem cuts_B26_76661 : (List.range' 76661 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76661.desc k)) = true := by decide +kernel
theorem cuts_B26_76693 : (List.range' 76693 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76693.desc k)) = true := by decide +kernel
theorem cuts_B26_76725 : (List.range' 76725 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76725.desc k)) = true := by decide +kernel
theorem cuts_B26_76757 : (List.range' 76757 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76757.desc k)) = true := by decide +kernel
theorem cuts_B26_76789 : (List.range' 76789 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76789.desc k)) = true := by decide +kernel
theorem cuts_B26_76821 : (List.range' 76821 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76821.desc k)) = true := by decide +kernel
theorem cuts_B26_76853 : (List.range' 76853 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76853.desc k)) = true := by decide +kernel
theorem cuts_B26_76885 : (List.range' 76885 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76885.desc k)) = true := by decide +kernel
theorem cuts_B26_76917 : (List.range' 76917 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76917.desc k)) = true := by decide +kernel
theorem cuts_B26_76949 : (List.range' 76949 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76949.desc k)) = true := by decide +kernel
theorem cuts_B26_76981 : (List.range' 76981 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_76981.desc k)) = true := by decide +kernel
theorem cuts_B26_77013 : (List.range' 77013 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_77013.desc k)) = true := by decide +kernel
theorem cuts_B26_77045 : (List.range' 77045 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_77045.desc k)) = true := by decide +kernel
theorem cuts_B26_77077 : (List.range' 77077 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B26_77077.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B26_76469.desc 76469 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76501.desc 76501 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76533.desc 76533 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76565.desc 76565 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76597.desc 76597 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76629.desc 76629 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76661.desc 76661 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76693.desc 76693 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76725.desc 76725 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76757.desc 76757 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76789.desc 76789 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76821.desc 76821 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76853.desc 76853 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76885.desc 76885 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76917.desc 76917 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76949.desc 76949 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_76981.desc 76981 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_77013.desc 77013 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_77045.desc 77045 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B26_77077.desc 77077 32)))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 76469 77109 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76469.desc 77333 76469 32 Z3Tree.Checks.B26_76469.chunk_checked hfree) (csem_of_cuts cuts_B26_76469))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76501.desc 77333 76501 32 Z3Tree.Checks.B26_76501.chunk_checked hfree) (csem_of_cuts cuts_B26_76501))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76533.desc 77333 76533 32 Z3Tree.Checks.B26_76533.chunk_checked hfree) (csem_of_cuts cuts_B26_76533))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76565.desc 77333 76565 32 Z3Tree.Checks.B26_76565.chunk_checked hfree) (csem_of_cuts cuts_B26_76565))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76597.desc 77333 76597 32 Z3Tree.Checks.B26_76597.chunk_checked hfree) (csem_of_cuts cuts_B26_76597))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76629.desc 77333 76629 32 Z3Tree.Checks.B26_76629.chunk_checked hfree) (csem_of_cuts cuts_B26_76629))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76661.desc 77333 76661 32 Z3Tree.Checks.B26_76661.chunk_checked hfree) (csem_of_cuts cuts_B26_76661))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76693.desc 77333 76693 32 Z3Tree.Checks.B26_76693.chunk_checked hfree) (csem_of_cuts cuts_B26_76693))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76725.desc 77333 76725 32 Z3Tree.Checks.B26_76725.chunk_checked hfree) (csem_of_cuts cuts_B26_76725))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76757.desc 77333 76757 32 Z3Tree.Checks.B26_76757.chunk_checked hfree) (csem_of_cuts cuts_B26_76757))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76789.desc 77333 76789 32 Z3Tree.Checks.B26_76789.chunk_checked hfree) (csem_of_cuts cuts_B26_76789))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76821.desc 77333 76821 32 Z3Tree.Checks.B26_76821.chunk_checked hfree) (csem_of_cuts cuts_B26_76821))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76853.desc 77333 76853 32 Z3Tree.Checks.B26_76853.chunk_checked hfree) (csem_of_cuts cuts_B26_76853))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76885.desc 77333 76885 32 Z3Tree.Checks.B26_76885.chunk_checked hfree) (csem_of_cuts cuts_B26_76885))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76917.desc 77333 76917 32 Z3Tree.Checks.B26_76917.chunk_checked hfree) (csem_of_cuts cuts_B26_76917))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76949.desc 77333 76949 32 Z3Tree.Checks.B26_76949.chunk_checked hfree) (csem_of_cuts cuts_B26_76949))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_76981.desc 77333 76981 32 Z3Tree.Checks.B26_76981.chunk_checked hfree) (csem_of_cuts cuts_B26_76981))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_77013.desc 77333 77013 32 Z3Tree.Checks.B26_77013.chunk_checked hfree) (csem_of_cuts cuts_B26_77013))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B26_77045.desc 77333 77045 32 Z3Tree.Checks.B26_77045.chunk_checked hfree) (csem_of_cuts cuts_B26_77045))
    (bsem_mk (psem_of_all Z3Tree.Checks.B26_77077.desc 77333 77077 32 Z3Tree.Checks.B26_77077.chunk_checked hfree) (csem_of_cuts cuts_B26_77077))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB27_0
