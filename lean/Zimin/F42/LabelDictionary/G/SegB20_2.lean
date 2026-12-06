import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B19_43619
import Zimin.F42.Z3Tree.Checks.B19_43747
import Zimin.F42.Z3Tree.Checks.B19_43875
import Zimin.F42.Z3Tree.Checks.B19_44003
import Zimin.F42.Z3Tree.Checks.B19_44131
import Zimin.F42.Z3Tree.Checks.B19_44259
import Zimin.F42.Z3Tree.Checks.B19_44387
import Zimin.F42.Z3Tree.Checks.B19_44515
import Zimin.F42.Z3Tree.Checks.B19_44643
import Zimin.F42.Z3Tree.Checks.B19_44771
import Zimin.F42.Z3Tree.Checks.B19_44899
import Zimin.F42.Z3Tree.Checks.B19_45027
import Zimin.F42.Z3Tree.Checks.B19_45155
import Zimin.F42.Z3Tree.Checks.B19_45283
import Zimin.F42.Z3Tree.Checks.B19_45411
import Zimin.F42.Z3Tree.Checks.B19_45539
import Zimin.F42.Z3Tree.Checks.B19_45667
import Zimin.F42.Z3Tree.Checks.B19_45795
import Zimin.F42.Z3Tree.Checks.B19_45923
import Zimin.F42.Z3Tree.Checks.B19_46051
import Zimin.F42.Z3Tree.Checks.B19_46179

/-!
# Boundary and dictionary — G.SegB20_2: the check (C) and the pairs of the group SegB20_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 21
pieces, IDs 43619 … 46290, 2740 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB20_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B19_43619 : (List.range' 43619 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_43619.desc k)) = true := by decide +kernel
theorem cuts_B19_43747 : (List.range' 43747 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_43747.desc k)) = true := by decide +kernel
theorem cuts_B19_43875 : (List.range' 43875 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_43875.desc k)) = true := by decide +kernel
theorem cuts_B19_44003 : (List.range' 44003 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_44003.desc k)) = true := by decide +kernel
theorem cuts_B19_44131 : (List.range' 44131 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_44131.desc k)) = true := by decide +kernel
theorem cuts_B19_44259 : (List.range' 44259 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_44259.desc k)) = true := by decide +kernel
theorem cuts_B19_44387 : (List.range' 44387 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_44387.desc k)) = true := by decide +kernel
theorem cuts_B19_44515 : (List.range' 44515 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_44515.desc k)) = true := by decide +kernel
theorem cuts_B19_44643 : (List.range' 44643 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_44643.desc k)) = true := by decide +kernel
theorem cuts_B19_44771 : (List.range' 44771 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_44771.desc k)) = true := by decide +kernel
theorem cuts_B19_44899 : (List.range' 44899 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_44899.desc k)) = true := by decide +kernel
theorem cuts_B19_45027 : (List.range' 45027 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_45027.desc k)) = true := by decide +kernel
theorem cuts_B19_45155 : (List.range' 45155 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_45155.desc k)) = true := by decide +kernel
theorem cuts_B19_45283 : (List.range' 45283 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_45283.desc k)) = true := by decide +kernel
theorem cuts_B19_45411 : (List.range' 45411 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_45411.desc k)) = true := by decide +kernel
theorem cuts_B19_45539 : (List.range' 45539 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_45539.desc k)) = true := by decide +kernel
theorem cuts_B19_45667 : (List.range' 45667 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_45667.desc k)) = true := by decide +kernel
theorem cuts_B19_45795 : (List.range' 45795 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_45795.desc k)) = true := by decide +kernel
theorem cuts_B19_45923 : (List.range' 45923 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_45923.desc k)) = true := by decide +kernel
theorem cuts_B19_46051 : (List.range' 46051 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_46051.desc k)) = true := by decide +kernel
theorem cuts_B19_46179 : (List.range' 46179 112).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_46179.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B19_43619.desc 43619 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_43747.desc 43747 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_43875.desc 43875 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_44003.desc 44003 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_44131.desc 44131 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_44259.desc 44259 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_44387.desc 44387 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_44515.desc 44515 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_44643.desc 44643 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_44771.desc 44771 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_44899.desc 44899 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_45027.desc 45027 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_45155.desc 45155 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_45283.desc 45283 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_45411.desc 45411 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_45539.desc 45539 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_45667.desc 45667 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_45795.desc 45795 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_45923.desc 45923 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_46051.desc 46051 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_46179.desc 46179 112))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 43619 46291 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_43619.desc 54811 43619 128 Z3Tree.Checks.B19_43619.chunk_checked hfree) (csem_of_cuts cuts_B19_43619))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_43747.desc 54811 43747 128 Z3Tree.Checks.B19_43747.chunk_checked hfree) (csem_of_cuts cuts_B19_43747))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_43875.desc 54811 43875 128 Z3Tree.Checks.B19_43875.chunk_checked hfree) (csem_of_cuts cuts_B19_43875))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_44003.desc 54811 44003 128 Z3Tree.Checks.B19_44003.chunk_checked hfree) (csem_of_cuts cuts_B19_44003))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_44131.desc 54811 44131 128 Z3Tree.Checks.B19_44131.chunk_checked hfree) (csem_of_cuts cuts_B19_44131))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_44259.desc 54811 44259 128 Z3Tree.Checks.B19_44259.chunk_checked hfree) (csem_of_cuts cuts_B19_44259))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_44387.desc 54811 44387 128 Z3Tree.Checks.B19_44387.chunk_checked hfree) (csem_of_cuts cuts_B19_44387))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_44515.desc 54811 44515 128 Z3Tree.Checks.B19_44515.chunk_checked hfree) (csem_of_cuts cuts_B19_44515))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_44643.desc 54811 44643 128 Z3Tree.Checks.B19_44643.chunk_checked hfree) (csem_of_cuts cuts_B19_44643))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_44771.desc 54811 44771 128 Z3Tree.Checks.B19_44771.chunk_checked hfree) (csem_of_cuts cuts_B19_44771))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_44899.desc 54811 44899 128 Z3Tree.Checks.B19_44899.chunk_checked hfree) (csem_of_cuts cuts_B19_44899))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_45027.desc 54811 45027 128 Z3Tree.Checks.B19_45027.chunk_checked hfree) (csem_of_cuts cuts_B19_45027))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_45155.desc 54811 45155 128 Z3Tree.Checks.B19_45155.chunk_checked hfree) (csem_of_cuts cuts_B19_45155))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_45283.desc 54811 45283 128 Z3Tree.Checks.B19_45283.chunk_checked hfree) (csem_of_cuts cuts_B19_45283))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_45411.desc 54811 45411 128 Z3Tree.Checks.B19_45411.chunk_checked hfree) (csem_of_cuts cuts_B19_45411))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_45539.desc 54811 45539 128 Z3Tree.Checks.B19_45539.chunk_checked hfree) (csem_of_cuts cuts_B19_45539))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_45667.desc 54811 45667 128 Z3Tree.Checks.B19_45667.chunk_checked hfree) (csem_of_cuts cuts_B19_45667))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_45795.desc 54811 45795 128 Z3Tree.Checks.B19_45795.chunk_checked hfree) (csem_of_cuts cuts_B19_45795))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_45923.desc 54811 45923 128 Z3Tree.Checks.B19_45923.chunk_checked hfree) (csem_of_cuts cuts_B19_45923))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_46051.desc 54811 46051 128 Z3Tree.Checks.B19_46051.chunk_checked hfree) (csem_of_cuts cuts_B19_46051))
    (bsem_mk (psem_of_all Z3Tree.Checks.B19_46179.desc 54811 46179 112 Z3Tree.Checks.B19_46179.chunk_checked hfree) (csem_of_cuts cuts_B19_46179)))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB20_2
