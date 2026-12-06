import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B21_59419
import Zimin.F42.Z3Tree.Checks.B21_59483
import Zimin.F42.Z3Tree.Checks.B21_59547
import Zimin.F42.Z3Tree.Checks.B21_59611
import Zimin.F42.Z3Tree.Checks.B21_59675
import Zimin.F42.Z3Tree.Checks.B21_59739
import Zimin.F42.Z3Tree.Checks.B21_59803
import Zimin.F42.Z3Tree.Checks.B21_59867
import Zimin.F42.Z3Tree.Checks.B21_59931
import Zimin.F42.Z3Tree.Checks.B21_59995
import Zimin.F42.Z3Tree.Checks.B21_60059
import Zimin.F42.Z3Tree.Checks.B21_60123
import Zimin.F42.Z3Tree.Checks.B21_60187
import Zimin.F42.Z3Tree.Checks.B21_60251
import Zimin.F42.Z3Tree.Checks.B21_60315
import Zimin.F42.Z3Tree.Checks.B21_60379
import Zimin.F42.Z3Tree.Checks.B21_60443
import Zimin.F42.Z3Tree.Checks.B21_60507
import Zimin.F42.Z3Tree.Checks.B21_60571
import Zimin.F42.Z3Tree.Checks.B21_60635
import Zimin.F42.Z3Tree.Checks.B21_60699
import Zimin.F42.Z3Tree.Checks.B21_60763
import Zimin.F42.Z3Tree.Checks.B21_60827
import Zimin.F42.Z3Tree.Checks.B21_60891

/-!
# Boundary and dictionary — G.SegB22_3: the check (C) and the pairs of the group SegB22_3

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 59419 … 60954, 1838 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB22_3
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B21_59419 : (List.range' 59419 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59419.desc k)) = true := by decide +kernel
theorem cuts_B21_59483 : (List.range' 59483 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59483.desc k)) = true := by decide +kernel
theorem cuts_B21_59547 : (List.range' 59547 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59547.desc k)) = true := by decide +kernel
theorem cuts_B21_59611 : (List.range' 59611 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59611.desc k)) = true := by decide +kernel
theorem cuts_B21_59675 : (List.range' 59675 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59675.desc k)) = true := by decide +kernel
theorem cuts_B21_59739 : (List.range' 59739 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59739.desc k)) = true := by decide +kernel
theorem cuts_B21_59803 : (List.range' 59803 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59803.desc k)) = true := by decide +kernel
theorem cuts_B21_59867 : (List.range' 59867 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59867.desc k)) = true := by decide +kernel
theorem cuts_B21_59931 : (List.range' 59931 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59931.desc k)) = true := by decide +kernel
theorem cuts_B21_59995 : (List.range' 59995 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59995.desc k)) = true := by decide +kernel
theorem cuts_B21_60059 : (List.range' 60059 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60059.desc k)) = true := by decide +kernel
theorem cuts_B21_60123 : (List.range' 60123 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60123.desc k)) = true := by decide +kernel
theorem cuts_B21_60187 : (List.range' 60187 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60187.desc k)) = true := by decide +kernel
theorem cuts_B21_60251 : (List.range' 60251 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60251.desc k)) = true := by decide +kernel
theorem cuts_B21_60315 : (List.range' 60315 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60315.desc k)) = true := by decide +kernel
theorem cuts_B21_60379 : (List.range' 60379 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60379.desc k)) = true := by decide +kernel
theorem cuts_B21_60443 : (List.range' 60443 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60443.desc k)) = true := by decide +kernel
theorem cuts_B21_60507 : (List.range' 60507 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60507.desc k)) = true := by decide +kernel
theorem cuts_B21_60571 : (List.range' 60571 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60571.desc k)) = true := by decide +kernel
theorem cuts_B21_60635 : (List.range' 60635 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60635.desc k)) = true := by decide +kernel
theorem cuts_B21_60699 : (List.range' 60699 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60699.desc k)) = true := by decide +kernel
theorem cuts_B21_60763 : (List.range' 60763 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60763.desc k)) = true := by decide +kernel
theorem cuts_B21_60827 : (List.range' 60827 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60827.desc k)) = true := by decide +kernel
theorem cuts_B21_60891 : (List.range' 60891 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60891.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B21_59419.desc 59419 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59483.desc 59483 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59547.desc 59547 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59611.desc 59611 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59675.desc 59675 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59739.desc 59739 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59803.desc 59803 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59867.desc 59867 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59931.desc 59931 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59995.desc 59995 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60059.desc 60059 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60123.desc 60123 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60187.desc 60187 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60251.desc 60251 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60315.desc 60315 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60379.desc 60379 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60443.desc 60443 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60507.desc 60507 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60571.desc 60571 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60635.desc 60635 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60699.desc 60699 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60763.desc 60763 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60827.desc 60827 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_60891.desc 60891 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 59419 60955 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59419.desc 68187 59419 64 Z3Tree.Checks.B21_59419.chunk_checked hfree) (csem_of_cuts cuts_B21_59419))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59483.desc 68187 59483 64 Z3Tree.Checks.B21_59483.chunk_checked hfree) (csem_of_cuts cuts_B21_59483))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59547.desc 68187 59547 64 Z3Tree.Checks.B21_59547.chunk_checked hfree) (csem_of_cuts cuts_B21_59547))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59611.desc 68187 59611 64 Z3Tree.Checks.B21_59611.chunk_checked hfree) (csem_of_cuts cuts_B21_59611))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59675.desc 68187 59675 64 Z3Tree.Checks.B21_59675.chunk_checked hfree) (csem_of_cuts cuts_B21_59675))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59739.desc 68187 59739 64 Z3Tree.Checks.B21_59739.chunk_checked hfree) (csem_of_cuts cuts_B21_59739))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59803.desc 68187 59803 64 Z3Tree.Checks.B21_59803.chunk_checked hfree) (csem_of_cuts cuts_B21_59803))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59867.desc 68187 59867 64 Z3Tree.Checks.B21_59867.chunk_checked hfree) (csem_of_cuts cuts_B21_59867))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59931.desc 68187 59931 64 Z3Tree.Checks.B21_59931.chunk_checked hfree) (csem_of_cuts cuts_B21_59931))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59995.desc 68187 59995 64 Z3Tree.Checks.B21_59995.chunk_checked hfree) (csem_of_cuts cuts_B21_59995))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60059.desc 68187 60059 64 Z3Tree.Checks.B21_60059.chunk_checked hfree) (csem_of_cuts cuts_B21_60059))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60123.desc 68187 60123 64 Z3Tree.Checks.B21_60123.chunk_checked hfree) (csem_of_cuts cuts_B21_60123))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60187.desc 68187 60187 64 Z3Tree.Checks.B21_60187.chunk_checked hfree) (csem_of_cuts cuts_B21_60187))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60251.desc 68187 60251 64 Z3Tree.Checks.B21_60251.chunk_checked hfree) (csem_of_cuts cuts_B21_60251))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60315.desc 68187 60315 64 Z3Tree.Checks.B21_60315.chunk_checked hfree) (csem_of_cuts cuts_B21_60315))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60379.desc 68187 60379 64 Z3Tree.Checks.B21_60379.chunk_checked hfree) (csem_of_cuts cuts_B21_60379))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60443.desc 68187 60443 64 Z3Tree.Checks.B21_60443.chunk_checked hfree) (csem_of_cuts cuts_B21_60443))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60507.desc 68187 60507 64 Z3Tree.Checks.B21_60507.chunk_checked hfree) (csem_of_cuts cuts_B21_60507))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60571.desc 68187 60571 64 Z3Tree.Checks.B21_60571.chunk_checked hfree) (csem_of_cuts cuts_B21_60571))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60635.desc 68187 60635 64 Z3Tree.Checks.B21_60635.chunk_checked hfree) (csem_of_cuts cuts_B21_60635))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60699.desc 68187 60699 64 Z3Tree.Checks.B21_60699.chunk_checked hfree) (csem_of_cuts cuts_B21_60699))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60763.desc 68187 60763 64 Z3Tree.Checks.B21_60763.chunk_checked hfree) (csem_of_cuts cuts_B21_60763))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60827.desc 68187 60827 64 Z3Tree.Checks.B21_60827.chunk_checked hfree) (csem_of_cuts cuts_B21_60827))
    (bsem_mk (psem_of_all Z3Tree.Checks.B21_60891.desc 68187 60891 64 Z3Tree.Checks.B21_60891.chunk_checked hfree) (csem_of_cuts cuts_B21_60891))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB22_3
