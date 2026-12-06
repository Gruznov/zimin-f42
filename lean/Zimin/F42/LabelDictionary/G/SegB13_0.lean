import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B12_02559
import Zimin.F42.Z3Tree.Checks.B12_02687
import Zimin.F42.Z3Tree.Checks.B12_02815
import Zimin.F42.Z3Tree.Checks.B12_02943
import Zimin.F42.Z3Tree.Checks.B12_03071
import Zimin.F42.Z3Tree.Checks.B12_03199
import Zimin.F42.Z3Tree.Checks.B12_03327
import Zimin.F42.Z3Tree.Checks.B12_03455
import Zimin.F42.Z3Tree.Checks.B12_03583
import Zimin.F42.Z3Tree.Checks.B12_03711
import Zimin.F42.Z3Tree.Checks.B12_03839
import Zimin.F42.Z3Tree.Checks.B12_03967
import Zimin.F42.Z3Tree.Checks.B12_04095

/-!
# Boundary and dictionary — G.SegB13_0: the check (C) and the pairs of the group SegB13_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 13
pieces, IDs 2559 … 4218, 836 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB13_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B12_02559 : (List.range' 2559 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_02559.desc k)) = true := by decide +kernel
theorem cuts_B12_02687 : (List.range' 2687 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_02687.desc k)) = true := by decide +kernel
theorem cuts_B12_02815 : (List.range' 2815 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_02815.desc k)) = true := by decide +kernel
theorem cuts_B12_02943 : (List.range' 2943 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_02943.desc k)) = true := by decide +kernel
theorem cuts_B12_03071 : (List.range' 3071 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_03071.desc k)) = true := by decide +kernel
theorem cuts_B12_03199 : (List.range' 3199 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_03199.desc k)) = true := by decide +kernel
theorem cuts_B12_03327 : (List.range' 3327 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_03327.desc k)) = true := by decide +kernel
theorem cuts_B12_03455 : (List.range' 3455 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_03455.desc k)) = true := by decide +kernel
theorem cuts_B12_03583 : (List.range' 3583 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_03583.desc k)) = true := by decide +kernel
theorem cuts_B12_03711 : (List.range' 3711 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_03711.desc k)) = true := by decide +kernel
theorem cuts_B12_03839 : (List.range' 3839 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_03839.desc k)) = true := by decide +kernel
theorem cuts_B12_03967 : (List.range' 3967 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_03967.desc k)) = true := by decide +kernel
theorem cuts_B12_04095 : (List.range' 4095 124).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B12_04095.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B12_02559.desc 2559 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_02687.desc 2687 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_02815.desc 2815 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_02943.desc 2943 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_03071.desc 3071 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_03199.desc 3199 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_03327.desc 3327 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_03455.desc 3455 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_03583.desc 3583 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_03711.desc 3711 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_03839.desc 3839 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_03967.desc 3967 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B12_04095.desc 4095 124))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 2559 4219 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_02559.desc 6703 2559 128 Z3Tree.Checks.B12_02559.chunk_checked hfree) (csem_of_cuts cuts_B12_02559))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_02687.desc 6703 2687 128 Z3Tree.Checks.B12_02687.chunk_checked hfree) (csem_of_cuts cuts_B12_02687))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_02815.desc 6703 2815 128 Z3Tree.Checks.B12_02815.chunk_checked hfree) (csem_of_cuts cuts_B12_02815))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_02943.desc 6703 2943 128 Z3Tree.Checks.B12_02943.chunk_checked hfree) (csem_of_cuts cuts_B12_02943))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_03071.desc 6703 3071 128 Z3Tree.Checks.B12_03071.chunk_checked hfree) (csem_of_cuts cuts_B12_03071))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_03199.desc 6703 3199 128 Z3Tree.Checks.B12_03199.chunk_checked hfree) (csem_of_cuts cuts_B12_03199))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_03327.desc 6703 3327 128 Z3Tree.Checks.B12_03327.chunk_checked hfree) (csem_of_cuts cuts_B12_03327))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_03455.desc 6703 3455 128 Z3Tree.Checks.B12_03455.chunk_checked hfree) (csem_of_cuts cuts_B12_03455))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_03583.desc 6703 3583 128 Z3Tree.Checks.B12_03583.chunk_checked hfree) (csem_of_cuts cuts_B12_03583))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_03711.desc 6703 3711 128 Z3Tree.Checks.B12_03711.chunk_checked hfree) (csem_of_cuts cuts_B12_03711))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_03839.desc 6703 3839 128 Z3Tree.Checks.B12_03839.chunk_checked hfree) (csem_of_cuts cuts_B12_03839))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B12_03967.desc 6703 3967 128 Z3Tree.Checks.B12_03967.chunk_checked hfree) (csem_of_cuts cuts_B12_03967))
    (bsem_mk (psem_of_all Z3Tree.Checks.B12_04095.desc 6703 4095 124 Z3Tree.Checks.B12_04095.chunk_checked hfree) (csem_of_cuts cuts_B12_04095)))))))))))))
end Zimin.F42.LabelDictionary.G.SegB13_0
