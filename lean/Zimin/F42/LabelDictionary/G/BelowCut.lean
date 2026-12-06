import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.LabelDictionary.Bridge

/-!
# Boundary and dictionary — G.BelowCut: the check (C) for the IDs 0 … 2558

Ten checks of at most 256 IDs by `decide +kernel` over the descriptors `br3N k` (`brQ` below 2559), 900 cut slots, and
the pairs below 2559 (`below_pairs`, from `psem_below`). The composition is in `G.Below`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.BelowCut
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem below_0 : (List.range' 0 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_256 : (List.range' 256 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_512 : (List.range' 512 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_768 : (List.range' 768 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_1024 : (List.range' 1024 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_1280 : (List.range' 1280 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_1536 : (List.range' 1536 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_1792 : (List.range' 1792 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_2048 : (List.range' 2048 256).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_2304 : (List.range' 2304 255).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem below_pairs (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) :
    PSem wordAt3 0 2559 (entriesOf wordAt3 br3N 0 2559) := psem_below hfree
end Zimin.F42.LabelDictionary.G.BelowCut
