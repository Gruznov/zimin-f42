import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.G.BelowCut

/-!
# Boundary and dictionary — G.Below: the pairs and the check (C) of the IDs 0 … 2558

`upto_2559` joins the ten checks of `G.BelowCut` over the adjacent ranges of IDs `[0, 256)`, `[256, 512)`, …,
`[2304, 2559)` by `all_range_split`. `bsem` — the pair semantics of these IDs together with (C).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.Below
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem upto_2559 : (List.range' 0 2559).all (fun k => cutsIn Dict.dict (br3N k)) = true := by
  have h512 : (List.range' 0 512).all (fun k => cutsIn Dict.dict (br3N k)) = true :=
    all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 256) (n₂ := 256) G.BelowCut.below_0 G.BelowCut.below_256
  have h768 : (List.range' 0 768).all (fun k => cutsIn Dict.dict (br3N k)) = true :=
    all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 512) (n₂ := 256) h512 G.BelowCut.below_512
  have h1024 : (List.range' 0 1024).all (fun k => cutsIn Dict.dict (br3N k)) = true :=
    all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 768) (n₂ := 256) h768 G.BelowCut.below_768
  have h1280 : (List.range' 0 1280).all (fun k => cutsIn Dict.dict (br3N k)) = true :=
    all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 1024) (n₂ := 256) h1024 G.BelowCut.below_1024
  have h1536 : (List.range' 0 1536).all (fun k => cutsIn Dict.dict (br3N k)) = true :=
    all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 1280) (n₂ := 256) h1280 G.BelowCut.below_1280
  have h1792 : (List.range' 0 1792).all (fun k => cutsIn Dict.dict (br3N k)) = true :=
    all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 1536) (n₂ := 256) h1536 G.BelowCut.below_1536
  have h2048 : (List.range' 0 2048).all (fun k => cutsIn Dict.dict (br3N k)) = true :=
    all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 1792) (n₂ := 256) h1792 G.BelowCut.below_1792
  have h2304 : (List.range' 0 2304).all (fun k => cutsIn Dict.dict (br3N k)) = true :=
    all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 2048) (n₂ := 256) h2048 G.BelowCut.below_2048
  exact all_range_split (f := fun k => cutsIn Dict.dict (br3N k)) (s := 0) (n₁ := 2304) (n₂ := 255) h2304 G.BelowCut.below_2304
def segEntries : List (Word × Word) := entriesOf wordAt3 br3N 0 2559
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 0 2559 segEntries :=
  bsem_mk (psem_below hfree) (csem_of_cuts upto_2559)
end Zimin.F42.LabelDictionary.G.Below
