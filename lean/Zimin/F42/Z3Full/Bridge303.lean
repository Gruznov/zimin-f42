import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto12.Count12

/-!
# Z3Full — the bridge to `Z3Upto12`

* `get303_lt`, `rows303_lt`, `tails303_lt` — below 4352 the full table is `getQ` (by definition).
* `br3_lt`, `lenOf3_lt`, `wordAt3_lt` — the same for the branch descriptors (below 2559), the length class (below
  4219) and the words (below 4352).
* `free_below12_303` — `Nodes12.free_below12` on the full table: the words of all IDs below 4219 are free.
* `words12_eq`, `complete12_303` — the first 4219 words of the full table are `words12`, so `Complete12.complete12`
  holds for them: for every word `w` of length ≤ 12, `Free 3 w ↔ w` is one of these words.

The freeness and completeness results concern the IDs below 4219 only; the equalities with the table of `Z3Upto12`
(`get303_lt`, `rows303_lt`, `tails303_lt`, `wordAt3_lt`) hold below 4352.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Bridge303
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12

theorem get303_lt (i : Fin 77381) (h : i.val < 4352) : get303 i = getQ i := by
  unfold get303
  rw [if_pos h]

theorem rows303_lt (i : Fin 77381) (h : i.val < 4352) : rows303 i = rowsQ i := by
  unfold rows303 rowsQ
  rw [get303_lt i h]

theorem tails303_lt (i : Fin 77381) (h : i.val < 4352) : tails303 i = tailsQ i := by
  unfold tails303 tailsQ
  rw [get303_lt i h]

theorem br3_lt (i : Fin 77381) (h : i.val < 2559) : br3 i = brQ i := by
  unfold br3
  rw [if_pos h]

theorem lenOf3_lt (k : ℕ) (h : k < 4219) : lenOf3 k = lenOf k := by
  unfold lenOf3
  rw [if_pos h]

theorem wordAt3_lt (k : ℕ) (hk : k < 4352) : wordAt3 k = wordAtQ k := by
  unfold wordAt3 wordAtQ
  rw [dif_pos (by omega : k < 77381), dif_pos (by omega : k < 77381)]
  exact congrArg Row.word (rows303_lt ⟨k, by omega⟩ hk)

theorem free_below12_303 : ∀ i : Fin 77381, i.val < 4219 → Words.Free 3 (rows303 i).word := by
  intro i hi
  rw [rows303_lt i (by omega)]
  exact Z3Upto12.Nodes12.free_below12 i hi

theorem words12_eq : (List.range 4219).map wordAt3 = words12 := by
  unfold words12
  exact List.map_congr_left (fun k hk => wordAt3_lt k (by have := List.mem_range.mp hk; omega))

theorem complete12_303 : ∀ w : Word, w.length ≤ 12 → (Words.Free 3 w ↔ w ∈ (List.range 4219).map wordAt3) := by
  intro w hw
  rw [words12_eq]
  exact Z3Upto12.Complete12.complete12 w hw
end Zimin.F42.Z3Full.Bridge303
