import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Seg.SegN13_0
import Zimin.F42.Z3Tree.Seg.SegO13_0
import Zimin.F42.Z3Tree.Seg.SegB13_0

/-!
# Full tree — `Complete13`: every binary word of length ≤ 13

From `Z3Upto12` (through `Bridge303`) and the segments of length 13:
* `good` — `node` on the IDs 4219 … 6702 (the words of length 13);
* `free` — the words of all IDs below 6703 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 6702; `br` — the checked branches of the IDs 2559 … 4218 (length 12),
  live children below 6703;
* `complete` — for every word `w` of length ≤ 13: `Free 3 w ↔ w` is the word of an ID below 6703.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete13
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 4219 6703 := (Zimin.F42.Z3Tree.Seg.SegN13_0.seg)

theorem free : ∀ i : Fin 77381, i.val < 6703 → Words.Free 3 (rows303 i).word :=
  free_extend 4219 6703 Bridge303.free_below12_303 (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 6703 := (Zimin.F42.Z3Tree.Seg.SegO13_0.seg)

theorem br : ISem 6703 2559 4219 := (Zimin.F42.Z3Tree.Seg.SegB13_0.seg)

theorem complete : ∀ w : Word, w.length ≤ 13 → (Words.Free 3 w ↔ w ∈ (List.range 6703).map wordAt3) :=
  complete_upto_of 13 4219 6703 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls13 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete13
