import Zimin.F42.Z3Tree.Complete18
import Zimin.F42.Z3Tree.Seg.SegN19_0
import Zimin.F42.Z3Tree.Seg.SegN19_1
import Zimin.F42.Z3Tree.Seg.SegN19_2
import Zimin.F42.Z3Tree.Seg.SegO19_0
import Zimin.F42.Z3Tree.Seg.SegO19_1
import Zimin.F42.Z3Tree.Seg.SegB19_0
import Zimin.F42.Z3Tree.Seg.SegB19_1
import Zimin.F42.Z3Tree.Seg.SegB19_2

/-!
# Full tree — `Complete19`: every binary word of length ≤ 19

From `Complete18` and the segments of length 19:
* `good` — `node` on the IDs 37411 … 46290 (the words of length 19);
* `free` — the words of all IDs below 46291 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 46290; `br` — the checked branches of the IDs 2559 … 37410 (lengths 12 … 18),
  live children below 46291;
* `complete` — for every word `w` of length ≤ 19: `Free 3 w ↔ w` is the word of an ID below 46291.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete19
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 37411 46291 := good_trans (Zimin.F42.Z3Tree.Seg.SegN19_0.seg) (good_trans (Zimin.F42.Z3Tree.Seg.SegN19_1.seg) (Zimin.F42.Z3Tree.Seg.SegN19_2.seg))

theorem free : ∀ i : Fin 77381, i.val < 46291 → Words.Free 3 (rows303 i).word :=
  free_extend 37411 46291 Zimin.F42.Z3Tree.Complete18.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 46291 := igood_trans Zimin.F42.Z3Tree.Complete18.ord (igood_trans (Zimin.F42.Z3Tree.Seg.SegO19_0.seg) (Zimin.F42.Z3Tree.Seg.SegO19_1.seg))

theorem br : ISem 46291 2559 37411 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete18.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB19_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB19_1.seg) (Zimin.F42.Z3Tree.Seg.SegB19_2.seg)))

theorem complete : ∀ w : Word, w.length ≤ 19 → (Words.Free 3 w ↔ w ∈ (List.range 46291).map wordAt3) :=
  complete_upto_of 19 37411 46291 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls19 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete19
