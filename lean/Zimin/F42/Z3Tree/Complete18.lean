import Zimin.F42.Z3Tree.Complete17
import Zimin.F42.Z3Tree.Seg.SegN18_0
import Zimin.F42.Z3Tree.Seg.SegN18_1
import Zimin.F42.Z3Tree.Seg.SegN18_2
import Zimin.F42.Z3Tree.Seg.SegO18_0
import Zimin.F42.Z3Tree.Seg.SegO18_1
import Zimin.F42.Z3Tree.Seg.SegB18_0
import Zimin.F42.Z3Tree.Seg.SegB18_1
import Zimin.F42.Z3Tree.Seg.SegB18_2

/-!
# Full tree — `Complete18`: every binary word of length ≤ 18

From `Complete17` and the segments of length 18:
* `good` — `node` on the IDs 28897 … 37410 (the words of length 18);
* `free` — the words of all IDs below 37411 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 37410; `br` — the checked branches of the IDs 2559 … 28896 (lengths 12 … 17),
  live children below 37411;
* `complete` — for every word `w` of length ≤ 18: `Free 3 w ↔ w` is the word of an ID below 37411.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete18
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 28897 37411 := good_trans (Zimin.F42.Z3Tree.Seg.SegN18_0.seg) (good_trans (Zimin.F42.Z3Tree.Seg.SegN18_1.seg) (Zimin.F42.Z3Tree.Seg.SegN18_2.seg))

theorem free : ∀ i : Fin 77381, i.val < 37411 → Words.Free 3 (rows303 i).word :=
  free_extend 28897 37411 Zimin.F42.Z3Tree.Complete17.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 37411 := igood_trans Zimin.F42.Z3Tree.Complete17.ord (igood_trans (Zimin.F42.Z3Tree.Seg.SegO18_0.seg) (Zimin.F42.Z3Tree.Seg.SegO18_1.seg))

theorem br : ISem 37411 2559 28897 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete17.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB18_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB18_1.seg) (Zimin.F42.Z3Tree.Seg.SegB18_2.seg)))

theorem complete : ∀ w : Word, w.length ≤ 18 → (Words.Free 3 w ↔ w ∈ (List.range 37411).map wordAt3) :=
  complete_upto_of 18 28897 37411 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls18 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete18
