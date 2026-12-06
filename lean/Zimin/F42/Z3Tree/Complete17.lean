import Zimin.F42.Z3Tree.Complete16
import Zimin.F42.Z3Tree.Seg.SegN17_0
import Zimin.F42.Z3Tree.Seg.SegN17_1
import Zimin.F42.Z3Tree.Seg.SegN17_2
import Zimin.F42.Z3Tree.Seg.SegO17_0
import Zimin.F42.Z3Tree.Seg.SegO17_1
import Zimin.F42.Z3Tree.Seg.SegB17_0
import Zimin.F42.Z3Tree.Seg.SegB17_1
import Zimin.F42.Z3Tree.Seg.SegB17_2

/-!
# Full tree — `Complete17`: every binary word of length ≤ 17

From `Complete16` and the segments of length 17:
* `good` — `node` on the IDs 21353 … 28896 (the words of length 17);
* `free` — the words of all IDs below 28897 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 28896; `br` — the checked branches of the IDs 2559 … 21352 (lengths 12 … 16),
  live children below 28897;
* `complete` — for every word `w` of length ≤ 17: `Free 3 w ↔ w` is the word of an ID below 28897.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete17
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 21353 28897 := good_trans (Zimin.F42.Z3Tree.Seg.SegN17_0.seg) (good_trans (Zimin.F42.Z3Tree.Seg.SegN17_1.seg) (Zimin.F42.Z3Tree.Seg.SegN17_2.seg))

theorem free : ∀ i : Fin 77381, i.val < 28897 → Words.Free 3 (rows303 i).word :=
  free_extend 21353 28897 Zimin.F42.Z3Tree.Complete16.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 28897 := igood_trans Zimin.F42.Z3Tree.Complete16.ord (igood_trans (Zimin.F42.Z3Tree.Seg.SegO17_0.seg) (Zimin.F42.Z3Tree.Seg.SegO17_1.seg))

theorem br : ISem 28897 2559 21353 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete16.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB17_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB17_1.seg) (Zimin.F42.Z3Tree.Seg.SegB17_2.seg)))

theorem complete : ∀ w : Word, w.length ≤ 17 → (Words.Free 3 w ↔ w ∈ (List.range 28897).map wordAt3) :=
  complete_upto_of 17 21353 28897 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls17 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete17
