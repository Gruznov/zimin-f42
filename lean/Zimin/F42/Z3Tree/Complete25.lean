import Zimin.F42.Z3Tree.Complete24
import Zimin.F42.Z3Tree.Seg.SegN25_0
import Zimin.F42.Z3Tree.Seg.SegO25_0
import Zimin.F42.Z3Tree.Seg.SegB25_0
import Zimin.F42.Z3Tree.Seg.SegB25_1
import Zimin.F42.Z3Tree.Seg.SegB25_2
import Zimin.F42.Z3Tree.Seg.SegB25_3

/-!
# Full tree — `Complete25`: every binary word of length ≤ 25

From `Complete24` and the segments of length 25:
* `good` — `node` on the IDs 75037 … 76468 (the words of length 25);
* `free` — the words of all IDs below 76469 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 76468; `br` — the checked branches of the IDs 2559 … 75036 (lengths 12 … 24),
  live children below 76469;
* `complete` — for every word `w` of length ≤ 25: `Free 3 w ↔ w` is the word of an ID below 76469.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete25
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 75037 76469 := (Zimin.F42.Z3Tree.Seg.SegN25_0.seg)

theorem free : ∀ i : Fin 77381, i.val < 76469 → Words.Free 3 (rows303 i).word :=
  free_extend 75037 76469 Zimin.F42.Z3Tree.Complete24.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 76469 := igood_trans Zimin.F42.Z3Tree.Complete24.ord (Zimin.F42.Z3Tree.Seg.SegO25_0.seg)

theorem br : ISem 76469 2559 75037 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete24.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB25_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB25_1.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB25_2.seg) (Zimin.F42.Z3Tree.Seg.SegB25_3.seg))))

theorem complete : ∀ w : Word, w.length ≤ 25 → (Words.Free 3 w ↔ w ∈ (List.range 76469).map wordAt3) :=
  complete_upto_of 25 75037 76469 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls25 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete25
