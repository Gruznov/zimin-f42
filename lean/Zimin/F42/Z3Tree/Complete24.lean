import Zimin.F42.Z3Tree.Complete23
import Zimin.F42.Z3Tree.Seg.SegN24_0
import Zimin.F42.Z3Tree.Seg.SegO24_0
import Zimin.F42.Z3Tree.Seg.SegB24_0
import Zimin.F42.Z3Tree.Seg.SegB24_1
import Zimin.F42.Z3Tree.Seg.SegB24_2

/-!
# Full tree — `Complete24`: every binary word of length ≤ 24

From `Complete23` and the segments of length 24:
* `good` — `node` on the IDs 72391 … 75036 (the words of length 24);
* `free` — the words of all IDs below 75037 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 75036; `br` — the checked branches of the IDs 2559 … 72390 (lengths 12 … 23),
  live children below 75037;
* `complete` — for every word `w` of length ≤ 24: `Free 3 w ↔ w` is the word of an ID below 75037.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete24
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 72391 75037 := (Zimin.F42.Z3Tree.Seg.SegN24_0.seg)

theorem free : ∀ i : Fin 77381, i.val < 75037 → Words.Free 3 (rows303 i).word :=
  free_extend 72391 75037 Zimin.F42.Z3Tree.Complete23.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 75037 := igood_trans Zimin.F42.Z3Tree.Complete23.ord (Zimin.F42.Z3Tree.Seg.SegO24_0.seg)

theorem br : ISem 75037 2559 72391 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete23.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB24_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB24_1.seg) (Zimin.F42.Z3Tree.Seg.SegB24_2.seg)))

theorem complete : ∀ w : Word, w.length ≤ 24 → (Words.Free 3 w ↔ w ∈ (List.range 75037).map wordAt3) :=
  complete_upto_of 24 72391 75037 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls24 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete24
