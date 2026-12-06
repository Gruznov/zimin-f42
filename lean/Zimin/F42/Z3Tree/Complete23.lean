import Zimin.F42.Z3Tree.Complete22
import Zimin.F42.Z3Tree.Seg.SegN23_0
import Zimin.F42.Z3Tree.Seg.SegN23_1
import Zimin.F42.Z3Tree.Seg.SegO23_0
import Zimin.F42.Z3Tree.Seg.SegB23_0
import Zimin.F42.Z3Tree.Seg.SegB23_1
import Zimin.F42.Z3Tree.Seg.SegB23_2
import Zimin.F42.Z3Tree.Seg.SegB23_3

/-!
# Full tree — `Complete23`: every binary word of length ≤ 23

From `Complete22` and the segments of length 23:
* `good` — `node` on the IDs 68187 … 72390 (the words of length 23);
* `free` — the words of all IDs below 72391 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 72390; `br` — the checked branches of the IDs 2559 … 68186 (lengths 12 … 22),
  live children below 72391;
* `complete` — for every word `w` of length ≤ 23: `Free 3 w ↔ w` is the word of an ID below 72391.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete23
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 68187 72391 := good_trans (Zimin.F42.Z3Tree.Seg.SegN23_0.seg) (Zimin.F42.Z3Tree.Seg.SegN23_1.seg)

theorem free : ∀ i : Fin 77381, i.val < 72391 → Words.Free 3 (rows303 i).word :=
  free_extend 68187 72391 Zimin.F42.Z3Tree.Complete22.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 72391 := igood_trans Zimin.F42.Z3Tree.Complete22.ord (Zimin.F42.Z3Tree.Seg.SegO23_0.seg)

theorem br : ISem 72391 2559 68187 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete22.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB23_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB23_1.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB23_2.seg) (Zimin.F42.Z3Tree.Seg.SegB23_3.seg))))

theorem complete : ∀ w : Word, w.length ≤ 23 → (Words.Free 3 w ↔ w ∈ (List.range 72391).map wordAt3) :=
  complete_upto_of 23 68187 72391 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls23 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete23
