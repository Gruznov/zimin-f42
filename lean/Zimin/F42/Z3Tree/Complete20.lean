import Zimin.F42.Z3Tree.Complete19
import Zimin.F42.Z3Tree.Seg.SegN20_0
import Zimin.F42.Z3Tree.Seg.SegN20_1
import Zimin.F42.Z3Tree.Seg.SegN20_2
import Zimin.F42.Z3Tree.Seg.SegO20_0
import Zimin.F42.Z3Tree.Seg.SegO20_1
import Zimin.F42.Z3Tree.Seg.SegB20_0
import Zimin.F42.Z3Tree.Seg.SegB20_1
import Zimin.F42.Z3Tree.Seg.SegB20_2

/-!
# Full tree — `Complete20`: every binary word of length ≤ 20

From `Complete19` and the segments of length 20:
* `good` — `node` on the IDs 46291 … 54810 (the words of length 20);
* `free` — the words of all IDs below 54811 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 54810; `br` — the checked branches of the IDs 2559 … 46290 (lengths 12 … 19),
  live children below 54811;
* `complete` — for every word `w` of length ≤ 20: `Free 3 w ↔ w` is the word of an ID below 54811.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete20
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 46291 54811 := good_trans (Zimin.F42.Z3Tree.Seg.SegN20_0.seg) (good_trans (Zimin.F42.Z3Tree.Seg.SegN20_1.seg) (Zimin.F42.Z3Tree.Seg.SegN20_2.seg))

theorem free : ∀ i : Fin 77381, i.val < 54811 → Words.Free 3 (rows303 i).word :=
  free_extend 46291 54811 Zimin.F42.Z3Tree.Complete19.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 54811 := igood_trans Zimin.F42.Z3Tree.Complete19.ord (igood_trans (Zimin.F42.Z3Tree.Seg.SegO20_0.seg) (Zimin.F42.Z3Tree.Seg.SegO20_1.seg))

theorem br : ISem 54811 2559 46291 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete19.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB20_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB20_1.seg) (Zimin.F42.Z3Tree.Seg.SegB20_2.seg)))

theorem complete : ∀ w : Word, w.length ≤ 20 → (Words.Free 3 w ↔ w ∈ (List.range 54811).map wordAt3) :=
  complete_upto_of 20 46291 54811 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls20 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete20
