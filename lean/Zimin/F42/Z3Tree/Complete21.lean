import Zimin.F42.Z3Tree.Complete20
import Zimin.F42.Z3Tree.Seg.SegN21_0
import Zimin.F42.Z3Tree.Seg.SegN21_1
import Zimin.F42.Z3Tree.Seg.SegN21_2
import Zimin.F42.Z3Tree.Seg.SegO21_0
import Zimin.F42.Z3Tree.Seg.SegO21_1
import Zimin.F42.Z3Tree.Seg.SegB21_0
import Zimin.F42.Z3Tree.Seg.SegB21_1
import Zimin.F42.Z3Tree.Seg.SegB21_2
import Zimin.F42.Z3Tree.Seg.SegB21_3
import Zimin.F42.Z3Tree.Seg.SegB21_4
import Zimin.F42.Z3Tree.Seg.SegB21_5

/-!
# Full tree — `Complete21`: every binary word of length ≤ 21

From `Complete20` and the segments of length 21:
* `good` — `node` on the IDs 54811 … 62274 (the words of length 21);
* `free` — the words of all IDs below 62275 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 62274; `br` — the checked branches of the IDs 2559 … 54810 (lengths 12 … 20),
  live children below 62275;
* `complete` — for every word `w` of length ≤ 21: `Free 3 w ↔ w` is the word of an ID below 62275.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete21
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 54811 62275 := good_trans (Zimin.F42.Z3Tree.Seg.SegN21_0.seg) (good_trans (Zimin.F42.Z3Tree.Seg.SegN21_1.seg) (Zimin.F42.Z3Tree.Seg.SegN21_2.seg))

theorem free : ∀ i : Fin 77381, i.val < 62275 → Words.Free 3 (rows303 i).word :=
  free_extend 54811 62275 Zimin.F42.Z3Tree.Complete20.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 62275 := igood_trans Zimin.F42.Z3Tree.Complete20.ord (igood_trans (Zimin.F42.Z3Tree.Seg.SegO21_0.seg) (Zimin.F42.Z3Tree.Seg.SegO21_1.seg))

theorem br : ISem 62275 2559 54811 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete20.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB21_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB21_1.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB21_2.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB21_3.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB21_4.seg) (Zimin.F42.Z3Tree.Seg.SegB21_5.seg))))))

theorem complete : ∀ w : Word, w.length ≤ 21 → (Words.Free 3 w ↔ w ∈ (List.range 62275).map wordAt3) :=
  complete_upto_of 21 54811 62275 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls21 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete21
