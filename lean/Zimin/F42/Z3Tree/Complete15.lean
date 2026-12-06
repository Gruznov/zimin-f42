import Zimin.F42.Z3Tree.Complete14
import Zimin.F42.Z3Tree.Seg.SegN15_0
import Zimin.F42.Z3Tree.Seg.SegN15_1
import Zimin.F42.Z3Tree.Seg.SegO15_0
import Zimin.F42.Z3Tree.Seg.SegB15_0
import Zimin.F42.Z3Tree.Seg.SegB15_1

/-!
# Full tree — `Complete15`: every binary word of length ≤ 15

From `Complete14` and the segments of length 15:
* `good` — `node` on the IDs 10263 … 15114 (the words of length 15);
* `free` — the words of all IDs below 15115 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 15114; `br` — the checked branches of the IDs 2559 … 10262 (lengths 12 … 14),
  live children below 15115;
* `complete` — for every word `w` of length ≤ 15: `Free 3 w ↔ w` is the word of an ID below 15115.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete15
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 10263 15115 := good_trans (Zimin.F42.Z3Tree.Seg.SegN15_0.seg) (Zimin.F42.Z3Tree.Seg.SegN15_1.seg)

theorem free : ∀ i : Fin 77381, i.val < 15115 → Words.Free 3 (rows303 i).word :=
  free_extend 10263 15115 Zimin.F42.Z3Tree.Complete14.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 15115 := igood_trans Zimin.F42.Z3Tree.Complete14.ord (Zimin.F42.Z3Tree.Seg.SegO15_0.seg)

theorem br : ISem 15115 2559 10263 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete14.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB15_0.seg) (Zimin.F42.Z3Tree.Seg.SegB15_1.seg))

theorem complete : ∀ w : Word, w.length ≤ 15 → (Words.Free 3 w ↔ w ∈ (List.range 15115).map wordAt3) :=
  complete_upto_of 15 10263 15115 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls15 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete15
