import Zimin.F42.Z3Tree.Complete26
import Zimin.F42.Z3Tree.Seg.SegN27_0
import Zimin.F42.Z3Tree.Seg.SegO27_0
import Zimin.F42.Z3Tree.Seg.SegB27_0

/-!
# Full tree — `Complete27`: every binary word of length ≤ 27

From `Complete26` and the segments of length 27:
* `good` — `node` on the IDs 77109 … 77332 (the words of length 27);
* `free` — the words of all IDs below 77333 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 77332; `br` — the checked branches of the IDs 2559 … 77108 (lengths 12 … 26),
  live children below 77333;
* `complete` — for every word `w` of length ≤ 27: `Free 3 w ↔ w` is the word of an ID below 77333.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete27
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 77109 77333 := (Zimin.F42.Z3Tree.Seg.SegN27_0.seg)

theorem free : ∀ i : Fin 77381, i.val < 77333 → Words.Free 3 (rows303 i).word :=
  free_extend 77109 77333 Zimin.F42.Z3Tree.Complete26.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 77333 := igood_trans Zimin.F42.Z3Tree.Complete26.ord (Zimin.F42.Z3Tree.Seg.SegO27_0.seg)

theorem br : ISem 77333 2559 77109 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete26.br) (Zimin.F42.Z3Tree.Seg.SegB27_0.seg)

theorem complete : ∀ w : Word, w.length ≤ 27 → (Words.Free 3 w ↔ w ∈ (List.range 77333).map wordAt3) :=
  complete_upto_of 27 77109 77333 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls27 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete27
