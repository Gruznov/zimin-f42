import Zimin.F42.Z3Tree.Complete25
import Zimin.F42.Z3Tree.Seg.SegN26_0
import Zimin.F42.Z3Tree.Seg.SegO26_0
import Zimin.F42.Z3Tree.Seg.SegB26_0
import Zimin.F42.Z3Tree.Seg.SegB26_1

/-!
# Full tree — `Complete26`: every binary word of length ≤ 26

From `Complete25` and the segments of length 26:
* `good` — `node` on the IDs 76469 … 77108 (the words of length 26);
* `free` — the words of all IDs below 77109 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 77108; `br` — the checked branches of the IDs 2559 … 76468 (lengths 12 … 25),
  live children below 77109;
* `complete` — for every word `w` of length ≤ 26: `Free 3 w ↔ w` is the word of an ID below 77109.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete26
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 76469 77109 := (Zimin.F42.Z3Tree.Seg.SegN26_0.seg)

theorem free : ∀ i : Fin 77381, i.val < 77109 → Words.Free 3 (rows303 i).word :=
  free_extend 76469 77109 Zimin.F42.Z3Tree.Complete25.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 77109 := igood_trans Zimin.F42.Z3Tree.Complete25.ord (Zimin.F42.Z3Tree.Seg.SegO26_0.seg)

theorem br : ISem 77109 2559 76469 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete25.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB26_0.seg) (Zimin.F42.Z3Tree.Seg.SegB26_1.seg))

theorem complete : ∀ w : Word, w.length ≤ 26 → (Words.Free 3 w ↔ w ∈ (List.range 77109).map wordAt3) :=
  complete_upto_of 26 76469 77109 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls26 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete26
