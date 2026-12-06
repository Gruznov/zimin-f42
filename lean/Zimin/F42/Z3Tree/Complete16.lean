import Zimin.F42.Z3Tree.Complete15
import Zimin.F42.Z3Tree.Seg.SegN16_0
import Zimin.F42.Z3Tree.Seg.SegN16_1
import Zimin.F42.Z3Tree.Seg.SegO16_0
import Zimin.F42.Z3Tree.Seg.SegB16_0
import Zimin.F42.Z3Tree.Seg.SegB16_1

/-!
# Full tree — `Complete16`: every binary word of length ≤ 16

From `Complete15` and the segments of length 16:
* `good` — `node` on the IDs 15115 … 21352 (the words of length 16);
* `free` — the words of all IDs below 21353 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 21352; `br` — the checked branches of the IDs 2559 … 15114 (lengths 12 … 15),
  live children below 21353;
* `complete` — for every word `w` of length ≤ 16: `Free 3 w ↔ w` is the word of an ID below 21353.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete16
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 15115 21353 := good_trans (Zimin.F42.Z3Tree.Seg.SegN16_0.seg) (Zimin.F42.Z3Tree.Seg.SegN16_1.seg)

theorem free : ∀ i : Fin 77381, i.val < 21353 → Words.Free 3 (rows303 i).word :=
  free_extend 15115 21353 Zimin.F42.Z3Tree.Complete15.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 21353 := igood_trans Zimin.F42.Z3Tree.Complete15.ord (Zimin.F42.Z3Tree.Seg.SegO16_0.seg)

theorem br : ISem 21353 2559 15115 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete15.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB16_0.seg) (Zimin.F42.Z3Tree.Seg.SegB16_1.seg))

theorem complete : ∀ w : Word, w.length ≤ 16 → (Words.Free 3 w ↔ w ∈ (List.range 21353).map wordAt3) :=
  complete_upto_of 16 15115 21353 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls16 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete16
