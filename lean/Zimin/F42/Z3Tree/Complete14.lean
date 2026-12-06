import Zimin.F42.Z3Tree.Complete13
import Zimin.F42.Z3Tree.Seg.SegN14_0
import Zimin.F42.Z3Tree.Seg.SegN14_1
import Zimin.F42.Z3Tree.Seg.SegO14_0
import Zimin.F42.Z3Tree.Seg.SegB14_0

/-!
# Full tree — `Complete14`: every binary word of length ≤ 14

From `Complete13` and the segments of length 14:
* `good` — `node` on the IDs 6703 … 10262 (the words of length 14);
* `free` — the words of all IDs below 10263 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 10262; `br` — the checked branches of the IDs 2559 … 6702 (lengths 12 … 13),
  live children below 10263;
* `complete` — for every word `w` of length ≤ 14: `Free 3 w ↔ w` is the word of an ID below 10263.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete14
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 6703 10263 := good_trans (Zimin.F42.Z3Tree.Seg.SegN14_0.seg) (Zimin.F42.Z3Tree.Seg.SegN14_1.seg)

theorem free : ∀ i : Fin 77381, i.val < 10263 → Words.Free 3 (rows303 i).word :=
  free_extend 6703 10263 Zimin.F42.Z3Tree.Complete13.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 10263 := igood_trans Zimin.F42.Z3Tree.Complete13.ord (Zimin.F42.Z3Tree.Seg.SegO14_0.seg)

theorem br : ISem 10263 2559 6703 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete13.br) (Zimin.F42.Z3Tree.Seg.SegB14_0.seg)

theorem complete : ∀ w : Word, w.length ≤ 14 → (Words.Free 3 w ↔ w ∈ (List.range 10263).map wordAt3) :=
  complete_upto_of 14 6703 10263 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls14 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete14
