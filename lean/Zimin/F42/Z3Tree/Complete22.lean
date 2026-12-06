import Zimin.F42.Z3Tree.Complete21
import Zimin.F42.Z3Tree.Seg.SegN22_0
import Zimin.F42.Z3Tree.Seg.SegN22_1
import Zimin.F42.Z3Tree.Seg.SegO22_0
import Zimin.F42.Z3Tree.Seg.SegB22_0
import Zimin.F42.Z3Tree.Seg.SegB22_1
import Zimin.F42.Z3Tree.Seg.SegB22_2
import Zimin.F42.Z3Tree.Seg.SegB22_3
import Zimin.F42.Z3Tree.Seg.SegB22_4

/-!
# Full tree — `Complete22`: every binary word of length ≤ 22

From `Complete21` and the segments of length 22:
* `good` — `node` on the IDs 62275 … 68186 (the words of length 22);
* `free` — the words of all IDs below 68187 are free (`free_extend`);
* `ord` — `ordOk3` on 4218 … 68186; `br` — the checked branches of the IDs 2559 … 62274 (lengths 12 … 21),
  live children below 68187;
* `complete` — for every word `w` of length ≤ 22: `Free 3 w ↔ w` is the word of an ID below 68187.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Complete22
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good : Good rows303 tails303 62275 68187 := good_trans (Zimin.F42.Z3Tree.Seg.SegN22_0.seg) (Zimin.F42.Z3Tree.Seg.SegN22_1.seg)

theorem free : ∀ i : Fin 77381, i.val < 68187 → Words.Free 3 (rows303 i).word :=
  free_extend 62275 68187 Zimin.F42.Z3Tree.Complete21.free (fun i h1 h2 => good i h1 h2)

theorem ord : IGood ordOk3 4218 68187 := igood_trans Zimin.F42.Z3Tree.Complete21.ord (Zimin.F42.Z3Tree.Seg.SegO22_0.seg)

theorem br : ISem 68187 2559 62275 := isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete21.br) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB22_0.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB22_1.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB22_2.seg) (isem_trans (Zimin.F42.Z3Tree.Seg.SegB22_3.seg) (Zimin.F42.Z3Tree.Seg.SegB22_4.seg)))))

theorem complete : ∀ w : Word, w.length ≤ 22 → (Words.Free 3 w ↔ w ∈ (List.range 68187).map wordAt3) :=
  complete_upto_of 22 62275 68187 (by omega) (by omega) (by omega)
    (fun k h1 h2 => by
      have hl := len_of_ord ord k h2
      have hc := (cls22 k (by omega)).mpr ⟨h1, h2⟩
      omega)
    free br
end Zimin.F42.Z3Tree.Complete22
