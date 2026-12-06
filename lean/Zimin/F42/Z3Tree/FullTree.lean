import Zimin.F42.Z3Tree.Complete27
import Zimin.F42.Z3Tree.Seg.SegB28_0
import Zimin.F42.Z3Full.Checks.Node28
import Zimin.F42.Z3Full.Checks.Order28
import Zimin.F42.Z3Full.Checks.Branch29_0
import Zimin.F42.Z3FullCover.Checks.Br29R_1a
import Zimin.F42.Z3FullCover.Checks.Br29R_1b
import Zimin.F42.Z3FullCover.Checks.Br29R_2a
import Zimin.F42.Z3FullCover.Checks.Br29R_2b

/-!
# Full tree — `FullTree`: every binary word

From `Complete27`, the segments of the parents of length 27, the check modules `Node28` and `Order28`, and the terminal
branches of the 48 words of length 28 (`Branch29_0`; `Br29R_1a`, `Br29R_1b`, `Br29R_2a`, `Br29R_2b`):
* `free_all` — the words of all 77381 IDs are free; `ord_all` — `ordOk3` on 4218 … 77380;
* `terminal` — both extensions of every word of length 28 are cuts; `br_all` — the checked branches of all IDs
  2559 … 77380, live children below 77381;
* `complete28`, `completeFull` — `Free 3 w ↔ w ∈ wordsFull` (for every word, without a length bound);
  `completeFull_morphic` — the same for `MorphicFree 3`;
* `unavoidable29` — every binary word of length at least 29 contains an instance of Z₃; `free28_exists` — and a free
  word of length 28 exists (the known value f(3,2) = 29, see §1.2 of the paper, proved here formally).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.FullTree
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem good28 : Good rows303 tails303 77333 77381 :=
  (FullSem.good_of_checks303 77333 48 Zimin.F42.Z3Full.Checks.Node28.chunk_checked :
    Good rows303 tails303 77333 77381)

theorem free_all : ∀ i : Fin 77381, Words.Free 3 (rows303 i).word :=
  fun i => free_extend 77333 77381 Zimin.F42.Z3Tree.Complete27.free (fun i h1 h2 => good28 i h1 h2) i i.isLt

theorem ord_all : IGood ordOk3 4218 77381 :=
  igood_trans Zimin.F42.Z3Tree.Complete27.ord
    (igood_of_all ordOk3 77333 48 Zimin.F42.Z3Full.Checks.Order28.chunk_checked : IGood ordOk3 77333 77381)

theorem terminal : ISem 0 77333 77381 := isem_trans (isem_of_brOkKN 0 77333 16 Zimin.F42.Z3Full.Checks.Branch29_0.chunk_checked : ISem 0 77333 77349) (isem_trans (isem_of_brOkKN 0 77349 8 Zimin.F42.Z3Full.CoverChecks.Br29R_1a.chunk_checked : ISem 0 77349 77357) (isem_trans (isem_of_brOkKN 0 77357 8 Zimin.F42.Z3Full.CoverChecks.Br29R_1b.chunk_checked : ISem 0 77357 77365) (isem_trans (isem_of_brOkKN 0 77365 8 Zimin.F42.Z3Full.CoverChecks.Br29R_2a.chunk_checked : ISem 0 77365 77373) (isem_of_brOkKN 0 77373 8 Zimin.F42.Z3Full.CoverChecks.Br29R_2b.chunk_checked : ISem 0 77373 77381))))

theorem br_all : ISem 77381 2559 77381 :=
  isem_trans (isem_trans (isem_mono (by omega) Zimin.F42.Z3Tree.Complete27.br) (Zimin.F42.Z3Tree.Seg.SegB28_0.seg)) (isem_mono (by omega) terminal)

theorem complete28 : ∀ w : Word, w.length ≤ 28 → (Words.Free 3 w ↔ w ∈ wordsFull) :=
  complete_upto_of 28 77381 77381 (by omega) (by omega) (by omega)
    (fun k _ h2 => absurd h2 (by omega)) (fun i _ => free_all i) br_all

theorem completeFull : ∀ w : Word, Words.Free 3 w ↔ w ∈ wordsFull :=
  fun w => complete_upto_of w.length 77381 77381 (by omega) (by omega) (by omega)
    (fun k _ h2 => absurd h2 (by omega)) (fun i _ => free_all i) br_all w (Nat.le_refl _)

theorem completeFull_morphic : ∀ w : Word, Words.MorphicFree 3 w ↔ w ∈ wordsFull := by
  intro w
  rw [← free_iff_morphic]
  exact completeFull w

theorem unavoidable29 : ∀ w : Word, 29 ≤ w.length → Words.Contains 3 w := by
  intro w hw
  refine Classical.byContradiction (fun hc => ?_)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((completeFull w).mp hc)
  have hk' : k < 77381 := List.mem_range.mp hk
  have h1 := len_of_ord ord_all k hk'
  have h2 := lenOf3_le28 k
  omega

theorem free28_exists : ∃ w : Word, w.length = 28 ∧ Words.Free 3 w := by
  refine ⟨wordAt3 77333, ?_, ?_⟩
  · have h1 := len_of_ord ord_all 77333 (by omega)
    have h2 := (cls28 77333 (by omega)).mpr ⟨by omega, by omega⟩
    omega
  · have h := free_all ⟨77333, by omega⟩
    rw [← wordAt3_fin] at h
    exact h
end Zimin.F42.Z3Tree.FullTree
