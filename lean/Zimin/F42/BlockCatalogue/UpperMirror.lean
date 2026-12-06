import Zimin.F42.BlockCatalogue.Cover

/-! Use the same kernel search for two inputs whose return tables and graph rows are
related by rank reversal. All table and row correspondences are explicit hypotheses. -/
namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

def flipRank (i : ℕ) : ℕ := 3501 - i

theorem flipRank_lt (i : ℕ) : flipRank i < 3502 := by unfold flipRank; omega

theorem flipRank_twice (i : ℕ) (hi : i < 3502) : flipRank (flipRank i) = i := by unfold flipRank; omega

def mirrorN (N : Numbering) : Numbering where
  lab i := N.lab (flipRank i)
  rk z := flipRank (N.rk z)
  rk_lt z _ := flipRank_lt _
  lab_rk z hz := by rw [flipRank_twice _ (N.rk_lt z hz), N.lab_rk z hz]
  rk_lab i hi := by rw [N.rk_lab _ (flipRank_lt i), flipRank_twice i hi]
  lab_minimal i _ := N.lab_minimal _ (flipRank_lt i)

def flipTri (a : NTri) : NTri := (flipRank a.1, flipRank a.2.1, a.2.2)

def flipReturn (p : ℕ × List NTri) : ℕ × List NTri := (p.1, p.2.map flipTri)

theorem flip_encoded (N : Numbering) (T : List Tri) :
    (T.map (encT N)).map flipTri = T.map (encT (mirrorN N)) := by rw [List.map_map]; rfl

theorem mirror_returns (N : Numbering) (A : List ℕ) (global localRT : ℕ → List (ℕ × List NTri))
    (hg : RetCompleteOn N (List.range 3502) global)
    (heq : ∀ i ∈ A, (global (flipRank i)).map flipReturn = localRT i) :
    RetCompleteOn (mirrorN N) A localRT := by
  intro i hi d T hd ht
  have h := hg (flipRank i) (List.mem_range.mpr (flipRank_lt i)) d T hd ht
  rw [← heq i hi]
  apply List.mem_map.mpr
  exact ⟨(d,T.map (encT N)), h, Prod.ext rfl (flip_encoded N T)⟩

/-- The actual row has reflected endpoints and labels; the comparison of weights stays integral. -/
structure MirrorRow (r actual : Row) : Prop where
  src : actual.src = flipRank r.src
  dst : actual.dst - 3502 = flipRank (r.dst-3502)
  labels : ∀ j, j ∈ actual.labels ↔ ∃ i ∈ r.labels, j = flipRank i
  weight : r.weight ≤ actual.weight

theorem mirror_rowKey (N : Numbering) {r actual : Row} {k : Word × Option Word × (Word → Prop)}
    (hg : MirrorRow r actual) (hk : RowKey (mirrorN N) r k) : RowKey N actual k := by
  refine ⟨by rw [hg.src]; exact hk.1, by rw [hg.dst]; exact hk.2.1, ?_⟩
  intro u
  rw [hk.2.2]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨flipRank i, (hg.labels _).2 ⟨i, hi, rfl⟩, he⟩
  · rintro ⟨j, hj, he⟩
    obtain ⟨i, hi, rfl⟩ := (hg.labels j).1 hj
    exact ⟨i, hi, he⟩

end Zimin.F42.BlockCatalogue.FastCover
