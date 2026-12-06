import Zimin.F42.LabelTables.TripleCover.Leading.ZeroCuts
import Zimin.F42.LabelTables.TripleCover.Half.Count
import Zimin.F42.LabelTables.TripleCover.Reflect.Rank

namespace Zimin.F42.LabelTables.TripleCover.Leading
open LabelDictionary (labelOf)

/-- A transition triple of two labels is selected exactly when its source rank is canonical. The bound
`Reflect.shift_lt64` on its advance holds for every such triple, also for one not known to be in the table. -/
theorem selected_iff_canonical (a b : Fin 3502) (d : ℕ) (ht : Triple (labelOf a) (labelOf b) d) :
    Half.selected (a.val, b.val, d) = true ↔ Canonical a.val := by
  have hb := b.isLt
  exact Half.source_intervals _ _ _ (by omega) (Reflect.shift_lt64 ht)

theorem crosses_half : ∀ x, Half.Genuine x → Half.selected x ≠ true →
    Half.selected (Reflect.mirrorKey x) = true := by
  rintro ⟨i,j,d⟩ ⟨a,b,ha,hb,ht⟩ h
  change a.val = i at ha
  change b.val = j at hb
  subst i
  subst j
  change Half.selected (Reflect.rankNat a.val, Reflect.rankNat b.val, d) = true
  rw [Reflect.rankNat_fin a, Reflect.rankNat_fin b]
  apply (selected_iff_canonical _ _ _ ((Reflect.rank_triple a b d).mpr ht)).mpr
  apply (complementary_rank (Reflect.rank_word a)).mpr
  exact fun hc => h ((selected_iff_canonical a b d ht).mpr hc)

theorem forward_from_zero_parents (sound : ∀ x ∈ tripList, Half.Genuine x) (zero : ZeroParentCover) :
    ∀ (a b : Fin 3502) (d : ℕ), Triple (labelOf a) (labelOf b) d → (a.val,b.val,d) ∈ tripList := by
  apply Half.forward_of_half Reflect.mirrorKey sound (fun x _ => Reflect.key_invol x)
    (fun x hx => Reflect.key_reflect x hx) crosses_half
  rintro ⟨i,j,d⟩ ⟨a,b,ha,hb,ht⟩ hs
  change a.val = i at ha
  change b.val = j at hb
  subst i
  subst j
  exact covered_canonical zero a b d ((selected_iff_canonical a b d ht).mp hs) ht
end Zimin.F42.LabelTables.TripleCover.Leading
