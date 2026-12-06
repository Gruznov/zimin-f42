import Zimin.F42.LabelTables.TripleCover.Half.Finite
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Dictionary

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zimin.F42.LabelTables.TripleCover.Half
open Words
open LabelDictionary (labelOf)

abbrev Key := ℕ × ℕ × ℕ

/-- The keys below 110886912 and those in `[459014144, 807141376)` are selected. For `b < 4096` and `λ < 64` these are
the keys of the triples with source rank below 423 or in `[1751, 3079)` (`source_intervals`): each rank occupies
4096 * 64 integer keys. -/
def selected (x : Key) : Bool :=
  decide (keyOf x < 110886912 ∨ 459014144 ≤ keyOf x ∧ keyOf x < 807141376)

theorem source_intervals (a b d : ℕ) (hb : b < 4096) (hd : d < 64) :
    selected (a, b, d) = true ↔ a < 423 ∨ 1751 ≤ a ∧ a < 3079 := by
  simp only [selected, decide_eq_true_eq, keyOf]
  omega

/-- Skip wholly excluded nodes and use the original size for wholly included
nodes. Only branches crossing an interval boundary inspect their leaf keys. -/
def selectedCount : TTree → ℕ → ℕ → ℕ
  | .leaf xs, _, _ => (xs.filter selected).length
  | .node p l r, lo, hi =>
    if hi ≤ 110886912 ∨ 459014144 ≤ lo ∧ hi ≤ 807141376 then (TTree.node p l r).size
    else if 110886912 ≤ lo ∧ hi ≤ 459014144 ∨ 807141376 ≤ lo then 0
    else selectedCount l lo p + selectedCount r p hi

theorem selectedCount_spec (t : TTree) : ∀ lo hi, tsorted t lo hi = true →
    selectedCount t lo hi = (t.cont.filter selected).length := by
  induction t with
  | leaf xs => intro _ _ _; rfl
  | node p l r ihl ihr =>
    intro lo hi h
    have bounds := (tsorted_sound (TTree.node p l r) lo hi h).2
    by_cases yes : hi ≤ 110886912 ∨ 459014144 ≤ lo ∧ hi ≤ 807141376
    · have allRows : ((TTree.node p l r).cont.filter selected) = (TTree.node p l r).cont := by
        apply List.filter_eq_self.mpr
        intro x hx
        obtain ⟨low, high, _, _⟩ := bounds x hx
        change decide (keyOf x < 110886912 ∨ 459014144 ≤ keyOf x ∧ keyOf x < 807141376) = true
        apply decide_eq_true
        omega
      simp only [selectedCount, if_pos yes, allRows, size_eq]
    · by_cases no : 110886912 ≤ lo ∧ hi ≤ 459014144 ∨ 807141376 ≤ lo
      · have noRows : ((TTree.node p l r).cont.filter selected) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx hs
          obtain ⟨low, high, _, _⟩ := bounds x hx
          have hs' : keyOf x < 110886912 ∨ 459014144 ≤ keyOf x ∧ keyOf x < 807141376 :=
            of_decide_eq_true hs
          omega
        simp only [selectedCount, if_neg yes, if_pos no, noRows, List.length_nil]
      · simp only [tsorted, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨_, hl⟩, hr⟩ := h
        simp only [selectedCount, if_neg yes, if_neg no, TTree.cont, List.filter_append,
          List.length_append, ihl lo p hl, ihr p hi hr]

theorem selected_count : (tripList.filter selected).length = 38508 := by
  change (triTree.cont.filter selected).length = 38508
  exact (selectedCount_spec triTree 0 1073741824 tables_sorted).symm.trans
    (by decide +kernel : selectedCount triTree 0 1073741824 = 38508)

/-- The unbounded Nat encoding is convenient for tripList. Its truth predicate
requires both coordinates to be actual indexed dictionary labels. -/
def Genuine (x : Key) : Prop :=
  ∃ a b : Fin 3502, a.val = x.1 ∧ b.val = x.2.1 ∧ Triple (labelOf a) (labelOf b) x.2.2

/-- Apply the finite lemma with the table kept abstract. Rewriting the two
lengths here needs only their certificates, even for a large concrete table. -/
private theorem filtered_half (table : List Key) (pick : Key → Bool)
    (U : Key → Prop) (mirror : Key → Key) (distinct : table.Nodup)
    (sound : ∀ x ∈ table, U x) (invol : ∀ x, U x → mirror (mirror x) = x)
    (reflect : ∀ x, U x → U (mirror x))
    (cross : ∀ x, U x → pick x ≠ true → pick (mirror x) = true)
    (covered : ∀ x, U x → pick x = true → x ∈ table)
    (count : (table.filter pick).length = 38508) (total : table.length = 77016) :
    ∀ x, U x → x ∈ table := by
  have representatives : ∀ x, U x → pick x = true → x ∈ table.filter pick := by
    intro x hx hs
    exact List.mem_filter.mpr ⟨covered x hx hs, hs⟩
  have bound : 2 * (table.filter pick).length ≤ table.length := calc
    2 * (table.filter pick).length = 2 * 38508 := congrArg (fun n : ℕ => 2 * n) count
    _ ≤ 77016 := by decide
    _ = table.length := total.symm
  exact finite_sandwich table (table.filter pick) U (fun x => pick x = true) mirror
    distinct sound invol reflect cross representatives bound

/-- The remaining hypotheses are the reverse direction and
bounds, reflection of genuine keys, and coverage of genuine keys in the two
selected source intervals. -/
theorem forward_of_half (mirror : Key → Key)
    (sound : ∀ x ∈ tripList, Genuine x)
    (invol : ∀ x, Genuine x → mirror (mirror x) = x)
    (reflect : ∀ x, Genuine x → Genuine (mirror x))
    (cross : ∀ x, Genuine x → selected x ≠ true → selected (mirror x) = true)
    (covered : ∀ x, Genuine x → selected x = true → x ∈ tripList) :
    ∀ (a b : Fin 3502) (lam : ℕ), Triple (labelOf a) (labelOf b) lam → (a.val, b.val, lam) ∈ tripList := by
  have distinct : tripList.Nodup := by
    have hp : tripList.Pairwise TripLt := (tsorted_sound triTree 0 1073741824 tables_sorted).1
    refine hp.imp ?_
    intro a b h e
    subst e
    exact tripLt_irrefl _ h
  have total : tripList.length = 77016 := (size_eq triTree).symm.trans tables_size
  have result : ∀ x, Genuine x → x ∈ tripList :=
    filtered_half tripList selected Genuine mirror distinct sound invol reflect cross covered
      selected_count total
  intro a b lam h
  exact result (a.val, b.val, lam) ⟨a, b, rfl, rfl, h⟩
end Zimin.F42.LabelTables.TripleCover.Half
