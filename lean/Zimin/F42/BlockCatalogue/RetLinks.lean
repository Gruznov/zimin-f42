import Zimin.F42.BlockCatalogue.EntryDictionary

/-! Construct candidate links on the actual loop word from the advances in a
numeric trace. The subsequent checker verifies every link and the stop case. -/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

/-- Length of the first dictionary prefix encountered along a word. -/
def prefixLabelLength : LabelTables.RTrie → Word → Option ℕ
  | .empty, _ => none
  | .node (some _) _ _, _ => some 0
  | .node none _ _, [] => none
  | .node none l _, false :: bs => (prefixLabelLength l bs).map Nat.succ
  | .node none _ r, true :: bs => (prefixLabelLength r bs).map Nat.succ

/-- Use the recorded advance to propose a start position, and the dictionary
to propose the end. A missing prefix yields the empty candidate, which cannot
pass the link check. -/
def linksFromTrace (W : Word) (p : ℕ) : List NTri → List Link
  | [] => []
  | t :: T =>
    let s := p + t.2.2 - 1
    let rest := W.drop s
    let n := (prefixLabelLength LabelTables.rdict rest).getD 0
    ⟨p, s, s + n, rest.take n⟩ :: linksFromTrace W (s + 1) T

def rowLinks (z : Word) (d : ℕ) (T : List NTri) : List Link :=
  linksFromTrace (loopWord z d).tail 0 T

/-- All stored example distances are distinct within their rank. -/
theorem rt5_distinct : ∀ i ∈ A5, ((rt5 i).map Prod.fst).Nodup := by decide +kernel

/-- The sum counts rank-distance pairs before any operation on loops or keys. -/
theorem rt5_counts : (A5.map (fun i => (rt5 i).length)).sum = 68 ∧
    (A5.map (fun i => ((rt5 i).map (fun p => p.2.length)).sum)).sum = 368 := by
  decide +kernel

end Zimin.F42.BlockCatalogue
