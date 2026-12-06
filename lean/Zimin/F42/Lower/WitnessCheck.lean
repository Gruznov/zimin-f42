import Zimin.F42.LabelDictionary.Dictionary
import Zimin.F42.LabelTables.Rank
import Zimin.F42.BlockWalks.Spaced

/-! A local check of all label starts in a word, including occurrences across a chunk
boundary. Each rank has a common anchor. Every occurrence starts between that anchor
and the anchor plus the actual label length. This rules out the spaced occurrences
of Lemma 2.5. -/
namespace Zimin.F42.Lower
open Words Zimin.F42 Zimin.F42.BlockWalks LabelTables

private def inBand (anchor : ℕ → ℕ) (p depth : ℕ) : Option (ℕ × ℕ × ℕ) → Bool
  | none => true
  | some a => decide (anchor a.1 ≤ p ∧ p ≤ anchor a.1 + depth)

/-- Check every annotated prefix of the suffix at the queried start. The depth increases
with each consumed letter, so the bound uses the real length of that prefix. -/
def checkStart (anchor : ℕ → ℕ) (p : ℕ) : RTrie → ℕ → Word → Bool
  | .empty, _, _ => true
  | .node a _ _, depth, [] => inBand anchor p depth a
  | .node a l _, depth, false :: bs => inBand anchor p depth a && checkStart anchor p l (depth + 1) bs
  | .node a _ r, depth, true :: bs => inBand anchor p depth a && checkStart anchor p r (depth + 1) bs

theorem checkStart_sound {anchor : ℕ → ℕ} {p depth : ℕ} {t : RTrie} {z w : Word} {a : ℕ × ℕ × ℕ}
    (hf : RTrie.find t z = some a) (hp : z <+: w) (hc : checkStart anchor p t depth w = true) :
    anchor a.1 ≤ p ∧ p ≤ anchor a.1 + (depth + z.length) := by
  induction z generalizing t depth w with
  | nil =>
    cases t with
    | empty => simp [RTrie.find] at hf
    | node ann l r =>
      change ann = some a at hf
      subst ann
      cases w with
      | nil => simpa [checkStart, inBand] using hc
      | cons b bs => cases b <;> simp only [checkStart, Bool.and_eq_true] at hc <;> simpa [inBand] using hc.1
  | cons b z ih =>
    obtain ⟨v, rfl⟩ := hp
    cases t with
    | empty => simp [RTrie.find] at hf
    | node ann l r =>
      cases b
      · have h := ih hf (List.prefix_append z v) (Bool.and_eq_true_iff.mp hc).2
        simpa only [List.length_cons, Nat.add_right_comm depth 1 z.length] using h
      · have h := ih hf (List.prefix_append z v) (Bool.and_eq_true_iff.mp hc).2
        simpa only [List.length_cons, Nat.add_right_comm depth 1 z.length] using h

/-- Check the given number of starting positions; the remaining suffix is lookahead. -/
def checkWindow (anchor : ℕ → ℕ) : ℕ → ℕ → Word → Bool
  | _, 0, _ => true
  | _, _+1, [] => true
  | p, n+1, b :: bs => checkStart anchor p rdict 0 (b :: bs) && checkWindow anchor (p+1) n bs

theorem checkWindow_sound {anchor : ℕ → ℕ} {offset n : ℕ} {w z : Word} {a : ℕ × ℕ × ℕ}
    (hc : checkWindow anchor offset n w = true) (i : ℕ) (hi : i < n)
    (hpos : 0 < z.length) (hf : RTrie.find rdict z = some a) (hp : z <+: w.drop i) :
    anchor a.1 ≤ offset+i ∧ offset+i ≤ anchor a.1 + z.length := by
  induction n generalizing offset w i with
  | zero => omega
  | succ n ih =>
    cases w with
    | nil =>
      have h := hp.length_le
      simp only [List.drop_nil, List.length_nil] at h
      omega
    | cons b bs =>
      obtain ⟨h0, ht⟩ := Bool.and_eq_true_iff.mp hc
      cases i with
      | zero =>
        simpa only [Nat.add_zero, Nat.zero_add] using (checkStart_sound hf (by simpa using hp) h0)
      | succ i =>
        have hh := ih ht i (by omega) (by simpa using hp)
        simpa only [Nat.add_right_comm offset 1 i] using hh

/-- All occurrences of a nonempty annotated label of length at most 25 respect its
anchor, at positions in the coordinates of the original word. -/
def Bounds (anchor : ℕ → ℕ) (offset : ℕ) (w : Word) : Prop :=
  ∀ (z : Word) (i : ℕ) (a : ℕ × ℕ × ℕ), 0 < z.length → z.length ≤ 25 →
    RTrie.find rdict z = some a → z <+: w.drop i →
      anchor a.1 ≤ offset+i ∧ offset+i ≤ anchor a.1 + z.length

theorem bounds_empty (anchor : ℕ → ℕ) (base : ℕ) : Bounds anchor base [] := by
  intro z i a hz _ _ hp
  have hh := hp.length_le
  simp only [List.drop_nil, List.length_nil] at hh
  omega

private theorem trunc_prefix {z front tail : Word} (hlen : z.length ≤ 25) (hp : z <+: front ++ tail) :
    z <+: front ++ tail.take 25 := by
  have ht : front ++ tail.take 25 <+: front ++ tail := by
    obtain ⟨v, hv⟩ := List.take_prefix 25 tail
    exact ⟨v, by rw [List.append_assoc, hv]⟩
  apply List.prefix_of_prefix_length_le hp ht
  have hh := hp.length_le
  simp only [List.length_append, List.length_take] at hh ⊢
  omega

private theorem drop_short {u v : Word} {i : ℕ} (hi : i ≤ u.length) :
    (u ++ v).drop i = u.drop i ++ v := by
  induction u generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst i
    rfl
  | cons a u ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

private theorem drop_long {u v : Word} {i : ℕ} (hi : u.length ≤ i) :
    (u ++ v).drop i = v.drop (i - u.length) := by
  induction u generalizing i with
  | nil => simp
  | cons a u ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simpa only [List.cons_append, List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right] using
        (ih (by simpa using hi))

theorem bounds_append {anchor : ℕ → ℕ} {base n : ℕ} {chunk suffix ahead : Word}
    (hn : chunk.length = n) (ha : suffix.take 25 = ahead)
    (hc : checkWindow anchor base n (chunk ++ ahead) = true) (hr : Bounds anchor (base+n) suffix) :
    Bounds anchor base (chunk ++ suffix) := by
  intro z i a hpos hlen hf hp
  by_cases hi : i < n
  · have hle : i ≤ chunk.length := by omega
    rw [drop_short hle] at hp
    apply checkWindow_sound hc i hi hpos hf
    rw [drop_short hle, ← ha]
    exact trunc_prefix hlen hp
  · have hle : chunk.length ≤ i := by omega
    rw [drop_long hle, hn] at hp
    have hh := hr z (i-n) a hpos hlen hf hp
    have he : base+n+(i-n) = base+i := by omega
    simpa only [he] using hh

theorem free4_of_bounds {anchor : ℕ → ℕ} {w : Word} (h : Bounds anchor 0 w) : Free 4 w := by
  intro hc
  obtain ⟨z,p,q,hz,hp,hq,hgap⟩ := contains4_iff_spaced.mp hc
  have hm := (LabelDictionary.labels_exact z).mpr hz
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have hh : LabelDictionary.labels.getD i [] = z := by rw [LabelDictionary.getD_of_lt hi, he]
  have hf := annChk_find _ _ _ 0 Rank.ann_ok i hi
  change RTrie.find rdict (LabelDictionary.labels.getD i []) = _ at hf
  rw [hh] at hf
  obtain ⟨hmin,hmax⟩ := LabelDictionary.labels_len_bounds z hm
  have hpos : 0 < z.length := by omega
  obtain ⟨xp, hxp⟩ := hp.2
  obtain ⟨xq, hxq⟩ := hq.2
  have h1 := h z p _ hpos hmax hf ⟨xp, hxp.symm⟩
  have h2 := h z q _ hpos hmax hf ⟨xq, hxq.symm⟩
  omega

end Zimin.F42.Lower
