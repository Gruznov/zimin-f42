import Zimin.F42.LabelTables.Defs
import Zimin.F42.Z3Full.Rows303

namespace Zimin.F42.LabelTables.TripleCover
open Words Z3Full

abbrev Key := ℕ × ℕ × ℕ
abbrev AccurateLengths := ∀ k, k < 77381 → (wordAt3 k).length = lenOf3 k

/-- For each emitted boundary pair, every source annotation reached along the parent
word gives an actual member of the specified table. This does not involve g or tail. -/
def Covers (t : RTrie) (table : TTree) (pairs : List (Word × Word)) : Prop :=
  ∀ L z, (L, z) ∈ pairs → ∀ dest, RTrie.find t z = some dest →
    ∀ a ∈ RTrie.collect t L.dropLast, (a.1, dest.1, L.length - z.length + 1) ∈ table.cont

theorem covers_append {t : RTrie} {table : TTree} {xs ys : List (Word × Word)}
    (left : Covers t table xs) (right : Covers t table ys) : Covers t table (xs ++ ys) := by
  intro L z h
  rcases List.mem_append.mp h with h | h
  · exact left L z h
  · exact right L z h

theorem covers_dom {t : RTrie} {table : TTree} {xs : List (Word × Word)}
    (h : xs.all (domRow t table) = true) : Covers t table xs := by
  intro L z hp dest hf a ha
  obtain ⟨d, hd, -, hall⟩ := domRow_sound (List.all_eq_true.mp h _ hp)
  rw [hf] at hd
  obtain rfl := Option.some.inj hd
  exact tmem_sound (hall a ha)

def branchOK {q : ℕ} (t : RTrie) (sources : List Key) (len : ℕ) (test : Key → Bool) : Branch q → Bool
  | .missing => true
  | .live _ => true
  | .cut _ z => sources.all fun a =>
    match RTrie.find t z with
    | none => true
    | some dest => test (a.1, dest.1, len + 1 - z.length + 1)

def rowOK {q : ℕ} (t : RTrie) (u : Word) (len : ℕ) (descs : Branch q × Branch q)
    (test : Bool → Key → Bool) : Bool :=
  let sources := RTrie.collect t u
  branchOK t sources len (test false) descs.1 && branchOK t sources len (test true) descs.2

theorem checked_piece {q : ℕ} {t : RTrie} {table : TTree} {d : ℕ → Branch q × Branch q} {s n : ℕ}
    (sizes : AccurateLengths) (bound : s + n ≤ 77381) (test : ℕ → Bool → Key → Bool)
    (sound : ∀ k b x, test k b x = true → x ∈ table.cont)
    (h : (List.range' s n).all (fun k => rowOK t (wordAt3 k) (lenOf3 k) (d k) (test k)) = true) :
    Covers t table (LabelDictionary.entriesOf wordAt3 d s n) := by
  intro L z hp dest hf a hsrc
  obtain ⟨k, c, lo, hi, hslot⟩ := LabelDictionary.mem_entriesOf.mp hp
  obtain ⟨⟨wit, he⟩, hL⟩ := LabelDictionary.branchCut_mem hslot
  have both := List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨lo, hi⟩)
  change (branchOK t (RTrie.collect t (wordAt3 k)) (lenOf3 k) (test k false) (d k).1 &&
          branchOK t (RTrie.collect t (wordAt3 k)) (lenOf3 k) (test k true) (d k).2) = true at both
  have slot : branchOK t (RTrie.collect t (wordAt3 k)) (lenOf3 k) (test k c)
      (LabelDictionary.sel c (d k)) = true := by
    cases c with
    | false => exact (Bool.and_eq_true_iff.mp both).1
    | true => exact (Bool.and_eq_true_iff.mp both).2
  rw [he] at slot
  have parent : L.dropLast = wordAt3 k := by rw [hL, List.dropLast_concat]
  rw [parent] at hsrc
  have hpass := List.all_eq_true.mp slot a hsrc
  have htest : test k c (a.1, dest.1, lenOf3 k + 1 - z.length + 1) = true := by
    simpa only [hf] using hpass
  rw [hL, List.length_append, sizes k (Nat.lt_of_lt_of_le hi bound)]
  exact sound k c _ htest

/-- The forward half of triple_iff from the cover; the type is independent of
the selected row checker and its addressing hints. -/
theorem triple_mem_of_covers {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ}
    {tt : TTree} {E : List (Word × Word)}
    (ha : annChk t T.words gs ls 0 = true)
    (hE : ∀ L z, (L, z) ∈ E ↔ Boundary3 L ∧ ShortestSuffix3 L z)
    (hd : Covers t tt E) {a b : ℕ} (hia : a < T.words.length) (hib : b < T.words.length) {lam : ℕ}
    (h : Triple (T.words.getD a []) (T.words.getD b []) lam) : (a, b, lam) ∈ tt.cont := by
  obtain ⟨hy, B, hB, hS, rfl, hpre, hlen⟩ := h
  have hfb := annChk_find T.words gs ls 0 ha b hib
  have hfa := annChk_find T.words gs ls 0 ha a hia
  rw [Nat.zero_add] at hfb hfa
  obtain ⟨c, y', hcy⟩ : ∃ c y', T.words.getD a [] = c :: y' := by
    cases hc : T.words.getD a [] with
    | nil => exact absurd hc (instance_nonempty hy.1)
    | cons c y' => exact ⟨c, y', rfl⟩
  rw [hcy] at hfa hpre hlen
  have hp : y' <+: B.dropLast :=
    List.prefix_of_prefix_length_le hpre (List.dropLast_prefix B)
      (by rw [List.length_dropLast]; simp only [List.tail_cons] at hlen ⊢; omega)
  exact hd B _ ((hE B _).mpr ⟨hB, hS⟩) _ hfb _ (collect_complete hfa hp)
end Zimin.F42.LabelTables.TripleCover
