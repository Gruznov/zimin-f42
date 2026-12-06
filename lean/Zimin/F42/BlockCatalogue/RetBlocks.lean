import Zimin.F42.BlockCatalogue.RetRank

/-! A contiguous block of return tables, its checked rank interval and counts.
Adjacent blocks compose without reducing the checks inside them. The flat lists
give the statement of Finite fact 4.6. The auxiliary lookup follows the balanced tree. -/

namespace Zimin.F42.BlockCatalogue
abbrev ReturnRows := List (ℕ × List NTri)

structure ReturnBlock where
  raw : List ReturnRows
  first : List ReturnRows
  lookup : ℕ → ReturnRows

namespace ReturnBlock

def firstRows : ℕ → List ReturnEntry → List ReturnRows
  | _, [] => []
  | s, e :: es => e.returns s :: firstRows (s + 1) es

def ofList (s : ℕ) (es : List ReturnEntry) : ReturnBlock :=
  ⟨es.map (·.loops), firstRows s es, fun k => ((es.getD k ⟨[], []⟩).returns (s + k))⟩

def append (pivot : ℕ) (a b : ReturnBlock) : ReturnBlock :=
  ⟨a.raw ++ b.raw, a.first ++ b.first, fun k => if k < pivot then a.lookup k else b.lookup (k - pivot)⟩

def checkEntries : ℕ → List ReturnEntry → Bool
  | _, [] => true
  | s, e :: es => checkRankReturns s e && checkEntries (s + 1) es

structure Checked (s n nd nr : ℕ) (b : ReturnBlock) : Prop where
  raw_size : b.raw.length = n
  first_size : b.first.length = n
  dist_count : (b.raw.map List.length).sum = nd
  ret_count : (b.first.map List.length).sum = nr
  entry : ∀ k, k < n → ∃ e : ReturnEntry, checkRankReturns (s+k) e = true ∧
    b.raw.getD k [] = e.loops ∧ b.first.getD k [] = e.returns (s+k) ∧ b.lookup k = e.returns (s+k)

private theorem firstRows_length (s : ℕ) (es : List ReturnEntry) :
    (firstRows s es).length = es.length := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [firstRows, ih]

private theorem entry_of_list {s : ℕ} {es : List ReturnEntry} (hc : checkEntries s es = true)
    (k : ℕ) (hk : k < es.length) : ∃ e : ReturnEntry, checkRankReturns (s+k) e = true ∧
      (ofList s es).raw.getD k [] = e.loops ∧ (ofList s es).first.getD k [] = e.returns (s+k) ∧
      (ofList s es).lookup k = e.returns (s+k) := by
  induction es generalizing s k with
  | nil => simp at hk
  | cons e es ih =>
    obtain ⟨he, ht⟩ := Bool.and_eq_true_iff.mp hc
    cases k with
    | zero => exact ⟨e, by simpa using he, rfl, rfl, rfl⟩
    | succ k =>
      obtain ⟨x, hx, hd, hr, hl⟩ := ih ht k (by simpa using hk)
      have hs : (s+1)+k = s+(k+1) := by omega
      refine ⟨x, hs ▸ hx, hd, ?_, ?_⟩
      · simpa only [ofList, firstRows, List.getD_cons_succ, hs] using hr
      · simpa only [ofList, List.getD_cons_succ, hs] using hl

theorem checked_leaf {s n nd nr : ℕ} {es : List ReturnEntry}
    (hc : checkEntries s es = true) (hn : es.length = n)
    (hd : ((ofList s es).raw.map List.length).sum = nd) (hr : ((ofList s es).first.map List.length).sum = nr) :
    Checked s n nd nr (ofList s es) := by
  refine ⟨by simpa [ofList] using hn, by simpa [ofList, firstRows_length] using hn, hd, hr, ?_⟩
  intro k hk
  exact entry_of_list hc k (hn ▸ hk)

private theorem getD_left {α : Type} {xs ys : List α} {k : ℕ} (d : α) (h : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (by simpa using h)

private theorem getD_right {α : Type} {xs ys : List α} {k : ℕ} (d : α) (h : xs.length ≤ k) :
    (xs ++ ys).getD k d = ys.getD (k - xs.length) d := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp at h
    | succ k => simpa only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.add_sub_add_right] using (ih (by simpa using h))

theorem checked_append {s n m ad ar bd br : ℕ} {a b : ReturnBlock}
    (ha : Checked s n ad ar a) (hb : Checked (s+n) m bd br b) :
    Checked s (n+m) (ad+bd) (ar+br) (append n a b) := by
  refine ⟨by simp [append, ha.raw_size, hb.raw_size], by simp [append, ha.first_size, hb.first_size],
    by simp [append, ha.dist_count, hb.dist_count], by simp [append, ha.ret_count, hb.ret_count], ?_⟩
  intro k hk
  by_cases h : k < n
  · obtain ⟨e, he, hd, hr, hl⟩ := ha.entry k h
    refine ⟨e, he, ?_, ?_, ?_⟩
    · exact (getD_left [] (by simpa [ha.raw_size] using h)).trans hd
    · exact (getD_left [] (by simpa [ha.first_size] using h)).trans hr
    · simpa [append, h] using hl
  · obtain ⟨e, he, hd, hr, hl⟩ := hb.entry (k-n) (by omega)
    have hs : s+n+(k-n) = s+k := by omega
    refine ⟨e, hs ▸ he, ?_, ?_, ?_⟩
    · rw [show (append n a b).raw = a.raw ++ b.raw from rfl, getD_right [] (by rw [ha.raw_size]; omega : a.raw.length ≤ k), ha.raw_size]
      exact hd
    · rw [show (append n a b).first = a.first ++ b.first from rfl, getD_right [] (by rw [ha.first_size]; omega : a.first.length ≤ k), ha.first_size]
      exact hs ▸ hr
    · simpa only [append, if_neg h, hs] using hl
end ReturnBlock
end Zimin.F42.BlockCatalogue
