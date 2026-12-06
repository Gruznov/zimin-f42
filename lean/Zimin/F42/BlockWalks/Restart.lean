import Zimin.F42.BlockWalks.Basic

/-!
# The restart property (paper, Lemma 3.8)

The paper's indices `0 ≤ i < j ≤ r` and links `i+1, …, j` are the list positions `i, …, j-1`; the paper's
`δ = p_{i+1} - 1` is the zero-based restart `L[i].p`, and `V = W[p_{i+1}..e_j]` is `seg W L[i].p L[j-1].e`.
-/

namespace Zimin.F42.BlockWalks
open Words

/-- The link shifted left by `d` positions. -/
def Link.shift (d : ℕ) (l : Link) : Link := ⟨l.p - d, l.s - d, l.e - d, l.z⟩

/-- Shifting keeps the label and, when `d ≤ p ≤ s`, the advance. -/
theorem Link.shift_label_adv {d : ℕ} {l : Link} (h1 : d ≤ l.p) (h2 : l.p ≤ l.s) :
    (l.shift d).z = l.z ∧ (l.shift d).adv = l.adv := by
  refine ⟨rfl, ?_⟩
  simp only [Link.shift, Link.adv]; omega

theorem seg_seg {W : Word} {d E x y : ℕ} (h : d + y ≤ E) :
    seg (seg W d E) x y = seg W (d + x) (d + y) := by
  apply List.ext_getElem?; intro k
  rw [seg_getElem?, seg_getElem?, seg_getElem?]
  by_cases hk : x + k < y
  · rw [if_pos hk, if_pos (by omega), if_pos (by omega), show d + (x + k) = d + x + k by omega]
  · rw [if_neg hk, if_neg (by omega)]

/-- A link read in `W` from `q` is read, shifted, in `W[d, E)` from `q - d`, when `d ≤ q` and the link ends by `E`. -/
theorem FirstLink.shift {W : Word} {q d E : ℕ} {l : Link} (h : FirstLink W q l) (hdq : d ≤ q) (hE : l.e ≤ E)
    (hEN : E ≤ W.length) : FirstLink (seg W d E) (q - d) (l.shift d) := by
  have hpe := h.p_lt_e; have hocc := h.occ
  obtain ⟨hp, he, hc, hmin, hz, hs⟩ := h
  have hV : (seg W d E).length = E - d := by rw [seg_length]; omega
  have key : seg (seg W d E) (q - d) (l.e - d) = seg W q l.e := by
    rw [seg_seg (by omega), show d + (q - d) = q by omega, show d + (l.e - d) = l.e by omega]
  refine ⟨by simp only [Link.shift]; omega, by simp only [Link.shift]; omega, ?_, ?_, ?_, ?_⟩
  · simp only [Link.shift]; rw [key]; exact hc
  · intro e' he' hc'
    simp only [Link.shift] at he'
    by_cases hq : e' ≤ q - d
    · rw [seg_nil hq] at hc'; exact not_contains_nil hc'
    · rw [seg_seg (by omega), show d + (q - d) = q by omega] at hc'
      exact hmin (d + e') (by omega) hc'
  · simp only [Link.shift]; rw [key]; exact hz
  · simp only [Link.shift]; omega

theorem ScanFrom.drop {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    ∀ i (hi : i < L.length), ScanFrom W L[i].p (L.drop i) := by
  induction h with
  | stop _ => simp
  | @link q m L hm ht ih =>
    intro i hi
    cases i with
    | zero => simpa [hm.1] using ScanFrom.link hm ht
    | succ i => simpa using ih i (by simp at hi; omega)

theorem ScanFrom.restart_aux {W : Word} {d E : ℕ} (hEN : E ≤ W.length) :
    ∀ (M : List Link) {q : ℕ} {R : List Link}, ScanFrom W q (M ++ R) → d ≤ q → (∀ l ∈ M, l.e ≤ E) →
      ∀ {L' : List Link}, ScanFrom (seg W d E) (q - d) L' → L'.take M.length = M.map (Link.shift d) := by
  intro M
  induction M with
  | nil => intros; simp
  | cons l M ih =>
    intro q R h hdq hM L' h'
    rw [List.cons_append] at h
    cases h with
    | link hl ht =>
      have hl' := hl.shift hdq (hM l (List.mem_cons_self ..)) hEN
      cases h' with
      | stop hf => exact absurd hf hl'.not_free
      | link hm hm' =>
        obtain rfl := FirstLink.unique hm hl'
        have hocc := hl.occ
        have e : (l.shift d).s + 1 = l.s + 1 - d := by simp only [Link.shift]; omega
        rw [e] at hm'
        have := ih ht (by omega) (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hm'
        simp [this]

/-- Lemma 3.8: for `0 ≤ i < j ≤ r` the scan of `V = W[p_{i+1}..e_j]`, taken on its own, begins with the `j - i` links
`i+1, …, j` of `W` shifted by `δ = p_{i+1} - 1`, with the same labels and advances (`Link.shift_label_adv`). -/
theorem scan_restart {W : Word} {L : List Link} (h : IsScan W L) {i j : ℕ} (hij : i < j) (hj : j ≤ L.length)
    {L' : List Link} (h' : IsScan (seg W L[i].p L[j - 1].e) L') :
    L'.take (j - i) = ((L.drop i).take (j - i)).map (Link.shift L[i].p) := by
  have hmono := List.pairwise_iff_getElem.mp (scan_mono h)
  have hEN : L[j - 1].e ≤ W.length := (ScanFrom.links h _ (List.getElem_mem _)).e_le
  have hdrop := ScanFrom.drop h i (by omega)
  rw [← List.take_append_drop (j - i) (L.drop i)] at hdrop
  have hM : ∀ l ∈ (L.drop i).take (j - i), l.e ≤ L[j - 1].e := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hl
    simp only [List.length_take, List.length_drop] at ht
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hlast : i + t = j - 1
    · simp [hlast]
    · exact (hmono (i + t) (j - 1) (by omega) (by omega) (by omega)).2.1.le
  have hlen : ((L.drop i).take (j - i)).length = j - i := by
    simp only [List.length_take, List.length_drop]; omega
  have hV : IsScan (seg W L[i].p L[j - 1].e) L' := h'
  have := ScanFrom.restart_aux hEN _ hdrop le_rfl hM (L' := L') (by rw [Nat.sub_self]; exact hV)
  rwa [hlen] at this

end Zimin.F42.BlockWalks
