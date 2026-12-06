import Zimin.F42.BlockWalks.Loop
import Zimin.F42.BlockWalks.Restart

/-!
# The forced loop (paper, Lemma 4.3)

The paper numbers the links from `1`, the list positions here are from `0`: the paper's links `I < J` are the positions
`i = I - 1 < j = J - 1`, and the first link is `L[0]`. With these positions, the paper's `W[s_I..e_J]` is
`seg W L[i].s L[j].e`, and its triples `τ_{I+1}, …, τ_J`, with `τ_m = (z_{m-1}, z_m, λ_m)`, are the triples of the links
at positions `i + 1, …, j` preceded by the label of position `i` —
`chainTriples L[i].z ((L.drop (i + 1)).take (j - i))`.
-/

namespace Zimin.F42.BlockWalks
open Words

theorem seg_take_eq {W : Word} {a b n : ℕ} (h : a + n ≤ b) : (seg W a b).take n = seg W a (a + n) := by
  apply List.ext_getElem?; intro k
  rw [List.getElem?_take, seg_getElem?, seg_getElem?]
  by_cases hk : k < n
  · rw [if_pos hk, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg hk, if_neg (by omega)]

/-- Shifting the links keeps their triples (`Link.shift_label_adv`). -/
theorem chainTriples_shift {δ : ℕ} (y : Word) {M : List Link} (hM : ∀ l ∈ M, δ ≤ l.p ∧ l.p ≤ l.s) :
    chainTriples y (M.map (Link.shift δ)) = chainTriples y M := by
  induction M generalizing y with
  | nil => rfl
  | cons l M ih =>
    have h1 := hM l (List.mem_cons_self ..)
    have hadv := (Link.shift_label_adv h1.1 h1.2).2
    simp only [List.map_cons, chainTriples]
    rw [hadv, ih _ (fun x hx => hM x (List.mem_cons_of_mem _ hx))]
    rfl

/-- Lemma 4.3 (forced loop): let `W` be `Z₄`-free and let links `i < j` have the same label `z`; put `d = s_j - s_i`.
Then `d ∈ Dist(z)`, `W[s_i..e_j] = Y_d(z)`, and `(τ_{i+1}, …, τ_j) = Loop(z, d)`. -/
theorem forced_loop {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {i j : ℕ} (hij : i < j)
    (hj : j < L.length) (hz : L[i].z = L[j].z) :
    Dist L[i].z (L[j].s - L[i].s) ∧ seg W L[i].s L[j].e = loopWord L[i].z (L[j].s - L[i].s) ∧
      IsLoop L[i].z (L[j].s - L[i].s) (chainTriples L[i].z ((L.drop (i + 1)).take (j - i))) := by
  have hi : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  obtain ⟨h1, h2, hdist⟩ := List.pairwise_iff_getElem.mp (scan_same_label h hW) i j hi hj hij hz
  have hsij := (List.pairwise_iff_getElem.mp (scan_mono h) i j hi hj hij).1
  have hli := scan_links h L[i] (List.getElem_mem hi)
  have hlj := scan_links h L[j] (List.getElem_mem hj)
  have hfj := ScanFrom.links h L[j] (List.getElem_mem hj)
  have hei : L[i].s + L[i].z.length = L[i].e := (ScanFrom.links h L[i] (List.getElem_mem hi)).2.2.2.2.2
  have hej : L[j].s + L[j].z.length = L[j].e := hfj.2.2.2.2.2
  have hzl : L[j].z.length = L[i].z.length := by rw [hz]
  have heN := hfj.e_le
  -- the two occurrences of `z` cover `W[s_i, e_j)`
  have hY : seg W L[i].s L[j].e = loopWord L[i].z (L[j].s - L[i].s) := by
    rw [← seg_append (show L[i].s ≤ L[j].s by omega) (show L[j].s ≤ L[j].e by omega) heN, hlj.2.2.2.2.2.2, loopWord,
      ← hz]
    congr 1
    rw [← hli.2.2.2.2.2.2, seg_take_eq (by omega), show L[i].s + (L[j].s - L[i].s) = L[j].s by omega]
  refine ⟨hdist, hY, hli.2.2.1, hdist, ?_⟩
  -- the scan of `♭Y = W[p_{i+1}, e_j)` restarts the scan of `W` (Lemma 3.8)
  have hrest : L[i + 1].p = L[i].s + 1 := (scan_restarts h).2.1 i hi1
  obtain ⟨L', hL', -⟩ := scan_exists_unique (loopWord L[i].z (L[j].s - L[i].s)).tail
  have hscan : IsScan (seg W L[i + 1].p L[j].e) L' := by
    rw [hrest, ← seg_tail_left, hY]; exact hL'
  have hR := scan_restart h (i := i + 1) (j := j + 1) (by omega) (by omega) hscan
  rw [Nat.add_sub_add_right] at hR
  have hlen := congrArg List.length hR
  simp only [List.length_take, List.length_map, List.length_drop] at hlen
  have hk' : j - i - 1 < L'.length := by omega
  have hLk : L'[j - i - 1] = L[j].shift L[i + 1].p := by
    have e := congrArg (fun l : List Link => l[j - i - 1]?) hR
    simp only [List.getElem?_take, List.getElem?_map, List.getElem?_drop, if_pos (show j - i - 1 < j - i by omega),
      show i + 1 + (j - i - 1) = j by omega, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk',
      Option.map_some'] at e
    exact Option.some.inj e
  have hM : ∀ l ∈ (L.drop (i + 1)).take (j - i), L[i + 1].p ≤ l.p ∧ l.p ≤ l.s := by
    intro l hl
    have hl' := List.mem_of_mem_take hl
    exact ⟨(ScanFrom.drop h (i + 1) hi1).p_le l hl', (ScanFrom.links h l (List.mem_of_mem_drop hl')).occ.1⟩
  refine ⟨L', j - i - 1, hk', hL', ?_, ?_, ?_⟩
  · rw [hLk]; simp only [Link.shift]; omega
  · rw [hLk]; simp only [Link.shift]; omega
  · rw [show j - i - 1 + 1 = j - i by omega, hR, chainTriples_shift _ hM]

/-- Entry `t` of `chainTriples y M`: the label before link `t` (`y` for the first), then the label and advance of link
`t`. -/
theorem chainTriples_getElem? (y : Word) (M : List Link) (t : ℕ) :
    (chainTriples y M)[t]? = M[t]?.map (fun l => ((y :: M.map Link.z).getD t [], l.z, l.adv)) := by
  induction M generalizing y t with
  | nil => rfl
  | cons l M ih =>
    cases t with
    | zero => rfl
    | succ t => simp only [chainTriples, List.getElem?_cons_succ, ih, List.map_cons, List.getD_cons_succ]

/-- The list of Lemma 4.3 is `(τ_{i+1}, …, τ_j)`: it has `j - i` entries, and entry `t` is the triple
`(z_{i+t}, z_{i+t+1}, λ_{i+t+1})` of the link at position `i + t + 1`. -/
theorem forced_triples_spec {L : List Link} {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    (chainTriples L[i].z ((L.drop (i + 1)).take (j - i))).length = j - i ∧
      ∀ t (ht : t < j - i), (chainTriples L[i].z ((L.drop (i + 1)).take (j - i)))[t]? =
        some (L[i + t].z, L[i + t + 1].z, L[i + t + 1].adv) := by
  refine ⟨by rw [chainTriples_length, List.length_take, List.length_drop]; omega, fun t ht => ?_⟩
  rw [chainTriples_getElem?, List.getElem?_take, if_pos ht, List.getElem?_drop,
    show i + 1 + t = i + t + 1 by omega, List.getElem?_eq_getElem (by omega), Option.map_some']
  cases t with
  | zero => rfl
  | succ t =>
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, if_pos (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some', Option.getD_some, show i + 1 + t = i + (t + 1) by omega]

end Zimin.F42.BlockWalks
