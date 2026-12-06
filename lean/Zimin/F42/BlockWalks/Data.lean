import Zimin.F42.BlockWalks.Occ

/-!
# Label data along the scan (paper, Lemmas 3.11 and 3.13)

`g(z)`, `tail(z)` and the transition triples are the maxima and the set of Definitions 3.10 and 3.12. The theorems
below state the facts about the scan from which the bounds follow: the first advance is a value `|B| - |z₁| + 1` of a
boundary word `B` with label `z₁`, the tail is a `Z₃`-free word with prefix `z_r♭`, and consecutive links give a
transition triple. Their conclusions are literally the bodies of `Adv`, `TailLen` and `Triple` of the label-data
definitions, so that `λ₁ ≤ g(z₁)` and `|tail| ≤ tail(z_r)` follow from the upper-bound half of `Greatest`.
-/

namespace Zimin.F42.BlockWalks
open Words

/-- Lemma 3.11(a), the first advance: `λ₁ = |B₁| - |z₁| + 1` for the boundary word `B₁` with label `z₁`. -/
theorem scan_first_adv {W : Word} {L : List Link} (h : IsScan W L) (hL : 0 < L.length) :
    ∃ B, Boundary3 B ∧ ShortestSuffix3 B L[0].z ∧ L[0].adv = B.length - L[0].z.length + 1 := by
  obtain ⟨hB, hz, _, _, hadv, _⟩ := scan_links h L[0] (List.getElem_mem hL)
  exact ⟨_, hB, hz, hadv⟩

/-- Lemma 3.11(a): `λ₁ ≤ g(z₁)` for every upper bound `g` of the values `|B| - |z₁| + 1` (in particular their maximum). -/
theorem scan_first_adv_le {W : Word} {L : List Link} (h : IsScan W L) (hL : 0 < L.length) (g : ℕ)
    (hg : ∀ B, Boundary3 B → ShortestSuffix3 B L[0].z → B.length - L[0].z.length + 1 ≤ g) : L[0].adv ≤ g := by
  obtain ⟨B, hB, hz, hadv⟩ := scan_first_adv h hL
  rw [hadv]; exact hg B hB hz

/-- Lemma 3.11(a), the tail: a `Z₃`-free word with prefix `z_r♭`. -/
theorem scan_tail_data {W : Word} {L : List Link} (h : IsScan W L) (hL : L ≠ []) :
    Free 3 (tailWord W L) ∧ (L.getLast hL).z.tail <+: tailWord W L :=
  ⟨(scan_tail h).1, (scan_prefixes h).2 hL⟩

/-- Lemma 3.11(a): the tail has length at most `tail(z_r)`, for every upper bound of the lengths of `Z₃`-free words
with prefix `z_r♭` (in particular their maximum). -/
theorem scan_tail_le {W : Word} {L : List Link} (h : IsScan W L) (hL : L ≠ []) (t : ℕ)
    (ht : ∀ u, Free 3 u → (L.getLast hL).z.tail <+: u → u.length ≤ t) : (tailWord W L).length ≤ t :=
  ht _ (scan_tail_data h hL).1 (scan_tail_data h hL).2

/-- Two occurrences of a `Z₃`-instance `z` at `a < b` in a `Z₄`-free word: `b ≤ a + |z|` (window lemma) and
`b - a ∈ Per(z) ∪ {|z|}`. -/
theorem occ_dist {W z : Word} {a b : ℕ} (hW : Free 4 W) (hz : Instance 3 z) (ha : OccursAt z W a)
    (hb : OccursAt z W b) (hab : a < b) : b ≤ a + z.length ∧ Dist z (b - a) := by
  have hwin : b ≤ a + z.length := free_window (n := 2) hW hz ha hb
  refine ⟨hwin, ?_⟩
  by_cases heq : b - a = z.length
  · exact Or.inr heq
  · refine Or.inl ⟨by omega, by omega, fun i hi => ?_⟩
    obtain ⟨_, hsa⟩ := occursAt_iff.mp ha
    obtain ⟨_, hsb⟩ := occursAt_iff.mp hb
    have h1 : z[i]? = W[b + i]? := by
      rw [← hsb, seg_getElem?, if_pos (by omega)]
    have h2 : z[i + (b - a)]? = W[b + i]? := by
      rw [← hsa, seg_getElem?, if_pos (by omega), show a + (i + (b - a)) = b + i by omega]
    rw [h1, h2]

/-- Lemma 3.11(b): if `W` is `Z₄`-free and links `i < j` have the same label `z`, then `1 ≤ s_j - s_i ≤ |z|` and
`s_j - s_i ∈ Per(z) ∪ {|z|}`. -/
theorem scan_same_label {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) :
    L.Pairwise (fun a b => a.z = b.z → 1 ≤ b.s - a.s ∧ b.s - a.s ≤ a.z.length ∧ Dist a.z (b.s - a.s)) := by
  have hmono := scan_mono h
  have hlinks := ScanFrom.links h
  rw [List.pairwise_iff_getElem] at hmono ⊢
  intro i j hi hj hij hzz
  have hlt := (hmono i j hi hj hij).1
  have hoa := (hlinks _ (List.getElem_mem hi)).occursAt
  have hob := (hlinks _ (List.getElem_mem hj)).occursAt
  rw [← hzz] at hob
  obtain ⟨h1, h2⟩ := occ_dist hW (hlinks _ (List.getElem_mem hi)).minimal.1 hoa hob hlt
  exact ⟨by omega, by omega, h2⟩

/-- The same facts for any two links with the same label, in either order of the list. -/
theorem scan_same_label_mem {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) :
    ∀ a ∈ L, ∀ b ∈ L, a.z = b.z → a.s < b.s → b.s ≤ a.s + a.z.length ∧ Dist a.z (b.s - a.s) := by
  intro a ha b hb hzz hlt
  have hoa := (ScanFrom.links h a ha).occursAt
  have hob := (ScanFrom.links h b hb).occursAt
  rw [← hzz] at hob
  exact occ_dist hW (ScanFrom.links h a ha).minimal.1 hoa hob hlt

/-- Lemma 3.11(b): in the scan of a `Z₄`-free word, the starts of the links labelled `z`, measured from the first of
them, form a set as in Definition 3.10; so their number is a size `k` with `Cap z k`. -/
theorem scan_label_cap {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) (z : Word)
    (hz : ∃ l ∈ L, l.z = z) : Cap z (L.filter (fun l => l.z = z)).length := by
  obtain ⟨l₀, hl₀, hl₀z⟩ := hz
  have hl₀F : l₀ ∈ L.filter (fun l => l.z = z) := List.mem_filter.mpr ⟨hl₀, by simpa using hl₀z⟩
  have hpairF : (L.filter (fun l => l.z = z)).Pairwise (fun a b => a.s < b.s) :=
    ((scan_mono h).sublist List.filter_sublist).imp fun hab => hab.1
  generalize hF : L.filter (fun l => l.z = z) = F at hl₀F hpairF ⊢
  have hmemF : ∀ l ∈ F, l ∈ L ∧ l.z = z := fun l hl => by rw [← hF] at hl; simpa using hl
  have hne : F ≠ [] := List.ne_nil_of_mem hl₀F
  obtain ⟨f, F', hFeq⟩ := List.exists_cons_of_ne_nil hne
  have hfF : f ∈ F := by rw [hFeq]; exact List.mem_cons_self ..
  have hge : ∀ l ∈ F, f.s ≤ l.s := by
    intro l hl
    rw [hFeq] at hl hpairF
    rcases List.mem_cons.mp hl with rfl | hl
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpairF).1 l hl |>.le
  have hdist : ∀ a ∈ F, ∀ b ∈ F, a.s < b.s → b.s ≤ a.s + z.length ∧ Dist z (b.s - a.s) := by
    intro a ha b hb hlt
    have hza := (hmemF a ha).2; have hzb := (hmemF b hb).2
    have := scan_same_label_mem h hW a (hmemF a ha).1 b (hmemF b hb).1 (hza.trans hzb.symm) hlt
    rwa [hza] at this
  refine ⟨F.map (fun l => l.s - f.s), ⟨?_, ?_, ?_, ?_⟩, by simp⟩
  · -- no repetitions: the starts increase
    have : (F.map (fun l => l.s - f.s)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab => by have := hge a ha; have := hge b hb; omega) hpairF
    exact this.imp (fun hab => Nat.ne_of_lt hab)
  · exact List.mem_map.mpr ⟨f, hfF, Nat.sub_self _⟩
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    by_cases hlf : f.s < l.s
    · have := (hdist f hfF l hl hlf).1; omega
    · omega
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have h1 := hge a ha; have h2 := hge b hb
    have := (hdist a ha b hb (by omega)).2
    rwa [show b.s - f.s - (a.s - f.s) = b.s - a.s by omega]

/-- Lemma 3.11(b): at most `κ(z)` links of a `Z₄`-free word have label `z`, for every upper bound of the sizes in
Definition 3.10 (in particular their maximum `κ(z)`). -/
theorem scan_label_count_le {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) (z : Word) (k : ℕ)
    (hk : ∀ D, CapSet z D → D.length ≤ k) : (L.filter (fun l => l.z = z)).length ≤ k := by
  by_cases hz : ∃ l ∈ L, l.z = z
  · obtain ⟨D, hD, hlen⟩ := scan_label_cap h hW z hz
    rw [← hlen]; exact hk D hD
  · have : L.filter (fun l => l.z = z) = [] := by
      rw [List.filter_eq_nil_iff]; intro l hl hlz; exact hz ⟨l, hl, by simpa using hlz⟩
    rw [this]; exact Nat.zero_le k

/-- Lemma 3.13: the triple `τ_m = (z_{m-1}, z_m, λ_m)` of consecutive links is a transition triple — the boundary word
`B_m` has label `z_m`, `λ_m = |B_m| - |z_m| + 1`, and `z_{m-1}♭` is a proper prefix of `B_m`. -/
theorem scan_triples {W : Word} {L : List Link} (h : IsScan W L) : ∀ i (hi : i + 1 < L.length),
    FactorMinimal3 L[i].z ∧ ∃ B, Boundary3 B ∧ ShortestSuffix3 B L[i + 1].z ∧
      L[i + 1].adv = B.length - L[i + 1].z.length + 1 ∧ L[i].z.tail <+: B ∧ L[i].z.tail.length < B.length := by
  intro i hi
  obtain ⟨_, _, hmin, _, _, _, _⟩ := scan_links h L[i] (List.getElem_mem (by omega))
  obtain ⟨hB, hz, _, _, hadv, _, _⟩ := scan_links h L[i + 1] (List.getElem_mem hi)
  obtain ⟨hpre, hlt⟩ := (scan_prefixes h).1 i hi
  exact ⟨hmin, _, hB, hz, hadv, hpre, hlt⟩

end Zimin.F42.BlockWalks
