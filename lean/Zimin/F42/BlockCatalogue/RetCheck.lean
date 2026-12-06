import Zimin.F42.BlockCatalogue.EntryDictionary

/-! A finite certificate for a first-return row, checked against the word scan and the dictionary. The candidate links
can come from any source. Each link is checked for earliest end and minimal suffix, and the tail is checked for absence
of a dictionary label. -/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

/-- Finite test for the permitted distances of a label. -/
def distB (z : Word) (d : ℕ) : Bool :=
  decide (d = z.length) || (decide (1 ≤ d ∧ d + 1 ≤ z.length) &&
    (List.range z.length).all fun i => decide (i + d < z.length → z[i]? = z[i+d]?))

theorem distB_iff {z : Word} {d : ℕ} : distB z d = true ↔ Dist z d := by
  simp only [distB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Dist, Period]
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, hp⟩)
    · exact Or.inr h
    · exact Or.inl ⟨h1, h2, fun i hi => hp i (by omega) hi⟩
  · rintro (⟨h1, h2, hp⟩ | h)
    · exact Or.inr ⟨⟨h1, h2⟩, fun i _ => hp i⟩
    · exact Or.inl h

private theorem lookup_label {z : Word} {a : ℕ × ℕ × ℕ}
    (hf : LabelTables.RTrie.find LabelTables.rdict z = some a) :
    a.1 < 3502 ∧ dict.lab a.1 = z := by
  have h := LabelTables.find_rank LabelTables.Rank.forget_eq LabelTables.Rank.ann_ok hf
  exact ⟨h.1.trans_eq LabelDictionary.labels_length, h.2.1⟩

private def freeB (w : Word) : Bool :=
  w.tails.all fun v => (LabelTables.RTrie.walk LabelTables.rdict v).isEmpty

private theorem freeB_sound {w : Word} (h : freeB w = true) : Free 3 w := by
  intro hc
  obtain ⟨z, hz, a, b, rfl⟩ := (LabelDictionary.contains_iff_label w).mp hc
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hz
  have hg : LabelDictionary.labels.getD i [] = z := by rw [LabelDictionary.getD_of_lt hi, hei]
  have hs := LabelTables.annChk_find _ _ _ 0 LabelTables.Rank.ann_ok i hi
  change LabelTables.RTrie.find LabelTables.rdict (LabelDictionary.labels.getD i []) = _ at hs
  rw [hg] at hs
  have hw := LabelTables.walk_complete _ _ _ _ hs (List.prefix_append z b)
  have ht : z ++ b ∈ (a ++ z ++ b).tails :=
    (List.mem_tails _ _).mpr ⟨a, (List.append_assoc a z b).symm⟩
  have hn := List.isEmpty_iff.mp (List.all_eq_true.mp h _ ht)
  rw [hn] at hw
  simp at hw

private def firstB (W : Word) (p : ℕ) (l : Link) : Bool :=
  decide (l.p = p ∧ l.e ≤ W.length ∧ l.s + l.z.length = l.e ∧ l.z <:+ seg W p l.e) &&
    ((LabelTables.RTrie.find LabelTables.rdict l.z).isSome && freeB (seg W p (l.e - 1)))

private theorem firstB_sound {W : Word} {p : ℕ} {l : Link} (h : firstB W p l = true) :
    FirstLink W p l := by
  obtain ⟨⟨hp, hend, hsz, hsuf⟩, ha, hfree⟩ :
      (l.p = p ∧ l.e ≤ W.length ∧ l.s + l.z.length = l.e ∧ l.z <:+ seg W p l.e) ∧
      (LabelTables.RTrie.find LabelTables.rdict l.z).isSome = true ∧ freeB (seg W p (l.e - 1)) = true := by
    simpa only [firstB, Bool.and_eq_true, decide_eq_true_eq] using h
  obtain ⟨a, hf⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨hbound, heq⟩ := lookup_label hf
  have hz := heq ▸ dict.lab_minimal a.1 hbound
  refine ⟨hp, hend, ⟨l.z, hz.1, (factor_iff_infix _ _).mpr hsuf.isInfix⟩, ?_, ⟨hsuf, hz.1, ?_⟩, hsz⟩
  · intro e he
    exact free_prefix (freeB_sound hfree) (seg_prefix (by omega) (by omega))
  · intro y hy hi
    by_contra hn
    have hyz : y <:+ l.z := List.suffix_of_suffix_length_le hy hsuf (by omega)
    exact hz.2 y ((factor_iff_infix _ _).mpr hyz.isInfix) (by omega) hi

private def scanB (W : Word) (p : ℕ) : List Link → Bool
  | [] => freeB (W.drop p)
  | l :: ls => firstB W p l && scanB W (l.s + 1) ls

private theorem scanB_sound {W : Word} {p : ℕ} {L : List Link} (h : scanB W p L = true) :
    ScanFrom W p L := by
  induction L generalizing p with
  | nil => exact .stop (freeB_sound h)
  | cons l ls ih =>
    simp only [scanB, Bool.and_eq_true] at h
    obtain ⟨hl, ht⟩ := h
    exact .link (firstB_sound hl) (ih ht)

private theorem rankB_sound {w : Word} {i : ℕ}
    (h : LabelTables.isR (LabelTables.RTrie.find LabelTables.rdict w) i = true) : dict.rk w = i := by
  obtain ⟨a, hf, hr⟩ := LabelTables.isR_sound h
  obtain ⟨hi, he⟩ := lookup_label hf
  exact (congrArg dict.rk he.symm).trans ((dict.rk_lab _ hi).trans hr)

private def triplesB : List Tri → List NTri → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    LabelTables.isR (LabelTables.RTrie.find LabelTables.rdict a.1) b.1 &&
      (LabelTables.isR (LabelTables.RTrie.find LabelTables.rdict a.2.1) b.2.1 &&
        (decide (a.2.2 = b.2.2) && triplesB as bs))
  | _, _ => false

private theorem triplesB_sound {ts : List Tri} {ns : List NTri} (h : triplesB ts ns = true) :
    ts.map (encT dict) = ns := by
  induction ts generalizing ns with
  | nil => cases ns <;> simp_all [triplesB]
  | cons a as ih =>
    cases ns with
    | nil => simp [triplesB] at h
    | cons b bs =>
      simp only [triplesB, Bool.and_eq_true, decide_eq_true_eq] at h
      have he : encT dict a = b := by
        rw [encT, rankB_sound h.1, rankB_sound h.2.1, h.2.2.1]
      rw [List.map_cons, he, ih h.2.2.2]

/-- Validate the entire loop, independently of whether it is a first return. -/
def checkLoopRaw (z : Word) (d : ℕ) (L : List Link) (ts : List NTri) : Bool :=
  scanB (loopWord z d).tail 0 L &&
    ((List.finRange L.length).any (fun k => decide (k.val + 1 = L.length ∧
      (L.get k).s + 1 = d ∧ (L.get k).e + 1 = d + z.length)) &&
    triplesB (chainTriples z L) ts)

theorem checkLoopRaw_sound {z : Word} {d : ℕ} {L : List Link} {ts : List NTri}
    (hz : FactorMinimal3 z) (hd : Dist z d) (hc : checkLoopRaw z d L ts = true) :
    IsLoop z d (chainTriples z L) ∧ (chainTriples z L).map (encT dict) = ts := by
  simp only [checkLoopRaw, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hscan, ⟨k, _, hlen, hs, he⟩, hn⟩ := hc
  refine ⟨⟨hz, hd, L, k.val, k.isLt, scanB_sound hscan, hs, he, ?_⟩, triplesB_sound hn⟩
  rw [hlen, List.take_length]

/-- A loop is a first return exactly when its targets before the last differ from its source. -/
def noEarly (z : Word) (L : List Link) : Bool :=
  (chainTriples z L).dropLast.all fun t => decide (t.2.1 ≠ z)

theorem noEarly_iff_ret {z : Word} {d : ℕ} {L : List Link} (hl : IsLoop z d (chainTriples z L)) :
    noEarly z L = true ↔ Ret z d := by
  simp only [noEarly, List.all_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, hl, h⟩
  · rintro ⟨T, hT, h⟩
    obtain ⟨U, _, hu⟩ := loop_exists_unique hl.1 hl.2.1
    exact (hu T hT |>.trans (hu _ hl).symm) ▸ h

/-- Check a candidate first-return row, including its exact encoded loop. -/
def checkLoop (z : Word) (d : ℕ) (L : List Link) (ts : List NTri) : Bool :=
  checkLoopRaw z d L ts && noEarly z L

theorem checkLoop_sound {z : Word} {d : ℕ} {L : List Link} {ts : List NTri}
    (hz : FactorMinimal3 z) (hd : Dist z d) (hc : checkLoop z d L ts = true) :
    IsLoop z d (chainTriples z L) ∧ (chainTriples z L).map (encT dict) = ts ∧ Ret z d := by
  simp only [checkLoop, Bool.and_eq_true] at hc
  obtain ⟨hl, he⟩ := checkLoopRaw_sound hz hd hc.1
  exact ⟨hl, he, (noEarly_iff_ret hl).mp hc.2⟩

end Zimin.F42.BlockCatalogue
