import Zimin.F42.BlockCatalogue.Defs

/-!
# BlockCatalogue: the aggregator of largest advances

`nAgg` keeps one record per key (exit rank, labels), the largest advance among the records with that key, and sorts by
key; the weight becomes an integer. `nAgg_ge`: every record is dominated by the record of its key. `nAgg_attained`:
every weight is the advance of a record with that key. `nAgg_keys_nodup`: the keys are distinct.
-/

namespace Zimin.F42.BlockCatalogue

/-- A record: exit rank, labels, advance. -/
abbrev Rec := ℕ × List ℕ × ℕ

theorem rkey_upd (e w : Rec) : rkey (e.1, e.2.1, max e.2.2 w.2.2) = rkey e := rfl

theorem aggUpd_keys_sub (w : Rec) : ∀ (es : List Rec), ∀ k ∈ (aggUpd w es).map rkey, k ∈ es.map rkey ∨ k = rkey w
  | [], k, hk => by simp [aggUpd] at hk; exact Or.inr hk
  | e :: es, k, hk => by
    unfold aggUpd at hk
    split at hk
    · rw [List.map_cons, rkey_upd] at hk; exact Or.inl (by simpa using hk)
    · rw [List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Or.inl (List.mem_cons_self ..)
      · rcases aggUpd_keys_sub w es k hk with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

theorem aggUpd_nodup (w : Rec) : ∀ (es : List Rec), (es.map rkey).Nodup → ((aggUpd w es).map rkey).Nodup
  | [], _ => by simp [aggUpd]
  | e :: es, h => by
    rw [List.map_cons, List.nodup_cons] at h
    unfold aggUpd
    split
    · rw [List.map_cons, rkey_upd, List.nodup_cons]; exact h
    · next hne =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, aggUpd_nodup w es h.2⟩
      rcases aggUpd_keys_sub w es _ hm with h' | h'
      · exact h.1 h'
      · exact hne h'

theorem aggUpd_ge (w : Rec) : ∀ (es : List Rec), ∀ v ∈ w :: es, ∃ e ∈ aggUpd w es, rkey e = rkey v ∧ v.2.2 ≤ e.2.2
  | [], v, hv => by
    rw [List.mem_singleton] at hv; subst hv
    exact ⟨v, by simp [aggUpd], rfl, le_rfl⟩
  | e0 :: es, v, hv => by
    unfold aggUpd
    split
    · next heq =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨_, List.mem_cons_self .., by rw [rkey_upd, heq], Nat.le_max_right _ _⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨_, List.mem_cons_self .., rkey_upd _ _, Nat.le_max_left _ _⟩
        · exact ⟨v, List.mem_cons_of_mem _ hv, rfl, le_rfl⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · obtain ⟨e, he, h1, h2⟩ := aggUpd_ge v es v (List.mem_cons_self ..)
        exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨v, List.mem_cons_self .., rfl, le_rfl⟩
        · obtain ⟨e, he, h1, h2⟩ := aggUpd_ge w es v (List.mem_cons_of_mem _ hv)
          exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩

theorem aggUpd_att (w : Rec) : ∀ (es : List Rec), ∀ e ∈ aggUpd w es, ∃ v ∈ w :: es, rkey v = rkey e ∧ v.2.2 = e.2.2
  | [], e, he => by
    simp only [aggUpd, List.mem_singleton] at he; subst he
    exact ⟨e, List.mem_cons_self .., rfl, rfl⟩
  | e0 :: es, e, he => by
    unfold aggUpd at he
    split at he
    · next heq =>
      rcases List.mem_cons.mp he with rfl | he
      · by_cases hm : w.2.2 ≤ e0.2.2
        · exact ⟨e0, List.mem_cons_of_mem _ (List.mem_cons_self ..), (rkey_upd _ _).symm, (Nat.max_eq_left hm).symm⟩
        · exact ⟨w, List.mem_cons_self .., by rw [rkey_upd, heq], (Nat.max_eq_right (by omega)).symm⟩
      · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), rfl, rfl⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl⟩
      · obtain ⟨v, hv, h1, h2⟩ := aggUpd_att w es e he
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨v, List.mem_cons_self .., h1, h2⟩
        · exact ⟨v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), h1, h2⟩

theorem aggU_nodup : ∀ ws : List Rec, ((aggU ws).map rkey).Nodup
  | [] => by simp [aggU]
  | w :: ws => aggUpd_nodup w (aggU ws) (aggU_nodup ws)

theorem aggU_ge : ∀ (ws : List Rec), ∀ w ∈ ws, ∃ e ∈ aggU ws, rkey e = rkey w ∧ w.2.2 ≤ e.2.2
  | [], _, h => by simp at h
  | w0 :: ws, w, hw => by
    show ∃ e ∈ aggUpd w0 (aggU ws), rkey e = rkey w ∧ w.2.2 ≤ e.2.2
    rcases List.mem_cons.mp hw with rfl | hw
    · exact aggUpd_ge w (aggU ws) w (List.mem_cons_self ..)
    · obtain ⟨e1, he1, k1, l1⟩ := aggU_ge ws w hw
      obtain ⟨e, he, k, l⟩ := aggUpd_ge w0 (aggU ws) e1 (List.mem_cons_of_mem _ he1)
      exact ⟨e, he, k.trans k1, le_trans l1 l⟩

theorem aggU_att : ∀ (ws : List Rec), ∀ e ∈ aggU ws, ∃ w ∈ ws, rkey w = rkey e ∧ w.2.2 = e.2.2
  | [], _, h => by simp [aggU] at h
  | w0 :: ws, e, he => by
    obtain ⟨v, hv, k, l⟩ := aggUpd_att w0 (aggU ws) e he
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨v, List.mem_cons_self .., k, l⟩
    · obtain ⟨w, hw, k1, l1⟩ := aggU_att ws v hv
      exact ⟨w, List.mem_cons_of_mem _ hw, k1.trans k, l1.trans l⟩

theorem aggIns_perm (e : Rec) : ∀ l : List Rec, List.Perm (aggIns e l) (e :: l)
  | [] => List.Perm.refl _
  | e' :: l => by
    unfold aggIns
    split
    · exact List.Perm.refl _
    · exact ((aggIns_perm e l).cons e').trans (List.Perm.swap e e' l)

theorem aggSort_perm : ∀ l : List Rec, List.Perm (aggSort l) l
  | [] => List.Perm.refl _
  | e :: l => (aggIns_perm e (aggSort l)).trans ((aggSort_perm l).cons e)

theorem mem_nAgg {ws : List Rec} {e : ℕ × List ℕ × ℤ} :
    e ∈ nAgg ws ↔ ∃ e0 ∈ aggU ws, (e0.1, e0.2.1, (e0.2.2 : ℤ)) = e := by
  rw [nAgg, List.mem_map]
  exact exists_congr fun e0 => and_congr_left fun _ => (aggSort_perm _).mem_iff

/-- Every record is dominated by the record of its key. -/
theorem nAgg_ge {ws : List Rec} {w : Rec} (h : w ∈ ws) :
    ∃ e ∈ nAgg ws, e.1 = w.1 ∧ e.2.1 = w.2.1 ∧ (w.2.2 : ℤ) ≤ e.2.2 := by
  obtain ⟨e, he, k, l⟩ := aggU_ge ws w h
  simp only [rkey, Prod.mk.injEq] at k
  exact ⟨_, mem_nAgg.mpr ⟨e, he, rfl⟩, k.1, k.2, Int.ofNat_le.mpr l⟩

/-- Every weight is the advance of a record with that key. -/
theorem nAgg_attained {ws : List Rec} {e : ℕ × List ℕ × ℤ} (h : e ∈ nAgg ws) :
    ∃ w ∈ ws, w.1 = e.1 ∧ w.2.1 = e.2.1 ∧ (w.2.2 : ℤ) = e.2.2 := by
  obtain ⟨e0, he0, rfl⟩ := mem_nAgg.mp h
  obtain ⟨w, hw, k, l⟩ := aggU_att ws e0 he0
  simp only [rkey, Prod.mk.injEq] at k
  exact ⟨w, hw, k.1, k.2, by rw [l]⟩

/-- The keys of the aggregate are distinct. -/
theorem nAgg_keys_nodup (ws : List Rec) : ((nAgg ws).map fun e => (e.1, e.2.1)).Nodup := by
  rw [nAgg, List.map_map]
  have : ((fun e : ℕ × List ℕ × ℤ => (e.1, e.2.1)) ∘ fun e : Rec => (e.1, e.2.1, (e.2.2 : ℤ))) = rkey := rfl
  rw [this, ((aggSort_perm _).map rkey).nodup_iff]
  exact aggU_nodup ws

end Zimin.F42.BlockCatalogue
