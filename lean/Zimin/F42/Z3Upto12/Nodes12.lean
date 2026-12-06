import Zimin.F42.Z3Prefix.Upto3584
import Zimin.F42.Z3Upto12.Bounded12
import Zimin.F42.Z3Upto12.Table12
import Zimin.F42.Z3Upto12.Checks.N0
import Zimin.F42.Z3Upto12.Checks.N1
import Zimin.F42.Z3Upto12.Checks.N2
import Zimin.F42.Z3Upto12.Checks.N3
import Zimin.F42.Z3Upto12.Checks.N4

/-!
# Z3Upto12 — the nodes of pages 14–16 and the freeness of all 4219 words of length ≤ 12

* `getQ_lt`, `rowsQ_lt`, `tailsQ_lt` — below 3584 the extended table is the table of `Z3Prefix`: `getQ i = getP i`, and
  likewise `rowsQ`, `tailsQ` (by definition).
* `good_new` / `nodes_new` — `node` on every ID 3584 … 4218, glued from the five check
  modules `N0 … N4` (`good_trans` over adjacent intervals). Exact coverage is the type of `nodes_new`.
* `free_below12` — the words of all IDs below 4219 are free: below 3584 by `Upto3584.free_below`, above by `free_extend`
  and `nodes_new`.
* `getQ_addr`, `pages_free12` — the bridge to the real getters of the 17 pages and their freeness.

The node and freeness results concern the IDs below 4219 only; `getQ_addr` addresses all 4352 records of the 17 pages
and says nothing about their words. Nothing here concerns branches.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Nodes12
open Words Z3Core Z3Table Z3Prefix

theorem getQ_lt (i : Fin 77381) (h : i.val < 3584) : getQ i = getP i := by
  unfold getQ
  rw [if_pos h]

theorem rowsQ_lt (i : Fin 77381) (h : i.val < 3584) : rowsQ i = rowsP i := by
  unfold rowsQ rowsP
  rw [getQ_lt i h]

theorem tailsQ_lt (i : Fin 77381) (h : i.val < 3584) : tailsQ i = tailsP i := by
  unfold tailsQ tailsP
  rw [getQ_lt i h]

/-- A `nodeChecks` of `blockIds s k` on the extended table gives `node` on the whole interval `[s, s + k)`. -/
theorem good_of_checksQ (s k : ℕ) (h : nodeChecks rowsQ tailsQ (blockIds s k) = true) :
    Good rowsQ tailsQ s (s + k) :=
  fun i h1 h2 => node_of_mem h (Upto1024.mem_blockIds k s i h1 h2)

/-- `node` on the IDs 3584 … 4218 of pages 14–16. -/
theorem good_new : Good rowsQ tailsQ 3584 4219 :=
    good_trans (good_of_checksQ 3584 128 Checks.N0.chunk_checked) <|
    good_trans (good_of_checksQ 3712 128 Checks.N1.chunk_checked) <|
    good_trans (good_of_checksQ 3840 128 Checks.N2.chunk_checked) <|
    good_trans (good_of_checksQ 3968 128 Checks.N3.chunk_checked) <|
    (good_of_checksQ 4096 123 Checks.N4.chunk_checked)

theorem nodes_new : ∀ i : Fin 77381, 3584 ≤ i.val → i.val < 4219 → node rowsQ tailsQ i = true :=
  fun i h1 h2 => good_new i h1 h2

theorem free_below12 : ∀ i : Fin 77381, i.val < 4219 → Words.Free 3 (rowsQ i).word :=
  free_extend 3584 4219 (fun j hj => by rw [rowsQ_lt j hj]; exact Upto3584.free_below j hj) nodes_new

theorem addr17_lt (p : Fin 17) (o : Fin 256) : 256 * p.val + o.val < 77381 := by
  have := p.isLt; have := o.isLt; omega

/-- The address `256·p + o` of the extended table is record `o` of page `p` (p = 0 … 16). -/
theorem getQ_addr (p : Fin 17) (o : Fin 256) :
    getQ ⟨256 * p.val + o.val, addr17_lt p o⟩ = (pageAt17 p).get o := by
  have hp := p.isLt
  have ho := o.isLt
  by_cases h14 : p.val < 14
  · have h1 : 256 * p.val + o.val < 3584 := by omega
    rw [getQ_lt ⟨256 * p.val + o.val, addr17_lt p o⟩ h1]
    have e := Upto1024.getP_addr ⟨p.val, h14⟩ o
    unfold pageAt17
    rw [dif_pos h14]
    exact e
  · have h1 : ¬ 256 * p.val + o.val < 3584 := by omega
    have h2 : 256 * p.val + o.val < 4352 := by omega
    have h3 : (256 * p.val + o.val) / 256 - 14 = p.val - 14 := by omega
    have h4 : (256 * p.val + o.val) % 256 = o.val := by omega
    have e1 : (⟨(256 * p.val + o.val) / 256 - 14, by omega⟩ : Fin 3) = ⟨p.val - 14, by omega⟩ := Fin.ext h3
    have e2 : (⟨(256 * p.val + o.val) % 256, by omega⟩ : Fin 256) = o := Fin.ext h4
    unfold getQ pageAt17
    rw [if_neg h1, dif_pos h2, dif_neg h14]
    exact congrArg₂ Page.get (congrArg pageAtQ e1) e2

theorem pages_free12 : ∀ p : Fin 17, ∀ o : Fin 256, 256 * p.val + o.val < 4219 →
    Words.Free 3 ((pageAt17 p).get o).row.word := by
  intro p o h
  have hf := free_below12 ⟨256 * p.val + o.val, addr17_lt p o⟩ h
  have e : rowsQ ⟨256 * p.val + o.val, addr17_lt p o⟩ = ((pageAt17 p).get o).row :=
    congrArg Entry.row (getQ_addr p o)
  rw [e] at hf
  exact hf
end Zimin.F42.Z3Upto12.Nodes12
