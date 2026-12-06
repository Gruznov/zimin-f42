import Zimin.F42.Z3Prefix.Below
import Zimin.F42.Z3Prefix.Table
import Zimin.F42.Z3Prefix.Checks.P00H0
import Zimin.F42.Z3Prefix.Checks.P00H1
import Zimin.F42.Z3Prefix.Checks.P01H0
import Zimin.F42.Z3Prefix.Checks.P01H1
import Zimin.F42.Z3Prefix.Checks.P02H0
import Zimin.F42.Z3Prefix.Checks.P02H1
import Zimin.F42.Z3Prefix.Checks.P03H0
import Zimin.F42.Z3Prefix.Checks.P03H1

/-!
# Z3Prefix — checkpoint K = 1024 (segment S1: pages 0–3)

`node` on the IDs 0 … 1023 is glued from the 8 half-page check modules of S1
(`good_trans` over adjacent intervals).

Exact coverage of 0 … 1023 is the type of `nodes_below`, proved by the kernel.

This first checkpoint also proves the shared lemmas about `Table` (`mem_blockIds`, `good_of_checks`,
`addr_lt`, `getP_addr`), reused by the later checkpoints.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Upto1024
open Words Z3Core Z3Table Z3Prefix

/-- Every ID of `[s, s + k)` is listed by `blockIds s k`. -/
theorem mem_blockIds : ∀ (k s : ℕ) (i : Fin 77381), s ≤ i.val → i.val < s + k → i ∈ blockIds s k
  | 0, s, i, h1, h2 => absurd h2 (by omega)
  | k + 1, s, i, h1, h2 => by
    have hi := i.isLt
    have hs : s < 77381 := by omega
    simp only [blockIds, dif_pos hs, List.mem_cons]
    rcases Nat.eq_or_lt_of_le h1 with he | hlt
    · exact Or.inl (Fin.ext he.symm)
    · exact Or.inr (mem_blockIds k (s + 1) i (by omega) (by omega))

/-- A `nodeChecks` of `blockIds s k` gives `node` on the whole interval `[s, s + k)`. -/
theorem good_of_checks (s k : ℕ) (h : nodeChecks rowsP tailsP (blockIds s k) = true) :
    Good rowsP tailsP s (s + k) :=
  fun i h1 h2 => node_of_mem h (mem_blockIds k s i h1 h2)

theorem addr_lt (p : Fin 14) (o : Fin 256) : 256 * p.val + o.val < 77381 := by
  have := p.isLt; have := o.isLt; omega

/-- The address `256·p + o` of the partial table is record `o` of the page `p`. -/
theorem getP_addr (p : Fin 14) (o : Fin 256) :
    getP ⟨256 * p.val + o.val, addr_lt p o⟩ = (pageAt p).get o := by
  have hp := p.isLt
  have ho := o.isLt
  have h1 : 256 * p.val + o.val < 3584 := by omega
  have h2 : (256 * p.val + o.val) / 256 = p.val := by omega
  have h3 : (256 * p.val + o.val) % 256 = o.val := by omega
  have e1 : (⟨(256 * p.val + o.val) / 256, by omega⟩ : Fin 14) = p := Fin.ext h2
  have e2 : (⟨(256 * p.val + o.val) % 256, by omega⟩ : Fin 256) = o := Fin.ext h3
  unfold getP
  rw [dif_pos h1]
  exact congrArg₂ Page.get (congrArg pageAt e1) e2

/-- `node` on the IDs 0 … 1023 of segment S1. -/
theorem good : Good rowsP tailsP 0 1024 :=
    good_trans (good_of_checks 0 128 Checks.P00H0.half_checked) <|
    good_trans (good_of_checks 128 128 Checks.P00H1.half_checked) <|
    good_trans (good_of_checks 256 128 Checks.P01H0.half_checked) <|
    good_trans (good_of_checks 384 128 Checks.P01H1.half_checked) <|
    good_trans (good_of_checks 512 128 Checks.P02H0.half_checked) <|
    good_trans (good_of_checks 640 128 Checks.P02H1.half_checked) <|
    good_trans (good_of_checks 768 128 Checks.P03H0.half_checked) <|
    (good_of_checks 896 128 Checks.P03H1.half_checked)
theorem nodes_below : ∀ i : Fin 77381, i.val < 1024 → node rowsP tailsP i = true := good_nodes good
theorem free_below : ∀ i : Fin 77381, i.val < 1024 → Words.Free 3 (rowsP i).word :=
  nodes_free_below 1024 nodes_below
theorem pages_free_upto : ∀ p : Fin 14, p.val < 1024 / 256 → ∀ o : Fin 256, Words.Free 3 ((pageAt p).get o).row.word := by
  intro p hp o
  have hlt : 256 * p.val + o.val < 1024 := by have := o.isLt; omega
  have h := free_below ⟨256 * p.val + o.val, addr_lt p o⟩ hlt
  have e : rowsP ⟨256 * p.val + o.val, addr_lt p o⟩ = ((pageAt p).get o).row :=
    congrArg Entry.row (getP_addr p o)
  rw [e] at h
  exact h
end Zimin.F42.Z3Prefix.Upto1024
