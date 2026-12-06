import Zimin.F42.Z3Prefix.Upto1024
import Zimin.F42.Z3Prefix.Checks.P04H0
import Zimin.F42.Z3Prefix.Checks.P04H1
import Zimin.F42.Z3Prefix.Checks.P05H0
import Zimin.F42.Z3Prefix.Checks.P05H1
import Zimin.F42.Z3Prefix.Checks.P06H0
import Zimin.F42.Z3Prefix.Checks.P06H1
import Zimin.F42.Z3Prefix.Checks.P07H0
import Zimin.F42.Z3Prefix.Checks.P07H1

/-!
# Z3Prefix — checkpoint K = 2048 (segment S2: pages 4–7)

`node` on the IDs 1024 … 2047 is glued from the 8 half-page check modules of S2
(`good_trans` over adjacent intervals) and the previous checkpoint `Upto1024`.

Exact coverage of 0 … 2047 is the type of `nodes_below`, proved by the kernel.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Upto2048
open Words Z3Core Z3Table Z3Prefix

/-- `node` on the IDs 1024 … 2047 of segment S2. -/
theorem segment : Good rowsP tailsP 1024 2048 :=
    good_trans (Upto1024.good_of_checks 1024 128 Checks.P04H0.half_checked) <|
    good_trans (Upto1024.good_of_checks 1152 128 Checks.P04H1.half_checked) <|
    good_trans (Upto1024.good_of_checks 1280 128 Checks.P05H0.half_checked) <|
    good_trans (Upto1024.good_of_checks 1408 128 Checks.P05H1.half_checked) <|
    good_trans (Upto1024.good_of_checks 1536 128 Checks.P06H0.half_checked) <|
    good_trans (Upto1024.good_of_checks 1664 128 Checks.P06H1.half_checked) <|
    good_trans (Upto1024.good_of_checks 1792 128 Checks.P07H0.half_checked) <|
    (Upto1024.good_of_checks 1920 128 Checks.P07H1.half_checked)
theorem good : Good rowsP tailsP 0 2048 := good_trans Upto1024.good segment
theorem nodes_below : ∀ i : Fin 77381, i.val < 2048 → node rowsP tailsP i = true := good_nodes good
theorem free_below : ∀ i : Fin 77381, i.val < 2048 → Words.Free 3 (rowsP i).word :=
  nodes_free_below 2048 nodes_below
theorem pages_free_upto : ∀ p : Fin 14, p.val < 2048 / 256 → ∀ o : Fin 256, Words.Free 3 ((pageAt p).get o).row.word := by
  intro p hp o
  have hlt : 256 * p.val + o.val < 2048 := by have := o.isLt; omega
  have h := free_below ⟨256 * p.val + o.val, Upto1024.addr_lt p o⟩ hlt
  have e : rowsP ⟨256 * p.val + o.val, Upto1024.addr_lt p o⟩ = ((pageAt p).get o).row :=
    congrArg Entry.row (Upto1024.getP_addr p o)
  rw [e] at h
  exact h
end Zimin.F42.Z3Prefix.Upto2048
