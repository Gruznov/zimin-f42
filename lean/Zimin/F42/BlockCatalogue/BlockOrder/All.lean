import Zimin.F42.BlockCatalogue.BlockOrder.P00
import Zimin.F42.BlockCatalogue.BlockOrder.P01
import Zimin.F42.BlockCatalogue.BlockOrder.P02
import Zimin.F42.BlockCatalogue.BlockOrder.P03
import Zimin.F42.BlockCatalogue.BlockOrder.P04
import Zimin.F42.BlockCatalogue.BlockOrder.P05
import Zimin.F42.BlockCatalogue.BlockOrder.P06
import Zimin.F42.BlockCatalogue.BlockOrder.P07
import Zimin.F42.BlockCatalogue.BlockOrder.P08
import Zimin.F42.BlockCatalogue.BlockOrder.P09
import Zimin.F42.BlockCatalogue.BlockOrder.P10
import Zimin.F42.BlockCatalogue.BlockOrder.P11
import Zimin.F42.BlockCatalogue.BlockOrder.P12
import Zimin.F42.BlockCatalogue.BlockOrder.P13
import Zimin.F42.LabelGraph.Numeric

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue
open Zimin.F42.LabelGraph BlockOrder

private theorem allRowsSpan : RowSpan blockRows ⟨0, 3502, 7, [0]⟩ ⟨3501, 7003, 7, [3501]⟩ := by
  have h01 : RowSpan (seg000000 ++ seg004096) ⟨0, 3502, 7, [0]⟩ ⟨390, 4644, 34, [390, 887, 1142, 1865, 2641, 3292]⟩ :=
    @RowSpan.append (seg000000) seg004096 ⟨0, 3502, 7, [0]⟩ ⟨193, 6878, 27, [193, 497, 1536, 2394, 2445, 3376]⟩ ⟨193, 6881, 26, [193, 560, 1537, 2395, 2467, 3379]⟩ ⟨390, 4644, 34, [390, 887, 1142, 1865, 2641, 3292]⟩ span00 span01 (by decide)
  have h02 : RowSpan (seg000000 ++ seg004096 ++ seg008192) ⟨0, 3502, 7, [0]⟩ ⟨662, 3878, 20, [376, 662, 1357, 1834, 2781, 3464]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096) seg008192 ⟨0, 3502, 7, [0]⟩ ⟨390, 4644, 34, [390, 887, 1142, 1865, 2641, 3292]⟩ ⟨390, 4707, 33, [390, 892, 1205, 1869, 2663, 3293]⟩ ⟨662, 3878, 20, [376, 662, 1357, 1834, 2781, 3464]⟩ h01 span02 (by decide)
  have h03 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288) ⟨0, 3502, 7, [0]⟩ ⟨942, 6132, 17, [109, 942, 1104, 2630]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192) seg012288 ⟨0, 3502, 7, [0]⟩ ⟨662, 3878, 20, [376, 662, 1357, 1834, 2781, 3464]⟩ ⟨662, 4164, 18, [376, 662, 1357, 1834, 2781, 3464]⟩ ⟨942, 6132, 17, [109, 942, 1104, 2630]⟩ h02 span03 (by decide)
  have h04 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384) ⟨0, 3502, 7, [0]⟩ ⟨1233, 4560, 21, [125, 1058, 1233, 2009, 3006, 3314]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288) seg016384 ⟨0, 3502, 7, [0]⟩ ⟨942, 6132, 17, [109, 942, 1104, 2630]⟩ ⟨943, 3765, 32, [263, 943, 1110, 1916, 2631, 3271]⟩ ⟨1233, 4560, 21, [125, 1058, 1233, 2009, 3006, 3314]⟩ h03 span04 (by decide)
  have h05 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480) ⟨0, 3502, 7, [0]⟩ ⟨1521, 5842, 14, [1521, 2340, 2819, 3434]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384) seg020480 ⟨0, 3502, 7, [0]⟩ ⟨1233, 4560, 21, [125, 1058, 1233, 2009, 3006, 3314]⟩ ⟨1233, 4565, 25, [126, 1063, 1233, 2009, 3011, 3336]⟩ ⟨1521, 5842, 14, [1521, 2340, 2819, 3434]⟩ h04 span05 (by decide)
  have h06 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576) ⟨0, 3502, 7, [0]⟩ ⟨1800, 5245, 29, [245, 567, 1743, 1800, 3058, 3249]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480) seg024576 ⟨0, 3502, 7, [0]⟩ ⟨1521, 5842, 14, [1521, 2340, 2819, 3434]⟩ ⟨1521, 6300, 27, [1521, 2340, 2798, 3433]⟩ ⟨1800, 5245, 29, [245, 567, 1743, 1800, 3058, 3249]⟩ h05 span06 (by decide)
  have h07 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672) ⟨0, 3502, 7, [0]⟩ ⟨2081, 6862, 18, [1645, 2081, 2888, 3360]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576) seg028672 ⟨0, 3502, 7, [0]⟩ ⟨1800, 5245, 29, [245, 567, 1743, 1800, 3058, 3249]⟩ ⟨1800, 5249, 32, [246, 567, 1747, 1800, 3062, 3261]⟩ ⟨2081, 6862, 18, [1645, 2081, 2888, 3360]⟩ h06 span07 (by decide)
  have h08 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768) ⟨0, 3502, 7, [0]⟩ ⟨2375, 6678, 26, [104, 923, 1530, 2375, 2801, 3176]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672) seg032768 ⟨0, 3502, 7, [0]⟩ ⟨2081, 6862, 18, [1645, 2081, 2888, 3360]⟩ ⟨2082, 5152, 17, [1650, 2082, 2950, 3349]⟩ ⟨2375, 6678, 26, [104, 923, 1530, 2375, 2801, 3176]⟩ h07 span08 (by decide)
  have h09 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864) ⟨0, 3502, 7, [0]⟩ ⟨2658, 3840, 21, [338, 1192, 2658, 3482]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768) seg036864 ⟨0, 3502, 7, [0]⟩ ⟨2375, 6678, 26, [104, 923, 1530, 2375, 2801, 3176]⟩ ⟨2375, 6679, 22, [108, 939, 1530, 2375, 2822, 3177]⟩ ⟨2658, 3840, 21, [338, 1192, 2658, 3482]⟩ h08 span09 (by decide)
  have h10 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864 ++ seg040960) ⟨0, 3502, 7, [0]⟩ ⟨2946, 6832, 23, [123, 1039, 1106, 1964, 2946, 3330]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864) seg040960 ⟨0, 3502, 7, [0]⟩ ⟨2658, 3840, 21, [338, 1192, 2658, 3482]⟩ ⟨2658, 4693, 15, [329, 1191, 2658, 3426]⟩ ⟨2946, 6832, 23, [123, 1039, 1106, 1964, 2946, 3330]⟩ h09 span10 (by decide)
  have h11 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864 ++ seg040960 ++ seg045056) ⟨0, 3502, 7, [0]⟩ ⟨3185, 5393, 33, [155, 1051, 1432, 1891, 2980, 3185]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864 ++ seg040960) seg045056 ⟨0, 3502, 7, [0]⟩ ⟨2946, 6832, 23, [123, 1039, 1106, 1964, 2946, 3330]⟩ ⟨2947, 3594, 37, [92, 1040, 1164, 1982, 2947, 3332]⟩ ⟨3185, 5393, 33, [155, 1051, 1432, 1891, 2980, 3185]⟩ h10 span11 (by decide)
  have h12 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864 ++ seg040960 ++ seg045056 ++ seg049152) ⟨0, 3502, 7, [0]⟩ ⟨3379, 6881, 13, [184, 557, 1471, 2206, 2464, 3379]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864 ++ seg040960 ++ seg045056) seg049152 ⟨0, 3502, 7, [0]⟩ ⟨3185, 5393, 33, [155, 1051, 1432, 1891, 2980, 3185]⟩ ⟨3185, 5398, 34, [156, 1073, 1436, 1896, 3043, 3185]⟩ ⟨3379, 6881, 13, [184, 557, 1471, 2206, 2464, 3379]⟩ h11 span12 (by decide)
  have h13 : RowSpan (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864 ++ seg040960 ++ seg045056 ++ seg049152 ++ seg053248) ⟨0, 3502, 7, [0]⟩ ⟨3501, 7003, 7, [3501]⟩ :=
    @RowSpan.append (seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864 ++ seg040960 ++ seg045056 ++ seg049152) seg053248 ⟨0, 3502, 7, [0]⟩ ⟨3379, 6881, 13, [184, 557, 1471, 2206, 2464, 3379]⟩ ⟨3379, 6881, 14, [187, 558, 1493, 2269, 2465, 3379]⟩ ⟨3501, 7003, 7, [3501]⟩ h12 span13 (by decide)
  exact h13

theorem rows_keys_strict : blockRows.Chain' RowLt ∧ ∀ r ∈ blockRows, r.labels.Chain' (· < ·) :=
  ⟨allRowsSpan.order, allRowsSpan.labels⟩

theorem rows_nonneg : ∀ r ∈ blockRows, (0 : Int) ≤ r.weight :=
  allRowsSpan.nonneg

end Zimin.F42.BlockCatalogue
