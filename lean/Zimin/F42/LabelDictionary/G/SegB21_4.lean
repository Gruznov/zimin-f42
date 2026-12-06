import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B20_52435
import Zimin.F42.Z3Tree.Checks.B20_52499
import Zimin.F42.Z3Tree.Checks.B20_52563
import Zimin.F42.Z3Tree.Checks.B20_52627
import Zimin.F42.Z3Tree.Checks.B20_52691
import Zimin.F42.Z3Tree.Checks.B20_52755
import Zimin.F42.Z3Tree.Checks.B20_52819
import Zimin.F42.Z3Tree.Checks.B20_52883
import Zimin.F42.Z3Tree.Checks.B20_52947
import Zimin.F42.Z3Tree.Checks.B20_53011
import Zimin.F42.Z3Tree.Checks.B20_53075
import Zimin.F42.Z3Tree.Checks.B20_53139
import Zimin.F42.Z3Tree.Checks.B20_53203
import Zimin.F42.Z3Tree.Checks.B20_53267
import Zimin.F42.Z3Tree.Checks.B20_53331
import Zimin.F42.Z3Tree.Checks.B20_53395
import Zimin.F42.Z3Tree.Checks.B20_53459
import Zimin.F42.Z3Tree.Checks.B20_53523
import Zimin.F42.Z3Tree.Checks.B20_53587
import Zimin.F42.Z3Tree.Checks.B20_53651
import Zimin.F42.Z3Tree.Checks.B20_53715
import Zimin.F42.Z3Tree.Checks.B20_53779
import Zimin.F42.Z3Tree.Checks.B20_53843
import Zimin.F42.Z3Tree.Checks.B20_53907

/-!
# Boundary and dictionary — G.SegB21_4: the check (C) and the pairs of the group SegB21_4

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 52435 … 53970, 1656 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB21_4
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B20_52435 : (List.range' 52435 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52435.desc k)) = true := by decide +kernel
theorem cuts_B20_52499 : (List.range' 52499 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52499.desc k)) = true := by decide +kernel
theorem cuts_B20_52563 : (List.range' 52563 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52563.desc k)) = true := by decide +kernel
theorem cuts_B20_52627 : (List.range' 52627 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52627.desc k)) = true := by decide +kernel
theorem cuts_B20_52691 : (List.range' 52691 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52691.desc k)) = true := by decide +kernel
theorem cuts_B20_52755 : (List.range' 52755 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52755.desc k)) = true := by decide +kernel
theorem cuts_B20_52819 : (List.range' 52819 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52819.desc k)) = true := by decide +kernel
theorem cuts_B20_52883 : (List.range' 52883 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52883.desc k)) = true := by decide +kernel
theorem cuts_B20_52947 : (List.range' 52947 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52947.desc k)) = true := by decide +kernel
theorem cuts_B20_53011 : (List.range' 53011 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53011.desc k)) = true := by decide +kernel
theorem cuts_B20_53075 : (List.range' 53075 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53075.desc k)) = true := by decide +kernel
theorem cuts_B20_53139 : (List.range' 53139 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53139.desc k)) = true := by decide +kernel
theorem cuts_B20_53203 : (List.range' 53203 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53203.desc k)) = true := by decide +kernel
theorem cuts_B20_53267 : (List.range' 53267 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53267.desc k)) = true := by decide +kernel
theorem cuts_B20_53331 : (List.range' 53331 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53331.desc k)) = true := by decide +kernel
theorem cuts_B20_53395 : (List.range' 53395 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53395.desc k)) = true := by decide +kernel
theorem cuts_B20_53459 : (List.range' 53459 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53459.desc k)) = true := by decide +kernel
theorem cuts_B20_53523 : (List.range' 53523 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53523.desc k)) = true := by decide +kernel
theorem cuts_B20_53587 : (List.range' 53587 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53587.desc k)) = true := by decide +kernel
theorem cuts_B20_53651 : (List.range' 53651 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53651.desc k)) = true := by decide +kernel
theorem cuts_B20_53715 : (List.range' 53715 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53715.desc k)) = true := by decide +kernel
theorem cuts_B20_53779 : (List.range' 53779 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53779.desc k)) = true := by decide +kernel
theorem cuts_B20_53843 : (List.range' 53843 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53843.desc k)) = true := by decide +kernel
theorem cuts_B20_53907 : (List.range' 53907 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53907.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B20_52435.desc 52435 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52499.desc 52499 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52563.desc 52563 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52627.desc 52627 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52691.desc 52691 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52755.desc 52755 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52819.desc 52819 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52883.desc 52883 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52947.desc 52947 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53011.desc 53011 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53075.desc 53075 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53139.desc 53139 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53203.desc 53203 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53267.desc 53267 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53331.desc 53331 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53395.desc 53395 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53459.desc 53459 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53523.desc 53523 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53587.desc 53587 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53651.desc 53651 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53715.desc 53715 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53779.desc 53779 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53843.desc 53843 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_53907.desc 53907 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 52435 53971 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52435.desc 62275 52435 64 Z3Tree.Checks.B20_52435.chunk_checked hfree) (csem_of_cuts cuts_B20_52435))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52499.desc 62275 52499 64 Z3Tree.Checks.B20_52499.chunk_checked hfree) (csem_of_cuts cuts_B20_52499))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52563.desc 62275 52563 64 Z3Tree.Checks.B20_52563.chunk_checked hfree) (csem_of_cuts cuts_B20_52563))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52627.desc 62275 52627 64 Z3Tree.Checks.B20_52627.chunk_checked hfree) (csem_of_cuts cuts_B20_52627))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52691.desc 62275 52691 64 Z3Tree.Checks.B20_52691.chunk_checked hfree) (csem_of_cuts cuts_B20_52691))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52755.desc 62275 52755 64 Z3Tree.Checks.B20_52755.chunk_checked hfree) (csem_of_cuts cuts_B20_52755))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52819.desc 62275 52819 64 Z3Tree.Checks.B20_52819.chunk_checked hfree) (csem_of_cuts cuts_B20_52819))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52883.desc 62275 52883 64 Z3Tree.Checks.B20_52883.chunk_checked hfree) (csem_of_cuts cuts_B20_52883))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52947.desc 62275 52947 64 Z3Tree.Checks.B20_52947.chunk_checked hfree) (csem_of_cuts cuts_B20_52947))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53011.desc 62275 53011 64 Z3Tree.Checks.B20_53011.chunk_checked hfree) (csem_of_cuts cuts_B20_53011))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53075.desc 62275 53075 64 Z3Tree.Checks.B20_53075.chunk_checked hfree) (csem_of_cuts cuts_B20_53075))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53139.desc 62275 53139 64 Z3Tree.Checks.B20_53139.chunk_checked hfree) (csem_of_cuts cuts_B20_53139))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53203.desc 62275 53203 64 Z3Tree.Checks.B20_53203.chunk_checked hfree) (csem_of_cuts cuts_B20_53203))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53267.desc 62275 53267 64 Z3Tree.Checks.B20_53267.chunk_checked hfree) (csem_of_cuts cuts_B20_53267))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53331.desc 62275 53331 64 Z3Tree.Checks.B20_53331.chunk_checked hfree) (csem_of_cuts cuts_B20_53331))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53395.desc 62275 53395 64 Z3Tree.Checks.B20_53395.chunk_checked hfree) (csem_of_cuts cuts_B20_53395))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53459.desc 62275 53459 64 Z3Tree.Checks.B20_53459.chunk_checked hfree) (csem_of_cuts cuts_B20_53459))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53523.desc 62275 53523 64 Z3Tree.Checks.B20_53523.chunk_checked hfree) (csem_of_cuts cuts_B20_53523))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53587.desc 62275 53587 64 Z3Tree.Checks.B20_53587.chunk_checked hfree) (csem_of_cuts cuts_B20_53587))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53651.desc 62275 53651 64 Z3Tree.Checks.B20_53651.chunk_checked hfree) (csem_of_cuts cuts_B20_53651))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53715.desc 62275 53715 64 Z3Tree.Checks.B20_53715.chunk_checked hfree) (csem_of_cuts cuts_B20_53715))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53779.desc 62275 53779 64 Z3Tree.Checks.B20_53779.chunk_checked hfree) (csem_of_cuts cuts_B20_53779))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53843.desc 62275 53843 64 Z3Tree.Checks.B20_53843.chunk_checked hfree) (csem_of_cuts cuts_B20_53843))
    (bsem_mk (psem_of_all Z3Tree.Checks.B20_53907.desc 62275 53907 64 Z3Tree.Checks.B20_53907.chunk_checked hfree) (csem_of_cuts cuts_B20_53907))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB21_4
