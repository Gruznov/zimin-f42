import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_25705`: parents 25705 … 25832

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 25705 25833` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_25705
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨33802, by decide⟩),
  (.live ⟨33803, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨33804, by decide⟩, .live ⟨33805, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨33806, by decide⟩),
  (.live ⟨33807, by decide⟩, .live ⟨33808, by decide⟩),
  (.live ⟨33809, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨33810, by decide⟩),
  (.live ⟨33811, by decide⟩, .live ⟨33812, by decide⟩),
  (.live ⟨33813, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨33814, by decide⟩, .live ⟨33815, by decide⟩),
  (.live ⟨33816, by decide⟩, .live ⟨33817, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨33818, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨33819, by decide⟩),
  (.live ⟨33820, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨33821, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨33822, by decide⟩),
  (.live ⟨33823, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨33824, by decide⟩, .live ⟨33825, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨33826, by decide⟩),
  (.live ⟨33827, by decide⟩, .live ⟨33828, by decide⟩),
  (.live ⟨33829, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨33830, by decide⟩),
  (.live ⟨33831, by decide⟩, .live ⟨33832, by decide⟩),
  (.live ⟨33833, by decide⟩, .live ⟨33834, by decide⟩),
  (.live ⟨33835, by decide⟩, .live ⟨33836, by decide⟩),
  (.live ⟨33837, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨33838, by decide⟩),
  (.live ⟨33839, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨33840, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false], .live ⟨33841, by decide⟩),
  (.live ⟨33842, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨33843, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,false], .live ⟨33844, by decide⟩),
  (.live ⟨33845, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨33846, by decide⟩),
  (.live ⟨33847, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨33848, by decide⟩, .live ⟨33849, by decide⟩),
  (.live ⟨33850, by decide⟩, .live ⟨33851, by decide⟩),
  (.live ⟨33852, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨33853, by decide⟩),
  (.live ⟨33854, by decide⟩, .live ⟨33855, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨33856, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨33857, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨33858, by decide⟩, .live ⟨33859, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨33860, by decide⟩),
  (.live ⟨33861, by decide⟩, .live ⟨33862, by decide⟩),
  (.live ⟨33863, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨33864, by decide⟩),
  (.live ⟨33865, by decide⟩, .live ⟨33866, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨33867, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨33868, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨33869, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨33870, by decide⟩),
  (.live ⟨33871, by decide⟩, .live ⟨33872, by decide⟩),
  (.live ⟨33873, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨33874, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨33875, by decide⟩, .live ⟨33876, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨33877, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨33878, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨33879, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨33880, by decide⟩),
  (.live ⟨33881, by decide⟩, .live ⟨33882, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨33883, by decide⟩),
  (.live ⟨33884, by decide⟩, .live ⟨33885, by decide⟩),
  (.live ⟨33886, by decide⟩, .live ⟨33887, by decide⟩),
  (.live ⟨33888, by decide⟩, .live ⟨33889, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,false], .live ⟨33890, by decide⟩),
  (.live ⟨33891, by decide⟩, .live ⟨33892, by decide⟩),
  (.live ⟨33893, by decide⟩, .live ⟨33894, by decide⟩),
  (.live ⟨33895, by decide⟩, .live ⟨33896, by decide⟩),
  (.live ⟨33897, by decide⟩, .live ⟨33898, by decide⟩),
  (.live ⟨33899, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,false], .live ⟨33900, by decide⟩),
  (.live ⟨33901, by decide⟩, .live ⟨33902, by decide⟩),
  (.live ⟨33903, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨33904, by decide⟩),
  (.live ⟨33905, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨33906, by decide⟩, .live ⟨33907, by decide⟩),
  (.live ⟨33908, by decide⟩, .live ⟨33909, by decide⟩),
  (.live ⟨33910, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,false], .live ⟨33911, by decide⟩),
  (.live ⟨33912, by decide⟩, .live ⟨33913, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨33914, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨33915, by decide⟩),
  (.live ⟨33916, by decide⟩, .live ⟨33917, by decide⟩),
  (.live ⟨33918, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨33919, by decide⟩, .live ⟨33920, by decide⟩),
  (.live ⟨33921, by decide⟩, .live ⟨33922, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨33923, by decide⟩),
  (.live ⟨33924, by decide⟩, .live ⟨33925, by decide⟩),
  (.live ⟨33926, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨33927, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨33928, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨33929, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨33930, by decide⟩),
  (.live ⟨33931, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨33932, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨33933, by decide⟩, .live ⟨33934, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨33935, by decide⟩),
  (.live ⟨33936, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨33937, by decide⟩, .live ⟨33938, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨33939, by decide⟩),
  (.live ⟨33940, by decide⟩, .live ⟨33941, by decide⟩),
  (.live ⟨33942, by decide⟩, .live ⟨33943, by decide⟩),
  (.live ⟨33944, by decide⟩, .live ⟨33945, by decide⟩),
  (.live ⟨33946, by decide⟩, .live ⟨33947, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false], .live ⟨33948, by decide⟩),
  (.live ⟨33949, by decide⟩, .live ⟨33950, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 25705) (.missing, .missing)
def part0 : List ℕ := [25705, 25706, 25707, 25708, 25709, 25710, 25711, 25712, 25713, 25714, 25715, 25716, 25717, 25718, 25719, 25720]
def part1 : List ℕ := [25721, 25722, 25723, 25724, 25725, 25726, 25727, 25728, 25729, 25730, 25731, 25732, 25733, 25734, 25735, 25736]
def part2 : List ℕ := [25737, 25738, 25739, 25740, 25741, 25742, 25743, 25744, 25745, 25746, 25747, 25748, 25749, 25750, 25751, 25752]
def part3 : List ℕ := [25753, 25754, 25755, 25756, 25757, 25758, 25759, 25760, 25761, 25762, 25763, 25764, 25765, 25766, 25767, 25768]
def part4 : List ℕ := [25769, 25770, 25771, 25772, 25773, 25774, 25775, 25776, 25777, 25778, 25779, 25780, 25781, 25782, 25783, 25784]
def part5 : List ℕ := [25785, 25786, 25787, 25788, 25789, 25790, 25791, 25792, 25793, 25794, 25795, 25796, 25797, 25798, 25799, 25800]
def part6 : List ℕ := [25801, 25802, 25803, 25804, 25805, 25806, 25807, 25808, 25809, 25810, 25811, 25812, 25813, 25814, 25815, 25816]
def part7 : List ℕ := [25817, 25818, 25819, 25820, 25821, 25822, 25823, 25824, 25825, 25826, 25827, 25828, 25829, 25830, 25831, 25832]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 25705 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 25705 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 25705 25833 := isem_of_all desc 37411 25705 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_25705
