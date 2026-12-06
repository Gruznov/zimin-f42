import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_08239`: parents 8239 … 8366

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 8239 8367` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_08239
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,false], .live ⟨12350, by decide⟩),
  (.live ⟨12351, by decide⟩, .live ⟨12352, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12353, by decide⟩),
  (.live ⟨12354, by decide⟩, .live ⟨12355, by decide⟩),
  (.live ⟨12356, by decide⟩, .live ⟨12357, by decide⟩),
  (.live ⟨12358, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨12359, by decide⟩, .live ⟨12360, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨12361, by decide⟩),
  (.live ⟨12362, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨12363, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨12364, by decide⟩, .live ⟨12365, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨12366, by decide⟩),
  (.live ⟨12367, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨12368, by decide⟩),
  (.live ⟨12369, by decide⟩, .live ⟨12370, by decide⟩),
  (.live ⟨12371, by decide⟩, .live ⟨12372, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨12373, by decide⟩, .live ⟨12374, by decide⟩),
  (.live ⟨12375, by decide⟩, .live ⟨12376, by decide⟩),
  (.live ⟨12377, by decide⟩, .live ⟨12378, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.live ⟨12379, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨12380, by decide⟩, .live ⟨12381, by decide⟩),
  (.live ⟨12382, by decide⟩, .live ⟨12383, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12384, by decide⟩),
  (.live ⟨12385, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨12386, by decide⟩, .live ⟨12387, by decide⟩),
  (.live ⟨12388, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨12389, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨12390, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨12391, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨12392, by decide⟩),
  (.live ⟨12393, by decide⟩, .live ⟨12394, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨12395, by decide⟩),
  (.live ⟨12396, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨12397, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨12398, by decide⟩, .live ⟨12399, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨12400, by decide⟩),
  (.live ⟨12401, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨12402, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨12403, by decide⟩),
  (.live ⟨12404, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨12405, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨12406, by decide⟩, .live ⟨12407, by decide⟩),
  (.live ⟨12408, by decide⟩, .live ⟨12409, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨12410, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨12411, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨12412, by decide⟩, .live ⟨12413, by decide⟩),
  (.live ⟨12414, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨12415, by decide⟩),
  (.live ⟨12416, by decide⟩, .live ⟨12417, by decide⟩),
  (.live ⟨12418, by decide⟩, .live ⟨12419, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12420, by decide⟩),
  (.live ⟨12421, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨12422, by decide⟩, .live ⟨12423, by decide⟩),
  (.live ⟨12424, by decide⟩, .live ⟨12425, by decide⟩),
  (.live ⟨12426, by decide⟩, .live ⟨12427, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨12428, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨12429, by decide⟩, .live ⟨12430, by decide⟩),
  (.live ⟨12431, by decide⟩, .live ⟨12432, by decide⟩),
  (.live ⟨12433, by decide⟩, .live ⟨12434, by decide⟩),
  (.live ⟨12435, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨12436, by decide⟩),
  (.live ⟨12437, by decide⟩, .live ⟨12438, by decide⟩),
  (.live ⟨12439, by decide⟩, .live ⟨12440, by decide⟩),
  (.live ⟨12441, by decide⟩, .live ⟨12442, by decide⟩),
  (.live ⟨12443, by decide⟩, .live ⟨12444, by decide⟩),
  (.live ⟨12445, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨12446, by decide⟩),
  (.live ⟨12447, by decide⟩, .live ⟨12448, by decide⟩),
  (.live ⟨12449, by decide⟩, .live ⟨12450, by decide⟩),
  (.live ⟨12451, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨12452, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨12453, by decide⟩),
  (.live ⟨12454, by decide⟩, .live ⟨12455, by decide⟩),
  (.live ⟨12456, by decide⟩, .live ⟨12457, by decide⟩),
  (.live ⟨12458, by decide⟩, .live ⟨12459, by decide⟩),
  (.live ⟨12460, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨12461, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨12462, by decide⟩),
  (.live ⟨12463, by decide⟩, .live ⟨12464, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨12465, by decide⟩),
  (.live ⟨12466, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨12467, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨12468, by decide⟩),
  (.live ⟨12469, by decide⟩, .live ⟨12470, by decide⟩),
  (.live ⟨12471, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨12472, by decide⟩),
  (.live ⟨12473, by decide⟩, .live ⟨12474, by decide⟩),
  (.live ⟨12475, by decide⟩, .live ⟨12476, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨12477, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨12478, by decide⟩),
  (.live ⟨12479, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨12480, by decide⟩, .live ⟨12481, by decide⟩),
  (.live ⟨12482, by decide⟩, .live ⟨12483, by decide⟩),
  (.live ⟨12484, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.live ⟨12485, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨12486, by decide⟩),
  (.live ⟨12487, by decide⟩, .live ⟨12488, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12489, by decide⟩),
  (.live ⟨12490, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨12491, by decide⟩, .live ⟨12492, by decide⟩),
  (.live ⟨12493, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨12494, by decide⟩, .live ⟨12495, by decide⟩),
  (.live ⟨12496, by decide⟩, .live ⟨12497, by decide⟩),
  (.live ⟨12498, by decide⟩, .live ⟨12499, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨12500, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨12501, by decide⟩, .live ⟨12502, by decide⟩),
  (.live ⟨12503, by decide⟩, .live ⟨12504, by decide⟩),
  (.live ⟨12505, by decide⟩, .live ⟨12506, by decide⟩),
  (.live ⟨12507, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨12508, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨12509, by decide⟩, .live ⟨12510, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨12511, by decide⟩),
  (.live ⟨12512, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨12513, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨12514, by decide⟩),
  (.live ⟨12515, by decide⟩, .live ⟨12516, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12517, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 8239 < data.size then data[k - 8239]'h else (.missing, .missing)
def part0 : List ℕ := [8239, 8240, 8241, 8242, 8243, 8244, 8245, 8246, 8247, 8248, 8249, 8250, 8251, 8252, 8253, 8254]
def part1 : List ℕ := [8255, 8256, 8257, 8258, 8259, 8260, 8261, 8262, 8263, 8264, 8265, 8266, 8267, 8268, 8269, 8270]
def part2 : List ℕ := [8271, 8272, 8273, 8274, 8275, 8276, 8277, 8278, 8279, 8280, 8281, 8282, 8283, 8284, 8285, 8286]
def part3 : List ℕ := [8287, 8288, 8289, 8290, 8291, 8292, 8293, 8294, 8295, 8296, 8297, 8298, 8299, 8300, 8301, 8302]
def part4 : List ℕ := [8303, 8304, 8305, 8306, 8307, 8308, 8309, 8310, 8311, 8312, 8313, 8314, 8315, 8316, 8317, 8318]
def part5 : List ℕ := [8319, 8320, 8321, 8322, 8323, 8324, 8325, 8326, 8327, 8328, 8329, 8330, 8331, 8332, 8333, 8334]
def part6 : List ℕ := [8335, 8336, 8337, 8338, 8339, 8340, 8341, 8342, 8343, 8344, 8345, 8346, 8347, 8348, 8349, 8350]
def part7 : List ℕ := [8351, 8352, 8353, 8354, 8355, 8356, 8357, 8358, 8359, 8360, 8361, 8362, 8363, 8364, 8365, 8366]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 8239 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 8239 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 8239 8367 := isem_of_all desc 15115 8239 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_08239
