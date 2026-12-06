import Zimin.F42.BlockCatalogue.UpperBlocks.B0526_0548.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0526_0548
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk10240 {r : LabelGraph.Row} (h : r ∈ r010240) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk10368 {r : LabelGraph.Row} (h : r ∈ r010368) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk10496 {r : LabelGraph.Row} (h : r ∈ r010496) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk10624 {r : LabelGraph.Row} (h : r ∈ r010624) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk45056 {r : LabelGraph.Row} (h : r ∈ r045056) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk45184 {r : LabelGraph.Row} (h : r ∈ r045184) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk45312 {r : LabelGraph.Row} (h : r ∈ r045312) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk45440 {r : LabelGraph.Row} (h : r ∈ r045440) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src526 : rows526 = (r010240.drop 115).take 12 := by decide +kernel
theorem actual526 (r : LabelGraph.Row) (hr : r ∈ rows526) : r ∈ blockRows := by
  rw [src526] at hr
  exact chunk10240 (mem_slice rfl hr)

private theorem src527 : rows527 = (r010240.drop 127).take 1 ++ (r010368.drop 0).take 10 := by decide +kernel
theorem actual527 (r : LabelGraph.Row) (hr : r ∈ rows527) : r ∈ blockRows := by
  rw [src527] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk10240 (mem_slice rfl h)) (fun h => chunk10368 (mem_slice rfl h))

private theorem src528 : rows528 = (r010368.drop 10).take 15 := by decide +kernel
theorem actual528 (r : LabelGraph.Row) (hr : r ∈ rows528) : r ∈ blockRows := by
  rw [src528] at hr
  exact chunk10368 (mem_slice rfl hr)

private theorem src529 : rows529 = (r010368.drop 25).take 15 := by decide +kernel
theorem actual529 (r : LabelGraph.Row) (hr : r ∈ rows529) : r ∈ blockRows := by
  rw [src529] at hr
  exact chunk10368 (mem_slice rfl hr)

private theorem src530 : rows530 = (r010368.drop 40).take 11 := by decide +kernel
theorem actual530 (r : LabelGraph.Row) (hr : r ∈ rows530) : r ∈ blockRows := by
  rw [src530] at hr
  exact chunk10368 (mem_slice rfl hr)

private theorem src531 : rows531 = (r010368.drop 51).take 15 := by decide +kernel
theorem actual531 (r : LabelGraph.Row) (hr : r ∈ rows531) : r ∈ blockRows := by
  rw [src531] at hr
  exact chunk10368 (mem_slice rfl hr)

private theorem src532 : rows532 = (r010368.drop 66).take 18 := by decide +kernel
theorem actual532 (r : LabelGraph.Row) (hr : r ∈ rows532) : r ∈ blockRows := by
  rw [src532] at hr
  exact chunk10368 (mem_slice rfl hr)

private theorem src533 : rows533 = (r010368.drop 84).take 12 := by decide +kernel
theorem actual533 (r : LabelGraph.Row) (hr : r ∈ rows533) : r ∈ blockRows := by
  rw [src533] at hr
  exact chunk10368 (mem_slice rfl hr)

private theorem src534 : rows534 = (r010368.drop 96).take 15 := by decide +kernel
theorem actual534 (r : LabelGraph.Row) (hr : r ∈ rows534) : r ∈ blockRows := by
  rw [src534] at hr
  exact chunk10368 (mem_slice rfl hr)

private theorem src535 : rows535 = (r010368.drop 111).take 17 ++ (r010496.drop 0).take 1 := by decide +kernel
theorem actual535 (r : LabelGraph.Row) (hr : r ∈ rows535) : r ∈ blockRows := by
  rw [src535] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk10368 (mem_slice rfl h)) (fun h => chunk10496 (mem_slice rfl h))

private theorem src536 : rows536 = (r010496.drop 1).take 12 := by decide +kernel
theorem actual536 (r : LabelGraph.Row) (hr : r ∈ rows536) : r ∈ blockRows := by
  rw [src536] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src537 : rows537 = (r010496.drop 13).take 11 := by decide +kernel
theorem actual537 (r : LabelGraph.Row) (hr : r ∈ rows537) : r ∈ blockRows := by
  rw [src537] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src538 : rows538 = (r010496.drop 24).take 15 := by decide +kernel
theorem actual538 (r : LabelGraph.Row) (hr : r ∈ rows538) : r ∈ blockRows := by
  rw [src538] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src539 : rows539 = (r010496.drop 39).take 15 := by decide +kernel
theorem actual539 (r : LabelGraph.Row) (hr : r ∈ rows539) : r ∈ blockRows := by
  rw [src539] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src540 : rows540 = (r010496.drop 54).take 11 := by decide +kernel
theorem actual540 (r : LabelGraph.Row) (hr : r ∈ rows540) : r ∈ blockRows := by
  rw [src540] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src541 : rows541 = (r010496.drop 65).take 15 := by decide +kernel
theorem actual541 (r : LabelGraph.Row) (hr : r ∈ rows541) : r ∈ blockRows := by
  rw [src541] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src542 : rows542 = (r010496.drop 80).take 18 := by decide +kernel
theorem actual542 (r : LabelGraph.Row) (hr : r ∈ rows542) : r ∈ blockRows := by
  rw [src542] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src543 : rows543 = (r010496.drop 98).take 12 := by decide +kernel
theorem actual543 (r : LabelGraph.Row) (hr : r ∈ rows543) : r ∈ blockRows := by
  rw [src543] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src544 : rows544 = (r010496.drop 110).take 15 := by decide +kernel
theorem actual544 (r : LabelGraph.Row) (hr : r ∈ rows544) : r ∈ blockRows := by
  rw [src544] at hr
  exact chunk10496 (mem_slice rfl hr)

private theorem src545 : rows545 = (r010496.drop 125).take 3 ++ (r010624.drop 0).take 15 := by decide +kernel
theorem actual545 (r : LabelGraph.Row) (hr : r ∈ rows545) : r ∈ blockRows := by
  rw [src545] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk10496 (mem_slice rfl h)) (fun h => chunk10624 (mem_slice rfl h))

private theorem src546 : rows546 = (r010624.drop 15).take 12 := by decide +kernel
theorem actual546 (r : LabelGraph.Row) (hr : r ∈ rows546) : r ∈ blockRows := by
  rw [src546] at hr
  exact chunk10624 (mem_slice rfl hr)

private theorem src547 : rows547 = (r010624.drop 27).take 11 := by decide +kernel
theorem actual547 (r : LabelGraph.Row) (hr : r ∈ rows547) : r ∈ blockRows := by
  rw [src547] at hr
  exact chunk10624 (mem_slice rfl hr)

private theorem src2954 : rows2954 = (r045056.drop 96).take 11 := by decide +kernel
theorem actual2954 (r : LabelGraph.Row) (hr : r ∈ rows2954) : r ∈ blockRows := by
  rw [src2954] at hr
  exact chunk45056 (mem_slice rfl hr)

private theorem src2955 : rows2955 = (r045056.drop 107).take 12 := by decide +kernel
theorem actual2955 (r : LabelGraph.Row) (hr : r ∈ rows2955) : r ∈ blockRows := by
  rw [src2955] at hr
  exact chunk45056 (mem_slice rfl hr)

private theorem src2956 : rows2956 = (r045056.drop 119).take 9 ++ (r045184.drop 0).take 9 := by decide +kernel
theorem actual2956 (r : LabelGraph.Row) (hr : r ∈ rows2956) : r ∈ blockRows := by
  rw [src2956] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk45056 (mem_slice rfl h)) (fun h => chunk45184 (mem_slice rfl h))

private theorem src2957 : rows2957 = (r045184.drop 9).take 15 := by decide +kernel
theorem actual2957 (r : LabelGraph.Row) (hr : r ∈ rows2957) : r ∈ blockRows := by
  rw [src2957] at hr
  exact chunk45184 (mem_slice rfl hr)

private theorem src2958 : rows2958 = (r045184.drop 24).take 12 := by decide +kernel
theorem actual2958 (r : LabelGraph.Row) (hr : r ∈ rows2958) : r ∈ blockRows := by
  rw [src2958] at hr
  exact chunk45184 (mem_slice rfl hr)

private theorem src2959 : rows2959 = (r045184.drop 36).take 18 := by decide +kernel
theorem actual2959 (r : LabelGraph.Row) (hr : r ∈ rows2959) : r ∈ blockRows := by
  rw [src2959] at hr
  exact chunk45184 (mem_slice rfl hr)

private theorem src2960 : rows2960 = (r045184.drop 54).take 15 := by decide +kernel
theorem actual2960 (r : LabelGraph.Row) (hr : r ∈ rows2960) : r ∈ blockRows := by
  rw [src2960] at hr
  exact chunk45184 (mem_slice rfl hr)

private theorem src2961 : rows2961 = (r045184.drop 69).take 11 := by decide +kernel
theorem actual2961 (r : LabelGraph.Row) (hr : r ∈ rows2961) : r ∈ blockRows := by
  rw [src2961] at hr
  exact chunk45184 (mem_slice rfl hr)

private theorem src2962 : rows2962 = (r045184.drop 80).take 15 := by decide +kernel
theorem actual2962 (r : LabelGraph.Row) (hr : r ∈ rows2962) : r ∈ blockRows := by
  rw [src2962] at hr
  exact chunk45184 (mem_slice rfl hr)

private theorem src2963 : rows2963 = (r045184.drop 95).take 15 := by decide +kernel
theorem actual2963 (r : LabelGraph.Row) (hr : r ∈ rows2963) : r ∈ blockRows := by
  rw [src2963] at hr
  exact chunk45184 (mem_slice rfl hr)

private theorem src2964 : rows2964 = (r045184.drop 110).take 11 := by decide +kernel
theorem actual2964 (r : LabelGraph.Row) (hr : r ∈ rows2964) : r ∈ blockRows := by
  rw [src2964] at hr
  exact chunk45184 (mem_slice rfl hr)

private theorem src2965 : rows2965 = (r045184.drop 121).take 7 ++ (r045312.drop 0).take 5 := by decide +kernel
theorem actual2965 (r : LabelGraph.Row) (hr : r ∈ rows2965) : r ∈ blockRows := by
  rw [src2965] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk45184 (mem_slice rfl h)) (fun h => chunk45312 (mem_slice rfl h))

private theorem src2966 : rows2966 = (r045312.drop 5).take 18 := by decide +kernel
theorem actual2966 (r : LabelGraph.Row) (hr : r ∈ rows2966) : r ∈ blockRows := by
  rw [src2966] at hr
  exact chunk45312 (mem_slice rfl hr)

private theorem src2967 : rows2967 = (r045312.drop 23).take 15 := by decide +kernel
theorem actual2967 (r : LabelGraph.Row) (hr : r ∈ rows2967) : r ∈ blockRows := by
  rw [src2967] at hr
  exact chunk45312 (mem_slice rfl hr)

private theorem src2968 : rows2968 = (r045312.drop 38).take 12 := by decide +kernel
theorem actual2968 (r : LabelGraph.Row) (hr : r ∈ rows2968) : r ∈ blockRows := by
  rw [src2968] at hr
  exact chunk45312 (mem_slice rfl hr)

private theorem src2969 : rows2969 = (r045312.drop 50).take 18 := by decide +kernel
theorem actual2969 (r : LabelGraph.Row) (hr : r ∈ rows2969) : r ∈ blockRows := by
  rw [src2969] at hr
  exact chunk45312 (mem_slice rfl hr)

private theorem src2970 : rows2970 = (r045312.drop 68).take 15 := by decide +kernel
theorem actual2970 (r : LabelGraph.Row) (hr : r ∈ rows2970) : r ∈ blockRows := by
  rw [src2970] at hr
  exact chunk45312 (mem_slice rfl hr)

private theorem src2971 : rows2971 = (r045312.drop 83).take 11 := by decide +kernel
theorem actual2971 (r : LabelGraph.Row) (hr : r ∈ rows2971) : r ∈ blockRows := by
  rw [src2971] at hr
  exact chunk45312 (mem_slice rfl hr)

private theorem src2972 : rows2972 = (r045312.drop 94).take 15 := by decide +kernel
theorem actual2972 (r : LabelGraph.Row) (hr : r ∈ rows2972) : r ∈ blockRows := by
  rw [src2972] at hr
  exact chunk45312 (mem_slice rfl hr)

private theorem src2973 : rows2973 = (r045312.drop 109).take 15 := by decide +kernel
theorem actual2973 (r : LabelGraph.Row) (hr : r ∈ rows2973) : r ∈ blockRows := by
  rw [src2973] at hr
  exact chunk45312 (mem_slice rfl hr)

private theorem src2974 : rows2974 = (r045312.drop 124).take 4 ++ (r045440.drop 0).take 7 := by decide +kernel
theorem actual2974 (r : LabelGraph.Row) (hr : r ∈ rows2974) : r ∈ blockRows := by
  rw [src2974] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk45312 (mem_slice rfl h)) (fun h => chunk45440 (mem_slice rfl h))

private theorem src2975 : rows2975 = (r045440.drop 7).take 12 := by decide +kernel
theorem actual2975 (r : LabelGraph.Row) (hr : r ∈ rows2975) : r ∈ blockRows := by
  rw [src2975] at hr
  exact chunk45440 (mem_slice rfl hr)

theorem refl526 : ∀ r ∈ rows526, ∃ q ∈ rows2975, MirrorRow r q :=
  reflectRow_reached rows526 rows2975 (by decide +kernel)

theorem refl527 : ∀ r ∈ rows527, ∃ q ∈ rows2974, MirrorRow r q :=
  reflectRow_reached rows527 rows2974 (by decide +kernel)

theorem refl528 : ∀ r ∈ rows528, ∃ q ∈ rows2973, MirrorRow r q :=
  reflectRow_reached rows528 rows2973 (by decide +kernel)

theorem refl529 : ∀ r ∈ rows529, ∃ q ∈ rows2972, MirrorRow r q :=
  reflectRow_reached rows529 rows2972 (by decide +kernel)

theorem refl530 : ∀ r ∈ rows530, ∃ q ∈ rows2971, MirrorRow r q :=
  reflectRow_reached rows530 rows2971 (by decide +kernel)

theorem refl531 : ∀ r ∈ rows531, ∃ q ∈ rows2970, MirrorRow r q :=
  reflectRow_reached rows531 rows2970 (by decide +kernel)

theorem refl532 : ∀ r ∈ rows532, ∃ q ∈ rows2969, MirrorRow r q :=
  reflectRow_reached rows532 rows2969 (by decide +kernel)

theorem refl533 : ∀ r ∈ rows533, ∃ q ∈ rows2968, MirrorRow r q :=
  reflectRow_reached rows533 rows2968 (by decide +kernel)

theorem refl534 : ∀ r ∈ rows534, ∃ q ∈ rows2967, MirrorRow r q :=
  reflectRow_reached rows534 rows2967 (by decide +kernel)

theorem refl535 : ∀ r ∈ rows535, ∃ q ∈ rows2966, MirrorRow r q :=
  reflectRow_reached rows535 rows2966 (by decide +kernel)

theorem refl536 : ∀ r ∈ rows536, ∃ q ∈ rows2965, MirrorRow r q :=
  reflectRow_reached rows536 rows2965 (by decide +kernel)

theorem refl537 : ∀ r ∈ rows537, ∃ q ∈ rows2964, MirrorRow r q :=
  reflectRow_reached rows537 rows2964 (by decide +kernel)

theorem refl538 : ∀ r ∈ rows538, ∃ q ∈ rows2963, MirrorRow r q :=
  reflectRow_reached rows538 rows2963 (by decide +kernel)

theorem refl539 : ∀ r ∈ rows539, ∃ q ∈ rows2962, MirrorRow r q :=
  reflectRow_reached rows539 rows2962 (by decide +kernel)

theorem refl540 : ∀ r ∈ rows540, ∃ q ∈ rows2961, MirrorRow r q :=
  reflectRow_reached rows540 rows2961 (by decide +kernel)

theorem refl541 : ∀ r ∈ rows541, ∃ q ∈ rows2960, MirrorRow r q :=
  reflectRow_reached rows541 rows2960 (by decide +kernel)

theorem refl542 : ∀ r ∈ rows542, ∃ q ∈ rows2959, MirrorRow r q :=
  reflectRow_reached rows542 rows2959 (by decide +kernel)

theorem refl543 : ∀ r ∈ rows543, ∃ q ∈ rows2958, MirrorRow r q :=
  reflectRow_reached rows543 rows2958 (by decide +kernel)

theorem refl544 : ∀ r ∈ rows544, ∃ q ∈ rows2957, MirrorRow r q :=
  reflectRow_reached rows544 rows2957 (by decide +kernel)

theorem refl545 : ∀ r ∈ rows545, ∃ q ∈ rows2956, MirrorRow r q :=
  reflectRow_reached rows545 rows2956 (by decide +kernel)

theorem refl546 : ∀ r ∈ rows546, ∃ q ∈ rows2955, MirrorRow r q :=
  reflectRow_reached rows546 rows2955 (by decide +kernel)

theorem refl547 : ∀ r ∈ rows547, ∃ q ∈ rows2954, MirrorRow r q :=
  reflectRow_reached rows547 rows2954 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair526 : RangePair 526 527 :=
  onePair 526 (pair_covered ret_all_complete scope ranks526 linked (by decide +kernel) 526 22 (by decide)
    rows526 rows2975 actual526 actual2975 refl526 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check526))

private theorem pair527 : RangePair 527 528 :=
  onePair 527 (pair_covered ret_all_complete scope ranks527 linked (by decide +kernel) 527 22 (by decide)
    rows527 rows2974 actual527 actual2974 refl527 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check527))

private theorem pair528 : RangePair 528 529 :=
  onePair 528 (pair_covered ret_all_complete scope ranks528 linked (by decide +kernel) 528 22 (by decide)
    rows528 rows2973 actual528 actual2973 refl528 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check528))

private theorem pair529 : RangePair 529 530 :=
  onePair 529 (pair_covered ret_all_complete scope ranks529 linked (by decide +kernel) 529 22 (by decide)
    rows529 rows2972 actual529 actual2972 refl529 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check529))

private theorem pair530 : RangePair 530 531 :=
  onePair 530 (pair_covered ret_all_complete scope ranks530 linked (by decide +kernel) 530 22 (by decide)
    rows530 rows2971 actual530 actual2971 refl530 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check530))

private theorem pair531 : RangePair 531 532 :=
  onePair 531 (pair_covered ret_all_complete scope ranks531 linked (by decide +kernel) 531 22 (by decide)
    rows531 rows2970 actual531 actual2970 refl531 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check531))

private theorem pair532 : RangePair 532 533 :=
  onePair 532 (pair_covered ret_all_complete scope ranks532 linked (by decide +kernel) 532 22 (by decide)
    rows532 rows2969 actual532 actual2969 refl532 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check532))

private theorem pair533 : RangePair 533 534 :=
  onePair 533 (pair_covered ret_all_complete scope ranks533 linked (by decide +kernel) 533 22 (by decide)
    rows533 rows2968 actual533 actual2968 refl533 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check533))

private theorem pair534 : RangePair 534 535 :=
  onePair 534 (pair_covered ret_all_complete scope ranks534 linked (by decide +kernel) 534 22 (by decide)
    rows534 rows2967 actual534 actual2967 refl534 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check534))

private theorem pair535 : RangePair 535 536 :=
  onePair 535 (pair_covered ret_all_complete scope ranks535 linked (by decide +kernel) 535 22 (by decide)
    rows535 rows2966 actual535 actual2966 refl535 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check535))

private theorem pair536 : RangePair 536 537 :=
  onePair 536 (pair_covered ret_all_complete scope ranks536 linked (by decide +kernel) 536 22 (by decide)
    rows536 rows2965 actual536 actual2965 refl536 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check536))

private theorem pair537 : RangePair 537 538 :=
  onePair 537 (pair_covered ret_all_complete scope ranks537 linked (by decide +kernel) 537 22 (by decide)
    rows537 rows2964 actual537 actual2964 refl537 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check537))

private theorem pair538 : RangePair 538 539 :=
  onePair 538 (pair_covered ret_all_complete scope ranks538 linked (by decide +kernel) 538 22 (by decide)
    rows538 rows2963 actual538 actual2963 refl538 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check538))

private theorem pair539 : RangePair 539 540 :=
  onePair 539 (pair_covered ret_all_complete scope ranks539 linked (by decide +kernel) 539 22 (by decide)
    rows539 rows2962 actual539 actual2962 refl539 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check539))

private theorem pair540 : RangePair 540 541 :=
  onePair 540 (pair_covered ret_all_complete scope ranks540 linked (by decide +kernel) 540 22 (by decide)
    rows540 rows2961 actual540 actual2961 refl540 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check540))

private theorem pair541 : RangePair 541 542 :=
  onePair 541 (pair_covered ret_all_complete scope ranks541 linked (by decide +kernel) 541 22 (by decide)
    rows541 rows2960 actual541 actual2960 refl541 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check541))

private theorem pair542 : RangePair 542 543 :=
  onePair 542 (pair_covered ret_all_complete scope ranks542 linked (by decide +kernel) 542 22 (by decide)
    rows542 rows2959 actual542 actual2959 refl542 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check542))

private theorem pair543 : RangePair 543 544 :=
  onePair 543 (pair_covered ret_all_complete scope ranks543 linked (by decide +kernel) 543 22 (by decide)
    rows543 rows2958 actual543 actual2958 refl543 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check543))

private theorem pair544 : RangePair 544 545 :=
  onePair 544 (pair_covered ret_all_complete scope ranks544 linked (by decide +kernel) 544 22 (by decide)
    rows544 rows2957 actual544 actual2957 refl544 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check544))

private theorem pair545 : RangePair 545 546 :=
  onePair 545 (pair_covered ret_all_complete scope ranks545 linked (by decide +kernel) 545 22 (by decide)
    rows545 rows2956 actual545 actual2956 refl545 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check545))

private theorem pair546 : RangePair 546 547 :=
  onePair 546 (pair_covered ret_all_complete scope ranks546 linked (by decide +kernel) 546 22 (by decide)
    rows546 rows2955 actual546 actual2955 refl546 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check546))

private theorem pair547 : RangePair 547 548 :=
  onePair 547 (pair_covered ret_all_complete scope ranks547 linked (by decide +kernel) 547 22 (by decide)
    rows547 rows2954 actual547 actual2954 refl547 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check547))

theorem complete : RangePair 526 548 := 
  (joinPair (joinPair (joinPair (joinPair pair526 pair527) (joinPair pair528 (joinPair pair529 pair530))) (joinPair (joinPair pair531 (joinPair pair532 pair533)) (joinPair pair534 (joinPair pair535 pair536)))) (joinPair (joinPair (joinPair pair537 pair538) (joinPair pair539 (joinPair pair540 pair541))) (joinPair (joinPair pair542 (joinPair pair543 pair544)) (joinPair pair545 (joinPair pair546 pair547)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0526_0548
