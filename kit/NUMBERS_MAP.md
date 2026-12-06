# NUMBERS_MAP — statement or number of the paper → check and output field (kit v2.5)

Every numerical statement of the paper (Version 2.5; `paper/main.tex` in the repository) that is established by computation
is listed here with the stage of `verify.py` that recomputes it and the field of that stage's
output in which the value appears. Values are written in JSON syntax. Paths are relative to the
output directory of `python3 -O verify.py --output DIR`:

| tag | file | program |
|---|---|---|
| S1 | `upper/independent-cut-results.json` | first implementation (`first/`) |
| S2 | `paper-check/paper-check.json` | second implementation, `paper_check.py` |
| S3 | `word.stdout` | `witness/independent_zimin.cpp`, all factors of the witness |
| S4 | `examples.stdout` | `example_check.py` |
| S5 | `fable-check/fable-check.json` | third implementation, `fable_check.py` (separately written, not blind) |

For the rows whose field begins with `S5 :: numbers/`, stage 5 itself compares the recomputed
value with the value printed in the paper (table `PAPER_NUMBERS` of `fable_check.py`) and
fails on any difference. The columns "also" name the fields of other stages that report the
same quantity; `verify.py` compares stages 1, 2 and 5 on the tree, the loops, the catalogue
sizes, the certificates, the cut and the witness. When the kit was prepared, this file was
verified mechanically: every row against the outputs of a recorded run, every value against the
TeX source, and every number of three or more digits in the TeX source against this file.

## 1. Tree, labels, label data (Finite facts 3.4 and 3.14; Section 1.2; Lemma 4.15)

| id | value | stated in | field | also |
|---|---|---|---|---|
| tree.free_words | 77381 | Finite fact 3.4; App. B | S5 :: numbers/tree.free_words | S2 :: tree/free_words |
| tree.height | 28 | Finite fact 3.4; App. B | S5 :: numbers/tree.height | S2 :: tree/h |
| tree.f_3_2 | 29 | after Finite fact 3.4; Section 1.2 | S5 :: numbers/tree.f_3_2 | |
| tree.boundary_words | 77382 | Finite fact 3.4; App. B | S5 :: numbers/tree.boundary_words | S2 :: tree/leaves |
| tree.labels | 3502 | Finite fact 3.4; Section 1.2; App. B | S5 :: numbers/tree.labels | S2 :: tree/types |
| tree.label_length_min | 7 | Finite fact 3.4 | S5 :: numbers/tree.label_length_min | S2 :: tree/type_lengths/0 |
| tree.label_length_max | 25 | Finite fact 3.4 | S5 :: numbers/tree.label_length_max | S2 :: tree/type_lengths/1 |
| tree.labels_beginning_with_0 | 1751 | Section 1.2 (agreement with OEIS A262500) | S5 :: numbers/tree.labels_beginning_with_0 | |
| intro.rytter_shur_bound_with_7882 | 236489 | Section 1.2: inequality (1.1) with f(3,2)=29 and the published count 7882 | S5 :: numbers/intro.rytter_shur_bound_with_7882 | |
| intro.rytter_shur_bound_with_3502 | 105089 | Section 1.2: inequality (1.1) with f(3,2)=29 and m(3,2)=3502 | S5 :: numbers/intro.rytter_shur_bound_with_3502 | |
| labels.capacity_8 | ["0000000", "1111111"] | Finite fact 3.14 | S5 :: numbers/labels.capacity_8 | |
| labels.capacity_4 | ["0101010", "010010010", "0110110110", "011001100110", "1010101", "101101101", "1001001001", "100110011001"] | Finite fact 3.14 and the sentence after it | S5 :: numbers/labels.capacity_4 | |
| labels.capacity_2_count | 3492 | Finite fact 3.14; Lemma 4.15; App. B | S5 :: numbers/labels.capacity_2_count | S2 :: tree/kappa_histogram/2 |
| labels.capacity_sum | 7032 | Lemma 4.15 | S5 :: numbers/labels.capacity_sum | |
| labels.max_g | 22 | Finite fact 3.14; App. B | S5 :: numbers/labels.max_g | S2 :: tree/max_g |
| labels.triples | 77016 | Finite fact 3.14; App. B | S5 :: numbers/labels.triples | S2 :: tree/triples |

## 2. Loops and first-return distances (Lemma 4.2(a), Remark 4.5, Finite fact 4.6)

| id | value | stated in | field | also |
|---|---|---|---|---|
| loops.pairs | 11366 | Finite fact 4.6; App. A.2; App. B | S5 :: numbers/loops.pairs | S2 :: loops/defined_loops |
| loops.first_return_pairs | 11338 | Finite fact 4.6; App. B | S5 :: numbers/loops.first_return_pairs | S2 :: loops/cl_total |
| loops.ret_0000000 | [1] | Remark 4.5; Example 4.14 | S5 :: numbers/loops.ret_0000000 | |
| loops.ret_0101010 | [2, 7] | Remark 4.5 | S5 :: numbers/loops.ret_0101010 | |
| loops.all_Z4_free | true | Lemma 4.2(a), checked on every loop word factor by factor | S5 :: C_loops/all_loop_words_Z4_free | |
| loops.ret_characterisation | true | Remark 4.5 (Ret = distances that are not sums of two periods), all pairs | S5 :: C_loops/first_return_iff_not_sum_of_two_periods | |

## 3. Examples (Examples 3.9, 4.9, 4.14; the table of queues in Section 4.3)

| id | value | stated in | field | also |
|---|---|---|---|---|
| ex.unary.links | 8 | Example 3.9 | S5 :: D_examples/0^14/links | |
| ex.unary.tail | 6 | Example 3.9 | S5 :: D_examples/0^14/tail_length | |
| ex.unary.capacity | 8 | Example 4.14(2) | S5 :: D_examples/0^14/capacity | S4 :: examples/0/capacities/0000000 |
| ex.unary.open_roles | 7 | Example 4.14(2) | S5 :: D_examples/0^14/open_roles | |
| ex.unary.internal_advance | 7 | Example 4.14(2) | S5 :: D_examples/0^14/internal_advance | S4 :: examples/0/internal_advance |
| ex.unary.repeated_state | 7 | Section 4.4 (the state Arr(0^7;();1) occurs seven times) | S5 :: D_examples/0^14/occurrences_of_the_state_Arr_z_empty_1 | |
| ex.alt.J | [3, 4, 5, 6, 7, 8, 8, 8] | Example 4.9; Figure 3 | S5 :: D_examples/(01)^7/J | S4 :: examples/1/horizon |
| ex.alt.capacity | 4 | Example 4.9 | S5 :: D_examples/(01)^7/capacity_a | S4 :: examples/1/capacities/0101010 |
| ex.alt.internal_advance | 7 | Examples 4.9 and 4.14(1) | S5 :: D_examples/(01)^7/internal_advance | S4 :: examples/1/internal_advance |
| ex.alt.repeated_state | 3 | Example 4.14(1) | S5 :: D_examples/(01)^7/occurrences_of_the_state_Arr_a_b1_1 | |
| ex.alt.queue_table_row_1 | [1, "a", 0, [], "open d=2", ["b0", "a1"]] | table of queues, Section 4.3 (all eight rows are compared inside stage 5) | S5 :: D_examples/(01)^7/queue_table/0 | |
| ex.alt.queue_table_row_7 | [7, "a", 1, ["b1"], "final", ["b1"]] | table of queues, Section 4.3 | S5 :: D_examples/(01)^7/queue_table/6 | |

## 4. Catalogue (Finite fact 4.19 and the sentence after it; Section 8.1; App. B)

| id | value | stated in | field | also |
|---|---|---|---|---|
| catalogue.walks | 57052 | Finite fact 4.19; App. B | S5 :: numbers/catalogue.walks | S2 :: walks/walks |
| catalogue.keys | 55814 | Finite fact 4.19; App. A.3; App. B | S5 :: numbers/catalogue.keys | S2 :: walks/keys |
| catalogue.longest_walk | 20 | Finite fact 4.19; App. B | S5 :: numbers/catalogue.longest_walk | S2 :: walks/max_links |
| catalogue.advance_of_unary_key | 7 | Finite fact 4.19; Section 6.3 | S5 :: numbers/catalogue.advance_of_unary_key | |
| catalogue.zero_singleton_keys | 3500 | sentence after Finite fact 4.19 | S5 :: numbers/catalogue.zero_singleton_keys | |
| catalogue.max_label_set | 16 | sentence after Finite fact 4.19 | S5 :: numbers/catalogue.max_label_set | |
| catalogue.max_internal_advance | 81 | sentence after Finite fact 4.19 | S5 :: numbers/catalogue.max_internal_advance | |
| catalogue.entry_labels | 3502 | Section 8.1; App. C (enumeration from all entry labels) | S5 :: E_catalogue/entry_labels | |
| catalogue.whole_map | true | Section 8.1; App. A.3 (whole map key → maximal advance equals the supplied table) | S5 :: E_catalogue/whole_map_compared | |
| catalogue.keys_compared | 55814 | Section 8.1 | S5 :: E_catalogue/keys_compared | |
| catalogue.links_column | true | App. B (auxiliary column = common length of the walks attaining the maximum) | S5 :: E_catalogue/links_column/is_the_common_length_of_all_maximising_walks_for_every_key | |

## 5. Block graph (after Definition 5.1; App. A.4)

| id | value | stated in | field | also |
|---|---|---|---|---|
| graph.vertices | 7006 | after Definition 5.1 | S5 :: numbers/graph.vertices | |
| graph.label_vertices | 7004 | App. A.4 | S5 :: numbers/graph.label_vertices | |
| graph.arcs | 139834 | after Definition 5.1; Sections 1.4, 8.1; App. B, C | S5 :: numbers/graph.arcs | |
| graph.block_arcs | 55814 | after Definition 5.1 | S5 :: numbers/graph.block_arcs | |
| graph.triple_arcs | 77016 | after Definition 5.1 | S5 :: numbers/graph.triple_arcs | |
| graph.start_arcs | 3502 | after Definition 5.1 | S5 :: numbers/graph.start_arcs | |
| graph.end_arcs | 3502 | after Definition 5.1 | S5 :: numbers/graph.end_arcs | |

## 6. Certificates and the cut (Finite fact 6.4; Theorem 6.5; Remark 6.6; App. B)

| id | value | stated in | field | also |
|---|---|---|---|---|
| certs.phi0 | 18616 | Finite fact 6.4; App. B | S5 :: numbers/certs.phi0 | S1 :: phi0 ; S2 :: tables/phi0 |
| certs.phi0_parts | [38, 0, 18006, 572] | App. B (mu, nu, sum of label prices, sum of omission prices) | S5 :: numbers/certs.phi0_parts | |
| certs.mu0 | 38 | App. B | S2 :: tables/mu0 | |
| certs.label_prices0 | 18006 | App. B | S2 :: tables/pack0 | |
| certs.omission_prices0 | 572 | App. B | S2 :: tables/w0_sum | |
| certs.mu_star | 3800000000 | App. B | S5 :: numbers/certs.mu_star | |
| certs.nu_star | 0 | App. B | S5 :: numbers/certs.nu_star | |
| certs.Q | 100000000 | Section 6.3; App. B | S5 :: numbers/certs.Q | S1 :: Q ; S2 :: tables/Q |
| certs.phi_star | 1861600000083 | Finite fact 6.4; App. B | S5 :: numbers/certs.phi_star | S1 :: phi_star_scaled ; S2 :: tables/phi_star |
| certs.phi_star_minus_18616Q | 83 | Finite fact 6.4; Remark 6.6 | S5 :: numbers/certs.phi_star_minus_18616Q | |
| certs.budget0 | 1 | Finite fact 6.4; App. B | S5 :: numbers/certs.budget0 | S1 :: cuts/frame/first_budget |
| certs.budget_star | 100000083 | Finite fact 6.4; App. B | S5 :: numbers/certs.budget_star | S1 :: cuts/frame/second_scaled_budget |
| certs.omission_price_j0 | 25 | Finite fact 6.4; Theorem 6.5; App. B | S5 :: numbers/certs.omission_price_j0 | S1 :: cuts/frame/forced_omission_price ; S2 :: tables/w0_column0 |
| certs.affordable | 50565 | App. B | S5 :: numbers/certs.affordable | S1 :: cuts/frame/candidate_columns ; S2 :: obstruction/affordable |
| certs.U | 2608 | Finite fact 6.4; App. B | S5 :: numbers/certs.U | S1 :: cuts/frame/unreachable_count ; S2 :: obstruction/U |
| certs.entering | 14586 | Finite fact 6.4; App. B | S5 :: numbers/certs.entering | S1 :: cuts/frame/entering_all ; S2 :: obstruction/entering |
| certs.entering_within_budget0 | 1024 | Finite fact 6.4; Remark 6.6; App. B | S5 :: numbers/certs.entering_within_budget0 | S1 :: cuts/frame/entering_first_affordable ; S2 :: obstruction/entering_s0_le_1 |
| certs.entering_within_budget_star | 78 | Remark 6.6; App. B | S5 :: numbers/certs.entering_within_budget_star | S2 :: obstruction/entering_sstar_affordable |
| certs.entering_within_both | 0 | Finite fact 6.4; Remark 6.6; App. B | S5 :: numbers/certs.entering_within_both | S1 :: cuts/frame/entering_both_affordable ; S2 :: obstruction/entering_both |
| certs.least_excess_star | 100126431 | Finite fact 6.4; Remarks 6.6 and 7.6; App. B | S5 :: numbers/certs.least_excess_star | S1 :: cuts/frame/minimum_second_price ; S2 :: obstruction/min_sstar_among_s0_le_1 |
| certs.margin | 126348 | Remark 6.6; App. B | S5 :: numbers/certs.margin | S1 :: cuts/frame/strict_gap_scaled ; S2 :: obstruction/margin |
| certs.bound_numerator | 1861499873652 | Remark 6.6 (the quotient by 10^8 is 18614.99873652) | S5 :: numbers/certs.bound_numerator | S1 :: cuts/frame/conditional_value_bound_numerator ; S2 :: obstruction/conditional_bound_numerator |

## 7. The witness (Finite fact 7.3; Remark 7.6; App. B)

| id | value | stated in | field | also |
|---|---|---|---|---|
| witness.length | 18614 | Theorem 1.1; Finite fact 7.3; App. B | S5 :: numbers/witness.length | S3 :: length ; S2 :: witness/length |
| witness.factors | 173249805 | Finite fact 7.3; App. B, C | S3 :: factors_checked | |
| witness.max_type | 3 | Finite fact 7.3 | S3 :: max_zimin_type | |
| witness.Z4_free | true | Proposition 7.4 | S3 :: Z4_free | |
| witness.links | 4694 | Remark 7.6 | S5 :: numbers/witness.links | S2 :: witness/links |
| witness.distinct_labels | 3013 | Remark 7.6 | S5 :: numbers/witness.distinct_labels | |
| witness.tail_length | 23 | Remark 7.6 | S5 :: numbers/witness.tail_length | |
| witness.tail_bound | 23 | Remark 7.6 with Corollary 7.5 (tail(z_r)) | S5 :: numbers/witness.tail_bound | |
| witness.first_advance | 12 | Corollary 7.5 for the witness (lambda_1) | S5 :: numbers/witness.first_advance | |
| witness.first_advance_bound | 12 | Corollary 7.5 for the witness (g(z_1)) | S5 :: numbers/witness.first_advance_bound | |
| witness.blocks | 1379 | Remark 7.6 | S5 :: numbers/witness.blocks | S2 :: witness/blocks |
| witness.single_link_blocks | 975 | Remark 7.6 | S5 :: numbers/witness.single_link_blocks | |
| witness.largest_block | 12 | Remark 7.6 | S5 :: numbers/witness.largest_block | |
| witness.path_value | 18614 | Remark 7.6 | S5 :: numbers/witness.path_value | S2 :: witness/block_path_value |
| witness.blocks_at_catalogue_maximum | 1379 | Corollary 7.5 for the witness (every block attains its catalogue value) | S5 :: numbers/witness.blocks_at_catalogue_maximum | |
| witness.loss0 | 2 | Remark 7.6 | S5 :: numbers/witness.loss0 | S2 :: witness/loss_D0 |
| witness.loss_star_minus_2Q | 83 | Remark 7.6 (loss 2Q+83 under D*) | S5 :: numbers/witness.loss_star_minus_2Q | |
| witness.crossings | 1 | Remark 7.6 (the path enters U exactly once) | S5 :: numbers/witness.crossings | |
| witness.crossing_excess0 | [1] | Remark 7.6 | S5 :: numbers/witness.crossing_excess0 | |
| witness.crossing_excess_star | [100126431] | Remark 7.6 | S5 :: numbers/witness.crossing_excess_star | |

The SHA-256 of the 18614 letters of the witness (App. B) is checked by `verify.py` itself
(constant `WITNESS_SHA`) and by stages 2 and 5 before they use the word.

## 8. Negative controls and tests on real words (Section 8.1; App. C)

| id | value | stated in | field | also |
|---|---|---|---|---|
| controls.first_program | 8 | Section 8.1 (fifteen = 8 + 7); App. C | S1 :: negative_controls/#len | |
| controls.second_program | 7 | Section 8.1 (fifteen = 8 + 7); App. C | S2 :: controls/#len | |
| controls.third_program_checks | 6 | Section 8.1; App. C (four corruptions of the catalogue, six rejections) | S5 :: E_negative_controls/#len | |
| realwords.exhaustive_length | 20 | Section 8.1 (all Z4-free binary words of this length) | S5 :: H_real_words/exhaustive_length | |
| realwords.random_length_cap | 1500 | Section 8.1 (random Z4-free words up to this length) | S5 :: H_real_words/random_length_caps/3 | |
| realwords.counterexamples | 0 | Section 8.1 | S5 :: H_real_words/counterexamples | |

The four corruptions of stage 5 are, in the order of `E_negative_controls`: N1 the key
(0^7,0^7,{0^7}) deleted (rejected by the whole-map comparison, N1a, and by the block of the real
word 0^14, N1b); N2 its value lowered from 7 to 6 (N2a, N2b likewise); N3 its value raised to 8;
N4 a key that no block walk has added. They act on the catalogue in memory and are rejected by
the comparison itself; no manifest, hash or count is consulted. The same comparison can be
aimed at a corrupted file: `python3 -O fable_check.py . data/frame-cut.json OUT --catalogue FILE`.

## 9. Not recomputed by the kit

* Quoted from the literature (Section 1.2): the word of length 10482 and the bounds
  10483 ≤ f(4,2) ≤ 236489; the count 7882 reported by Rytter and Shur; the tower bounds; the
  threshold q ≥ 35. (The arithmetic 30·7882+29 = 236489 and 30·3502+29 = 105089 is rows
  `intro.*` above.)
* Parameters of the programs, read off their sources: the depth guard 65 of the tree search
  (App. A.1); the length 16 of the self-test of the all-factor program (Section 8.1).
* Measured, not mathematical: the running time and memory quoted in App. C.

## 10. Numbers about the formal proof (Sections 8.2 and 8.3, Appendix D)

These numbers describe the Lean development and the two runs that checked it. They are records,
not results of the programs of this kit; stage 6 of the kit compares the data stored in the Lean
sources with the data of the kit (139834 arcs, 7006 potentials and 3502 prices per table, 7006
vertices of which 2608 are in U, 18614 letters) and reports the counts in `lean-data.json`.

| value | stated in | where it is recorded |
|---|---|---|
| 4595 modules | Section 8.2 | `lean/MAPPING.json`, field `modules`; `lean/README.md` |
| 4597 modules built | App. D | `lean/README.md` (4595, `Zimin/Main.lean` and the root `Zimin.lean`) |
| 4601 input files of the build | App. D | the command printed in App. D counts them |
| 1888, 1126, 502, 388, 19 modules | Section 8.2 | `lean/MAPPING.json`, field `groups`: `Zimin.F42.Z3Tree`, `Zimin.GraphCheck`, `Zimin.F42.LabelTables`, `Zimin.F42.BlockCatalogue`, `Zimin.F42.BlockWalks` |
| about 4200 lines | Section 8.2 | the 19 files of `lean/Zimin/F42/BlockWalks` have 4157 lines |
| 1751 entry labels beginning with 0 | Section 8.2 | row `tree.labels_beginning_with_0` above; `verified_half` in `lean/Zimin/F42/BlockCatalogue/UpperBlocks/All.lean` |
| 27 hours 39 minutes; 10.64 GiB | Section 8.2 | `lean/README.md`: 27 h 39 min; 10.64 GiB |
| 422888 declarations; 7.24 hours; 2.62 GiB | Section 8.3, App. D | `lean/INDEPENDENT_CHECK.md`: 422 888 declarations; 7 h 14 min (7.24 hours); 2.62 GiB |
| 49 seconds; 2.01 GiB | App. D | `lean/INDEPENDENT_CHECK.md`: 49 s; 2.01 GiB |
| 510620222 bytes and the SHA-256 of the export | App. D | `lean/INDEPENDENT_CHECK.md` (the export itself is not part of the repository) |
| the hash of the 4601 input files | App. D | the command printed in App. D reproduces it |
