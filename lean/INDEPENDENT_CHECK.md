# Checking the proof with an independent kernel

`lake build` checks the proof with the kernel of Lean. To check these same proof terms independently, use
[nanoda](https://github.com/ammkrn/nanoda_lib), a type checker for Lean 4 written independently in Rust. nanoda reads a
text export of declarations, made by `lean4export`, and checks each of them again: types, definitions, inductive types
and every proof term.

The export command of step 2 below selects four theorems with everything they depend on, from this project and from
Mathlib and Lean itself:

* `Zimin.longest_Z4_free_binary_word` and `Zimin.f_4_2`, the two results of [`Zimin/Main.lean`](Zimin/Main.lean);
* `Zimin.F42.BlockCatalogue.longest_avoiding_binary_word` and
  `Zimin.F42.BlockCatalogue.first_unavoidable_binary_length`, the theorems in the proof that they restate.

The configuration below permits only the axioms `propext`, `Classical.choice` and `Quot.sound` and rejects any other
(for instance `sorryAx`).

## Result

The Rust kernel nanoda checked this edition of the sources; the check was completed on 4 December 2026. nanoda checked 422 888 declarations, the four theorems above with everything they depend on, and finished with exit code 0 and no type-checking errors. Running on one thread, the check took 7 h 14 min (7.24 hours), and its memory use peaked at 2.62 GiB. The export of step 2 below took 49 s and 2.01 GiB of memory; it has 510 620 222 bytes, and its SHA-256 is `1d6c30ab8c94939ff1fa6410434c2cd737a41dfb3a868e761137d4a60fd749ab`.

The export was made from the compiled files of the clean build reported in [README.md](README.md). The 4 601 input files and the 4 597 compiled modules were hashed before the export and after the check, and had not changed.

A separate program then compared the export with a specification fixed before the export was made. It found the statements of the four theorems, every declaration that these statements are built from (the definitions of this project among them) and the three axioms equal to the specification: 116 declarations in all. The exported declarations use exactly the axioms `propext`, `Classical.choice` and `Quot.sound`. No declaration group depends on a later group in the export.

After type checking, the pretty printer of nanoda reported `Unable to print axioms`. This message does not come from the type checker. The configuration makes any axiom other than the three a hard error, and a separate decoder read the names of the three axioms from the export.

## How to repeat it

After `lake build` (see [README.md](README.md)):

1. Build the exporter `lean4export` (<https://github.com/leanprover/lean4export>, commit `bae5a4a9c1cddec1fd97a82907cb5be9da884b2d`) with the toolchain of this project,
   `leanprover/lean4:v4.19.0` (`lake build` in its directory).
2. Export the four theorems, in this directory:

   ```
   lake env /path/to/lean4export/.lake/build/bin/lean4export Zimin.Main -- \
     Zimin.longest_Z4_free_binary_word Zimin.f_4_2 \
     Zimin.F42.BlockCatalogue.longest_avoiding_binary_word \
     Zimin.F42.BlockCatalogue.first_unavoidable_binary_length > export.ndjson
   ```

3. Build nanoda at this commit (with Rust 1.94.0):

   ```
   git clone https://github.com/ammkrn/nanoda_lib
   (cd nanoda_lib && git checkout 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 &&
    cargo build --locked --release --bin nanoda_bin)
   ```

4. Write `config.json` in the project directory containing `export.ndjson`:

   ```json
   {
     "export_file_path": "export.ndjson",
     "num_threads": 1,
     "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
     "unpermitted_axiom_hard_error": true,
     "unsafe_permit_all_axioms": false,
     "nat_extension": true,
     "string_extension": true,
     "print_success_message": true
   }
   ```

5. Run `nanoda_lib/target/release/nanoda_bin config.json`. A successful check ends with exit code 0.
