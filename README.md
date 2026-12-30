# Busy Beaver BB(2) = 6 (Lean 4 Formalization)

## 1. Overview & Original Problem
The Busy Beaver function $\operatorname{BB}(n)$ (originally introduced by Tibor Radó in 1962) denotes the maximum number of steps executed by a halting $n$-state, $2$-symbol deterministic Turing machine started on an all-blank tape before halting. This repository provides a self-contained, zero-`sorry`, zero-`native_decide` Lean 4 proof that $\operatorname{BB}(2) = 6$, matching `BusyBeaver.BB_2` in `google-deepmind/formal-conjectures`.

## 2. Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/BusyBeaver.lean) (commit `afa871bc41c37d66121cea679f4e2c3553ac5e7a`):
- `BusyBeaver.BB_2 : BB 2 = 6`

Supporting definitions from `FormalConjecturesForMathlib/Computability/TuringMachine/PostTuringMachine.lean` and `BusyBeavers.lean` are vendored verbatim under Apache-2.0 so that `Challenge.lean` and `Solution.lean` build independently against Mathlib.

- **Scope**: Complete proof of `BusyBeaver.BB_2` (`0` `sorry`, `0` `admit`, `0` `native_decide` in `Solution.lean`; `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification).
- **Conditionality**: Unconditional.

## 3. Mathematical Sources & Existing Formalizations
- **Original Paper**: Tibor Radó, *On Non-Computable Functions*, Bell System Technical Journal 41(3), pp. 877–884 (1962), `https://doi.org/10.1002/j.1538-7305.1962.tb00480.x`.
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/BusyBeaver.lean` (commit `afa871bc41c37d66121cea679f4e2c3553ac5e7a`).
- **Existing Lean Formalizations**: An open upstream PR (`google-deepmind/formal-conjectures#8641`) proves `BusyBeaver.sanity_check` and `BusyBeaver.BB_1`; those declarations are intentionally excluded from this repository. No overlapping formalization of `BusyBeaver.BB_2` was found at commit `afa871bc41c37d66121cea679f4e2c3553ac5e7a`.

## 4. Proof Strategy
The proof combines an explicit halting witness for the lower bound with a pure-Lean symmetry-reduced exhaustive decision tree for the upper bound:

1. **Lower bound (`6 ≤ BB 2`)**: The classic 2-state champion `bb2Champion` (`A0 = 0RB`, `B0 = 1LA`, `B1 = 1RB`, `A1 = 0RH`) runs for exactly 6 steps (`multiStep 6 = some _` and `multiStep 7 = none`), giving `haltingNumber = 6`.
2. **State/symbol normalization & left-right symmetry**: Any finite `n`-state, `m`-symbol machine with designated initial state and blank symbol is transported via an equivalence (`bb2_mapMachine`, `bb2_exists_pointed_equiv_fin`) to a canonical machine on `Fin 2`. Left-right reflection (`flipMachine`) reduces the first transition `(0, 0)` to moving right.
3. **Abstract integer-indexed tape semantics**: We define `AbsTape := ℤ → Fin 2`, `absStep`, `absMultiStep`, and a bisimulation relation `CfgRel` linking Mathlib/vendored `ListBlank`-based `Turing.Tape` configurations to `AbsTape` configurations (`tape_nth_move`, `step_cfgRel`, `multiStep_cfgRel`).
4. **Upper bound (`BB 2 ≤ 6`)**: Assuming a halting machine on `Fin 2` does not halt within 6 steps, a case-splitting decision tree over reachable transitions shows that every remaining branch satisfies either a finite cycle invariant (`CYCLE`), a translational invariant moving into an infinite blank region (`BLANK_RIGHT`, `BLANK_LEFT`, `ONE_RIGHT`, `ONE_LEFT`, `ZERO_ONE`, `ZERO_ONE_LEFT`), or has no halting transition at all (`bb2_not_halting_if_all_some`), contradicting `M.IsHalting`.

## 5. Repository Structure
- `Challenge.lean` — Vendored definitions and the target theorem statement `BusyBeaver.BB_2` with `sorry`.
- `Solution.lean` — Complete pure-Lean proof of `BusyBeaver.BB_2` (`0` `sorry`, `0` `admit`, `0` `native_decide`).
- `comparator.json` — Comparator configuration (6-key whitelist, `definition_names: []`).
- `formalization.yaml` — Machine-readable metadata and provenance.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Build configuration pinned to Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- `LICENSE` — Apache-2.0 license.

## 6. Verification & Axiom Audit
`BusyBeaver.BB_2` depends strictly on the three standard Lean axioms:
```
'BusyBeaver.BB_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial` declarations appear in `Solution.lean`.

## 7. Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## 8. Comparator Configuration
`comparator.json` checks `BusyBeaver.BB_2` between `Challenge` and `Solution` with `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `definition_names = []`, and `enable_nanoda = false`.

## 9. Limitations & Notes
- Only `BusyBeaver.BB_2` is exported and proved here; `BB_3` and higher values are outside scope.
- Vendored Turing machine definitions are kept verbatim from `google-deepmind/formal-conjectures` under Apache-2.0.

## 10. Attribution & AI Disclosure
- Vendored definitions (`PostTuringMachine`, `BusyBeavers`, and the `BusyBeaver.BB_2` statement) are copyright **The Formal Conjectures Authors** under the Apache-2.0 license.
- Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License
Apache-2.0 (see `LICENSE`).
