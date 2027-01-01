# Finite-Memory Online Expert Prediction: Observed-State, Two-Step, Deterministic Chiral, and Hidden-State Regret Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25640323.svg)](https://doi.org/10.5281/zenodo.25640323)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` formalization (`0 sorry` in `Solution` and proof modules, `0 native_decide`) of finite-state regret bounds and Bellman potential automata in adversarial online prediction with expert advice:
1. **Observed-state `(N = 5, S = 3)` asymptotic rate `8 / 15 > 1 / 2`**: proves that against an adversary who chooses a binary-loss subset **after observing the learner's current state `s : Fin 3`**, every 3-state prediction table incurs single-step regret at least `8 / 15`, and certifies a denominator-12 randomized transition kernel (`trans53`) satisfying one-step Bellman potential inequalities at **asymptotic rate `8 / 15`** (telescoping in expectation over finite horizons against each **fixed** comparator class with an additive potential term `phi53 / 15`).
2. **Two-step `N = 3` single-row selection bounds**: in a two-round binary-loss model using a **separate first-round prediction `p`** and selecting **one deterministic second-round prediction row `q s` per first-round binary loss pattern**, proves exact minimax values `1` (`3` rows) and `6 / 7` (`≤ 6` rows), and proves that **at least `7` rows (`7 ≤ |S|`) are necessary** to improve below `6 / 7` (attainability below `6 / 7` with `7` rows is not established here).
3. **Deterministic-update chiral weighted-loss automata**: proves that finite-state automata with **deterministic state updates** (`step3`, `step4`) and **fractional prediction weights** `(2/3, 1/3, 0)` (`N = 3`) and `(7/12, 4/12, 1/12, 0)` (`N = 4`) satisfy anytime **weighted-loss regret** bounds `3 R_T ≤ T + 2` and `12 R_T ≤ 5 T + 9` against every fixed comparator expert and binary loss sequence (or expected regret for each fixed loss sequence and fixed expert if sampling one expert per round from those weights).
4. **General hidden-state clock and stationary Dirichlet lower bounds**: on the family of `n`-expert loss sequences where **one fixed expert `i` incurs zero loss and all other experts incur unit loss on every round** (with state distributions `μ` indexed by that same expert `i`), proves the `T = t + 1`-round clock bound `(1 - 1/n) + t (1 - m/n)` (using a common first-round prediction `p₀`) and the `T`-round stationary bound `T (1 - 1/k)` for `(k - 1) m < n` (using one fixed state-to-prediction table `p` across all rounds).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in `Solution` and proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

- `five_experts_three_states_exact_wall_8_15` — observed-state single-step lower bound `8 / 15 > 1 / 2` for `(N = 5, S = 3)` and denominator-12 one-step Bellman potential inequality at asymptotic rate `8 / 15` (finite-horizon expected bound against each fixed comparator with additive potential term `phi53 / 15`).
- `two_step_six_vs_seven_states_exact_separation` — under separate first-round prediction `p` and single second-round row selection `q s` per binary loss pattern (`N = 3`), proves tight values `1` (`Fin 3`) and `6 / 7` (`|S| ≤ 6`, matched on `Bool × Fin 3`) and necessity `7 ≤ |S|` for `r < 6 / 7`.
- `chiral_deterministic_anytime_regret_bounds` — deterministic state-update anytime bounds `3 R_T ≤ T + 2` (`N = 3`, weights `2/3, 1/3, 0`) and `12 R_T ≤ 5 T + 9` (`N = 4`, weights `7/12, 4/12, 1/12, 0`) on fractional weighted-loss regret (or expected regret per fixed loss sequence under per-round sampling).
- `hidden_clock_and_stationary_dirichlet_walls` — general hidden-state lower bounds on single-zero-loss-expert sequences (unit loss on all other experts, state distributions indexed by the zero-loss expert): `(1 - 1/n) + t (1 - m/n)` over `T = t + 1` rounds with common first-round prediction `p₀`, and `T (1 - 1/k)` for `(k - 1) m < n` with a fixed state-to-prediction table `p`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `FiniteMemoryRegret/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `FiniteMemoryRegret/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `FiniteMemoryRegret.lean` — top-level bridge connecting `FiniteMemoryRegret/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

