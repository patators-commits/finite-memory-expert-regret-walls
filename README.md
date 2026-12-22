# Exact Finite-Memory Minimax Regret Walls and Chiral Bellman Certificates in Expert Prediction

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` formalization of exact finite-state regret walls and optimal Bellman potential automata in adversarial prediction with expert advice. Proves that for `N = 5` experts and `S = 3` states, the minimax per-round regret is exactly **`8 / 15`** (strictly exceeding the `1 / 2` Dirichlet pigeonhole bound by `1 / 30`, with a matching 3-state randomized Bellman kernel), establishes the exact `6`-vs-`7` state threshold (`6 / 7` vs `1`), and certifies deterministic chiral anytime automata achieving `3 R_T ≤ T + 2` (`N = 3`) and `12 R_T ≤ 5 T + 9` (`N = 4`).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

- `five_experts_three_states_exact_wall_8_15` — exact `8 / 15 > 1 / 2` minimax wall and matching 3-state Bellman potential certificate for `(N = 5, S = 3)`.
- `two_step_six_vs_seven_states_exact_separation` — exact two-step separation across `S = 3`, `S ≤ 6` (`6 / 7`), and `S ≥ 7`.
- `chiral_deterministic_anytime_regret_bounds` — anytime deterministic bounds `3 R_T ≤ T + 2` and `12 R_T ≤ 5 T + 9`.
- `hidden_clock_and_stationary_dirichlet_walls` — general `$T$-round` hidden-state clock and stationary Dirichlet walls.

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
