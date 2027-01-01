module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite-Memory Online Expert Prediction: Observed-State, Two-Step, Deterministic Chiral, and Hidden-State Regret Bounds

Standalone statement surface formalizing:
1. Observed-state `(N = 5, S = 3)` single-step lower bound `8 / 15 > 1 / 2` and denominator-12
   one-step Bellman potential inequality at asymptotic rate `8 / 15` (bounding finite-horizon
   expected regret against each fixed comparator with an additive `phi53 / 15` potential term);
2. Two-step `N = 3` binary-loss values `1` (`3` rows) and `6 / 7` (`≤ 6` rows) and necessity of
   `≥ 7` rows to achieve `< 6 / 7`, under a separate first-round prediction `p` and single
   second-round row selection `q s` per first-round binary loss pattern;
3. Deterministic-state chiral automata achieving fractional weighted-loss regret bounds
   `3 R_T ≤ T + 2` (`N = 3`, weights `2/3, 1/3, 0`) and `12 R_T ≤ 5 T + 9` (`N = 4`, weights
   `7/12, 4/12, 1/12, 0`); and
4. General hidden-state clock (`(1 - 1/n) + t (1 - m/n)` with common first-round prediction `p₀`)
   and stationary-table Dirichlet (`T (1 - 1/k)` for `(k - 1) m < n` with fixed table `p`) lower
   bounds on single-zero-loss-expert sequences (unit loss on all other experts, state distributions
   indexed by that zero-loss expert).
-/

namespace FiniteMemoryRegret

open scoped BigOperators

def IsSimplex {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def subsetMass {n : ℕ} (w : Fin n → ℝ) (D : Finset (Fin n)) : ℝ :=
  ∑ i ∈ D, w i

def ForcesObservedStep {n m : ℕ} (p : Fin m → Fin n → ℝ) (r : ℝ) : Prop :=
  ∃ q : Fin n → ℝ, IsSimplex q ∧
    ∀ s : Fin m, ∃ D : Finset (Fin n),
      r ≤ subsetMass (p s) D - subsetMass q D

def CoversTwoStep {n : ℕ} {S : Type}
    (p : Fin n → ℝ) (q : S → Fin n → ℝ) (r : ℝ) : Prop :=
  (∀ i, ∃ s, 2 - p i - q s i ≤ r) ∧
  (∀ i, ∃ s, ∀ j, j ≠ i → 1 + p i - q s j ≤ r) ∧
  (∃ s, ∀ i, 1 - q s i ≤ r)

def hitProb {n m : ℕ} (p : Fin m → Fin n → ℝ) (μ : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ s, μ s * p s i

def loss3 (l : Fin 8) (i : Fin 3) : ℤ :=
  if l.val.testBit i.val then 1 else 0

def step3 (s : Fin 3) (l : Fin 8) : Fin 3 :=
  if loss3 l s = 0 then s
  else if loss3 l (s + 1) = 0 then s + 1
  else if loss3 l (s + 2) = 0 then s + 2
  else s

def runChiral3 (i : Fin 3) : Fin 3 → List (Fin 8) → ℤ
  | _, [] => 0
  | s, l :: ls =>
      (2 * loss3 l s + loss3 l (s + 1) - 3 * loss3 l i) +
      runChiral3 i (step3 s l) ls

def loss4 (l : Fin 16) (i : Fin 4) : ℤ :=
  if l.val.testBit i.val then 1 else 0

def step4 (s : Fin 4) (l : Fin 16) : Fin 4 :=
  if loss4 l s = 0 then s
  else if loss4 l (s + 1) = 0 then s + 1
  else if loss4 l (s + 2) = 0 then s + 2
  else if loss4 l (s + 3) = 0 then s + 3
  else s

def runChiral4 (i : Fin 4) : Fin 4 → List (Fin 16) → ℤ
  | _, [] => 0
  | s, l :: ls =>
      (7 * loss4 l s + 4 * loss4 l (s + 1) + loss4 l (s + 2) - 12 * loss4 l i) +
      runChiral4 i (step4 s l) ls

def loss53 (s a b : Fin 3) (e : Fin 2) : ℕ :=
  if s = 0 then 7 * a.val + e.val
  else if s = 1 then 7 * b.val + e.val
  else 2 * a.val + 2 * b.val + 7 * e.val

def phi53 (s i : Fin 3) : ℕ :=
  (![![0, 10, 12],
     ![10, 0, 12],
     ![8, 8, 0]] : Fin 3 → Fin 3 → ℕ) s i

def cmp53 (a b : Fin 3) (e : Fin 2) (i : Fin 3) : ℕ :=
  if i = 0 then (if a = 2 then 1 else 0)
  else if i = 1 then (if b = 2 then 1 else 0)
  else e.val

def trans53 (s a b : Fin 3) (e : Fin 2) : Fin 3 → ℕ :=
  if s = 0 then
    if a ≠ 2 then ![12, 0, 0]
    else if b ≠ 2 then
      if e = 0 then ![0, 6, 6] else ![3, 9, 0]
    else if e = 0 then ![6, 0, 6]
    else ![12, 0, 0]
  else if s = 1 then
    if b ≠ 2 then ![0, 12, 0]
    else if a ≠ 2 then
      if e = 0 then ![6, 0, 6] else ![9, 3, 0]
    else if e = 0 then ![0, 6, 6]
    else ![0, 12, 0]
  else
    if e = 0 then ![0, 0, 12]
    else if a ≠ 2 then
      if b ≠ 2 then ![6, 6, 0] else ![8, 0, 4]
    else if b ≠ 2 then ![0, 8, 4]
    else ![0, 0, 12]


/-- **Observed-State `(N = 5, S = 3)` `8 / 15 > 1 / 2` Single-Step Lower Bound and Asymptotic-Rate Bellman Potential Certificate**:
in the observed-state single-step model (`ForcesObservedStep`, where the adversary chooses a loss
subset `D` after observing the learner's current state `s : Fin 3`), every 3-state simplex table
`p : Fin 3 → Fin 5 → ℝ` incurs single-step regret at least `8 / 15` (`> 1 / 2`), while the explicit
3-state randomized transition kernel `trans53` (denominator `12`) satisfies one-step Bellman
potential inequalities with potential `phi53` at asymptotic rate `8 / 15` (yielding a finite-horizon
expected regret bound against each fixed comparator `i` with an additive `phi53 / 15` potential term). -/
theorem five_experts_three_states_exact_wall_8_15 :
    (1 / 2 : ℝ) < 8 / 15 ∧
    (∀ p : Fin 3 → Fin 5 → ℝ, (∀ s, IsSimplex (p s)) → ForcesObservedStep p (8 / 15)) ∧
    (∀ (s a b : Fin 3) (e : Fin 2),
      trans53 s a b e 0 + trans53 s a b e 1 + trans53 s a b e 2 = 12) ∧
    (∀ (s a b : Fin 3) (e : Fin 2) (i : Fin 3),
      12 * loss53 s a b e +
        trans53 s a b e 0 * phi53 0 i +
        trans53 s a b e 1 * phi53 1 i +
        trans53 s a b e 2 * phi53 2 i ≤
      12 * (8 + 15 * cmp53 a b e i + phi53 s i)) := by
  sorry

/-- **Two-Step Single-Row Selection Separation (`3` Rows vs `≤ 6` Rows vs Necessity of `≥ 7` Rows for `N = 3`)**:
in the `CoversTwoStep` model using a separate first-round prediction `p : Fin 3 → ℝ` and selecting
one deterministic second-round prediction row `q s : Fin 3 → ℝ` for each first-round binary loss
pattern, `3` rows achieve tight minimax value `1`, at most `6` rows achieve tight minimax value
`6 / 7` (attained on `Bool × Fin 3`), and achieving `r < 6 / 7` requires at least `7` rows
(`7 ≤ Fintype.card S`; attainability below `6 / 7` at `7` rows is not asserted here). -/
theorem two_step_six_vs_seven_states_exact_separation :
    (∀ (p : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (r : ℝ),
      IsSimplex p → (∀ s, IsSimplex (q s)) → CoversTwoStep p q r → 1 ≤ r) ∧
    (∃ (p : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ),
      IsSimplex p ∧ (∀ s, IsSimplex (q s)) ∧ CoversTwoStep p q 1) ∧
    (∀ (S : Type) [Fintype S], Fintype.card S ≤ 6 →
      ∀ (p : Fin 3 → ℝ) (q : S → Fin 3 → ℝ) (r : ℝ),
        IsSimplex p → (∀ s, IsSimplex (q s)) → CoversTwoStep p q r → 6 / 7 ≤ r) ∧
    (∃ (p : Fin 3 → ℝ) (q : Bool × Fin 3 → Fin 3 → ℝ),
      IsSimplex p ∧ (∀ s, IsSimplex (q s)) ∧ CoversTwoStep p q (6 / 7)) ∧
    (∀ (S : Type) [Fintype S] (p : Fin 3 → ℝ) (q : S → Fin 3 → ℝ) (r : ℝ),
      IsSimplex p → (∀ s, IsSimplex (q s)) → CoversTwoStep p q r → r < 6 / 7 →
      7 ≤ Fintype.card S) := by
  sorry

/-- **Chiral Deterministic-State Fractional Weighted-Loss Anytime Regret Bounds (`1 / 3` for `N = 3`, `5 / 12` for `N = 4`)**:
for every fixed comparator expert `i` and arbitrary finite binary loss sequence `ls`, the
deterministic state-update automata (`step3`, `step4`) using fractional prediction weights
`(2/3, 1/3, 0)` (`N = 3`) and `(7/12, 4/12, 1/12, 0)` (`N = 4`) satisfy weighted-loss regret bounds
`3 R_T ≤ T + 2` (`runChiral3 i 0 ls ≤ ls.length + 2`) and `12 R_T ≤ 5 T + 9`
(`runChiral4 i 0 ls ≤ ls.length * 5 + 9`; equivalently holding in expectation per fixed loss
sequence and fixed expert `i` when sampling one expert per round from those weights). -/
theorem chiral_deterministic_anytime_regret_bounds :
    (∀ (i : Fin 3) (ls : List (Fin 8)), runChiral3 i 0 ls ≤ (ls.length : ℤ) + 2) ∧
    (∀ (i : Fin 4) (ls : List (Fin 16)), runChiral4 i 0 ls ≤ (ls.length : ℤ) * 5 + 9) := by
  sorry

/-- **General Multi-Round Hidden-State Clock and Stationary-Table Dirichlet Lower Bounds**:
evaluated on the family of `n`-expert loss sequences (`n > 0`) giving one fixed expert `i : Fin n`
zero loss and all other experts unit loss on every round, with hidden-state distributions `μ`
indexed by that same expert `i`: (1) over `T = t + 1` rounds with a common first-round prediction
`p₀` and round-dependent `m`-state tables `p u`, some expert `i` incurs cumulative regret at least
`(1 - 1/n) + t (1 - m/n)`; and (2) over `T` rounds with one fixed `m`-state prediction table `p`
throughout and `(k - 1) * m < n` (`k > 0`), some expert `i` incurs at least `T * (1 - 1/k)`. -/
theorem hidden_clock_and_stationary_dirichlet_walls :
    (∀ {n m t : ℕ}, 0 < n →
      ∀ (p₀ : Fin n → ℝ) (p : Fin t → Fin m → Fin n → ℝ) (μ : Fin t → Fin n → Fin m → ℝ),
        IsSimplex p₀ → (∀ u s, IsSimplex (p u s)) → (∀ u i, IsSimplex (μ u i)) →
        ∃ i : Fin n,
          1 - 1 / (n : ℝ) + (t : ℝ) * (1 - (m : ℝ) / n) ≤
            (t : ℝ) + 1 - (p₀ i + ∑ u, hitProb (p u) (μ u i) i)) ∧
    (∀ {n m k T : ℕ}, 0 < k → (k - 1) * m < n →
      ∀ (p : Fin m → Fin n → ℝ) (μ : Fin T → Fin n → Fin m → ℝ),
        (∀ s, IsSimplex (p s)) → (∀ t i, IsSimplex (μ t i)) →
        ∃ i : Fin n,
          (T : ℝ) * (1 - 1 / (k : ℝ)) ≤ ∑ t, (1 - hitProb p (μ t i) i)) := by
  sorry

end FiniteMemoryRegret
