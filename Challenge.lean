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
# Exact Finite-Memory Minimax Regret Walls and Chiral Bellman Certificates in Expert Prediction

Standalone statement surface formalizing the exact `8 / 15 > 1 / 2` minimax regret wall and
matching randomized Bellman upper certificate for `N = 5` experts with `S = 3` states, the exact
`6 / 7` vs `1` two-step state-count threshold (`S ≤ 6` vs `S = 7`), deterministic chiral anytime
automata achieving `3 R_T ≤ T + 2` (`N = 3`) and `12 R_T ≤ 5 T + 9` (`N = 4`), and general
hidden-state clock / Dirichlet minimax regret walls.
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


/-- **Exact `(N = 5, S = 3)` Minimax Regret Wall (`8 / 15 > 1 / 2`) and Matching Bellman Certificate**:
for every 3-state simplex table `p : Fin 3 → Fin 5 → ℝ`, an adversary forces single-step regret at
least `8 / 15` (`= 1/2 + 1/30`, strictly exceeding the naive `1 / 2` Dirichlet pigeonhole bound),
while the explicit 3-state randomized transition kernel `trans53` (denominator `12`) satisfies all
Bellman potential inequalities at exact rate `8 / 15`. -/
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

/-- **Exact Two-Step Finite-State Separation (`S = 3` vs `S ≤ 6` vs `S ≥ 7` for `N = 3` Experts)**:
3 states incur minimax two-step regret `1` (tight), at most `6` states incur at least `6 / 7` (tight),
and achieving two-step regret strictly below `6 / 7` requires at least `7` states. -/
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

/-- **Chiral Deterministic Finite-State Anytime Regret Bounds (`1 / 3` for `N = 3`, `5 / 12` for `N = 4`)**:
for every expert `i` and arbitrary finite binary loss sequence `ls`, the 3-state chiral machine
satisfies `3 R_T ≤ T + 2` (`runChiral3 i 0 ls ≤ ls.length + 2`) and the 4-state chiral machine
satisfies `12 R_T ≤ 5 T + 9` (`runChiral4 i 0 ls ≤ 5 * ls.length + 9`). -/
theorem chiral_deterministic_anytime_regret_bounds :
    (∀ (i : Fin 3) (ls : List (Fin 8)), runChiral3 i 0 ls ≤ (ls.length : ℤ) + 2) ∧
    (∀ (i : Fin 4) (ls : List (Fin 16)), runChiral4 i 0 ls ≤ (ls.length : ℤ) * 5 + 9) := by
  sorry

/-- **General Multi-Round Clock and Stationary Dirichlet Hidden-State Regret Walls**:
for `n > 0` experts and `m` memory states over `T = t + 1` rounds, every sequence of action tables
and state distributions incurs worst-expert regret at least `(1 - 1/n) + t (1 - m/n)`; and for any
stationary `m`-state action table with `(k - 1) * m < n`, incurs at least `T * (1 - 1/k)`. -/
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
