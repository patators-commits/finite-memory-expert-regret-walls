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

end FiniteMemoryRegret
