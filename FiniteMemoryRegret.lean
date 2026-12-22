module

public import FiniteMemoryRegret.Defs
public import FiniteMemoryRegret.Core

@[expose] public section

namespace FiniteMemoryRegret

open scoped BigOperators

private def toRow {n : ℕ} (w : Fin n → ℝ) (hw : IsSimplex w) : Core.Row n :=
  ⟨w, hw.1, hw.2⟩

private lemma chiral3_run_eq (i s : Fin 3) (ls : List (Fin 8)) :
    runChiral3 i s ls = Core.run Core.chiral3 i s ls := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih =>
      show (2 * loss3 l s + loss3 l (s + 1) - 3 * loss3 l i) + runChiral3 i (step3 s l) ls =
        Core.chiral3.excess s l i + Core.run Core.chiral3 i (Core.chiral3.step s l) ls
      rw [ih (step3 s l)]
      rfl

private lemma chiral4_run_eq (i s : Fin 4) (ls : List (Fin 16)) :
    runChiral4 i s ls = Core.run Core.chiral4 i s ls := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih =>
      show (7 * loss4 l s + 4 * loss4 l (s + 1) + loss4 l (s + 2) - 12 * loss4 l i) +
          runChiral4 i (step4 s l) ls =
        Core.chiral4.excess s l i + Core.run Core.chiral4 i (Core.chiral4.step s l) ls
      rw [ih (step4 s l)]
      rfl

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
  refine ⟨Core.dirichlet_step_not_sharp.1, ?_, Core.trans53_total, Core.bellman53⟩
  intro p hp
  obtain ⟨q, hq⟩ := Core.observed_five_three (fun s => toRow (p s) (hp s))
  exact ⟨q.w, ⟨q.nonneg, q.total⟩, hq⟩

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q r hp hq hc
    exact Core.observed_three_lower (toRow p hp) (fun s => toRow (q s) (hq s)) r hc
  · exact ⟨Core.start3.w, fun s => (Core.rows3 s).w,
      ⟨Core.start3.nonneg, Core.start3.total⟩,
      fun s => ⟨(Core.rows3 s).nonneg, (Core.rows3 s).total⟩,
      Core.observed_three_upper⟩
  · intro S _ hcard p q r hp hq hc
    exact Core.observed_six_lower hcard (toRow p hp) (fun s => toRow (q s) (hq s)) r hc
  · exact ⟨Core.start6.w, fun s => (Core.rows6 s).w,
      ⟨Core.start6.nonneg, Core.start6.total⟩,
      fun s => ⟨(Core.rows6 s).nonneg, (Core.rows6 s).total⟩,
      Core.observed_six_upper⟩
  · intro S _ p q r hp hq hc hlt
    exact Core.seven_rows_required (toRow p hp) (fun s => toRow (q s) (hq s)) r hc hlt

theorem chiral_deterministic_anytime_regret_bounds :
    (∀ (i : Fin 3) (ls : List (Fin 8)), runChiral3 i 0 ls ≤ (ls.length : ℤ) + 2) ∧
    (∀ (i : Fin 4) (ls : List (Fin 16)), runChiral4 i 0 ls ≤ (ls.length : ℤ) * 5 + 9) := by
  refine ⟨?_, ?_⟩
  · intro i ls
    rw [chiral3_run_eq]
    exact Core.chiral3_anytime i ls
  · intro i ls
    rw [chiral4_run_eq]
    exact Core.chiral4_anytime i ls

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
  refine ⟨?_, ?_⟩
  · intro n m t hn p₀ p μ hp₀ hp hμ
    exact Core.clock_wall hn (toRow p₀ hp₀)
      (fun u s => toRow (p u s) (hp u s))
      (fun u i => toRow (μ u i) (hμ u i))
  · intro n m k T hk hsize p μ hp hμ
    exact Core.stationary_wall hk hsize
      (fun s => toRow (p s) (hp s))
      (fun t i => toRow (μ t i) (hμ t i))

end FiniteMemoryRegret
