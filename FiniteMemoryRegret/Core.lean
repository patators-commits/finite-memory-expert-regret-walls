module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace FiniteMemoryRegret.Core
noncomputable section

/- ================================================================
   I. Конечные распределения и масса множества экспертов
   ================================================================ -/

structure Row (n : ℕ) where
  w : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def mass {n : ℕ} (p : Row n) (s : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, p.w i

theorem mass_le_one {n : ℕ} (p : Row n)
    (s : Finset (Fin n)) :
    mass p s ≤ 1 := by
  unfold mass
  rw [← p.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s)
    (fun i _ _ => p.nonneg i)

theorem coord_le_one {n : ℕ} (p : Row n) (i : Fin n) :
    p.w i ≤ 1 := by
  simpa [mass] using mass_le_one p {i}

theorem pair_le_one {n : ℕ} (p : Row n)
    {i j : Fin n} (h : i ≠ j) :
    p.w i + p.w j ≤ 1 := by
  simpa [mass, h] using mass_le_one p {i, j}

theorem triple_sum (p : Row 3) :
    p.w 0 + p.w 1 + p.w 2 = 1 := by
  simpa [Fin.sum_univ_three, add_assoc] using p.total

theorem triple_distinct (p : Row 3)
    {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    p.w i + p.w j + p.w k = 1 := by
  have hu : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hij, hik, hjk]
  have h := p.total
  rw [← hu] at h
  simpa [hij, hik, hjk, add_assoc] using h

def point {n : ℕ} (i : Fin n) : Row n where
  w j := if j = i then 1 else 0
  nonneg j := by
    split <;> norm_num
  total := by
    simp

def uniform (n : ℕ) (hn : 0 < n) : Row n where
  w _ := 1 / (n : ℝ)
  nonneg _ := by positivity
  total := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_self hn']

theorem mass_compl {n : ℕ} (p : Row n)
    (s : Finset (Fin n)) :
    mass p sᶜ = 1 - mass p s := by
  have h : mass p s + mass p sᶜ = 1 := by
    unfold mass
    rw [Finset.sum_add_sum_compl]
    exact p.total
  rw [← h, add_sub_cancel_left]

private theorem casesFin2 :
    ∀ i : Fin 2, i = 0 ∨ i = 1 := by
  decide

private theorem casesFin3 :
    ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
  decide

private theorem fin_image_card {n : ℕ} {S : Type}
    [DecidableEq S] (f : Fin n → S)
    (hf : Function.Injective f) :
    (Finset.univ.image f).card = n := by
  rw [Finset.card_image_of_injective _ hf,
    Finset.card_univ, Fintype.card_fin]

private theorem fin_surjective {n : ℕ}
    (f : Fin n → Fin n) (hf : Function.Injective f) :
    Function.Surjective f := by
  have hu : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [fin_image_card f hf, Fintype.card_fin]
  intro j
  have hj : j ∈ Finset.univ.image f := by
    rw [hu]
    exact Finset.mem_univ _
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
  exact ⟨i, hi⟩

/- ================================================================
   II. Скрытое состояние и нижняя стена с часами
   ================================================================ -/

def hit {n m : ℕ} (p : Fin m → Row n)
    (μ : Row m) (i : Fin n) : ℝ :=
  ∑ s, μ.w s * (p s).w i

theorem hit_le_envelope {n m : ℕ}
    (p : Fin m → Row n) (μ : Row m) (i : Fin n) :
    hit p μ i ≤ ∑ s, (p s).w i := by
  unfold hit
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_of_le_one_left
    ((p s).nonneg i) (coord_le_one μ s)

theorem hit_le_constant {n m : ℕ}
    (p : Fin m → Row n) (μ : Row m)
    (i : Fin n) (b : ℝ)
    (h : ∀ s, (p s).w i ≤ b) :
    hit p μ i ≤ b := by
  calc
    hit p μ i ≤ ∑ s, μ.w s * b := by
      unfold hit
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (h s) (μ.nonneg s)
    _ = b := by
      rw [← Finset.sum_mul, μ.total, one_mul]

theorem envelope_budget {n m : ℕ}
    (p : Fin m → Row n)
    (μ : Fin n → Row m) :
    (∑ i, hit p (μ i) i) ≤ (m : ℝ) := by
  calc
    (∑ i, hit p (μ i) i)
        ≤ ∑ i, ∑ s, (p s).w i := by
          exact Finset.sum_le_sum
            (fun i _ => hit_le_envelope p (μ i) i)
    _ = (m : ℝ) := by
      rw [Finset.sum_comm]
      simp only [Row.total, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]

theorem exists_below_mean {n : ℕ}
    (hn : 0 < n) (f : Fin n → ℝ) (b : ℝ)
    (h : (∑ i, f i) ≤ (n : ℝ) * b) :
    ∃ i, f i ≤ b := by
  by_contra hbad
  simp only [not_exists, not_le] at hbad
  let i₀ : Fin n := ⟨0, hn⟩
  have hlt : (∑ _i : Fin n, b) < ∑ i, f i := by
    apply Finset.sum_lt_sum
    · intro i _
      exact (hbad i).le
    · exact ⟨i₀, Finset.mem_univ i₀, hbad i₀⟩
  simp only [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge h) hlt

/--
T = t + 1.
p₀ is the common first-round marginal.
μ u i may depend on the attacked expert i.
-/
theorem clock_wall {n m t : ℕ}
    (hn : 0 < n)
    (p₀ : Row n)
    (p : Fin t → Fin m → Row n)
    (μ : Fin t → Fin n → Row m) :
    ∃ i : Fin n,
      1 - 1 / (n : ℝ) +
        (t : ℝ) * (1 - (m : ℝ) / n)
      ≤ (t : ℝ) + 1 -
        (p₀.w i + ∑ u, hit (p u) (μ u i) i) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let f : Fin n → ℝ :=
    fun i => p₀.w i + ∑ u, hit (p u) (μ u i) i
  have hsum :
      (∑ i, f i) ≤
        (n : ℝ) * ((1 + (t : ℝ) * m) / n) := by
    calc
      (∑ i, f i)
          = 1 + ∑ u, ∑ i, hit (p u) (μ u i) i := by
              unfold f
              rw [Finset.sum_add_distrib, p₀.total,
                Finset.sum_comm]
      _ ≤ 1 + ∑ _u : Fin t, (m : ℝ) := by
            exact add_le_add le_rfl
              (Finset.sum_le_sum
                (fun u _ => envelope_budget (p u) (μ u)))
      _ = (n : ℝ) * ((1 + (t : ℝ) * m) / n) := by
            simp only [Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn']
  obtain ⟨i, hi⟩ := exists_below_mean hn f
    ((1 + (t : ℝ) * m) / n) hsum
  refine ⟨i, ?_⟩
  unfold f at hi
  have hid :
      1 - 1 / (n : ℝ) + (t : ℝ) * (1 - (m : ℝ) / n)
        = (t : ℝ) + 1 - (1 + (t : ℝ) * m) / n := by
    simp only [div_eq_mul_inv]
    ring
  rw [hid]
  exact sub_le_sub le_rfl hi

/- ================================================================
   III. Стационарное покрытие и принцип Дирихле
   ================================================================ -/

def fiber {n m : ℕ} (f : Fin n → Fin m)
    (s : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => f i = s)

theorem fiber_total {n m : ℕ} (f : Fin n → Fin m) :
    ∑ s, (fiber f s).card = n := by
  have h (s : Fin m) :
      (fiber f s).card =
        ∑ i : Fin n, (if f i = s then 1 else 0) := by
    rw [← Finset.sum_filter]
    simp [fiber]
  calc
    (∑ s, (fiber f s).card)
        = ∑ s : Fin m, ∑ i : Fin n,
            (if f i = s then 1 else 0) := by
              exact Finset.sum_congr rfl (fun s _ => h s)
    _ = ∑ i : Fin n, ∑ s : Fin m,
          (if f i = s then 1 else 0) := by
              rw [Finset.sum_comm]
    _ = n := by simp

theorem stationary_hole {n m k : ℕ}
    (hk : 0 < k)
    (hsize : (k - 1) * m < n)
    (p : Fin m → Row n) :
    ∃ i : Fin n, ∀ s, (p s).w i ≤ 1 / (k : ℝ) := by
  by_contra hall
  simp only [not_exists, not_forall, not_le] at hall
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hall
  have small (s : Fin m) :
      (fiber f s).card ≤ k - 1 := by
    by_contra hbad
    have hc : k ≤ (fiber f s).card := by omega
    have hpos : 0 < (fiber f s).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hgt (j : Fin n) (hj : j ∈ fiber f s) :
        1 / (k : ℝ) < (p s).w j := by
      have he : f j = s := by
        simpa [fiber] using hj
      rw [← he]
      exact hf j
    have hsum :
        (∑ _j ∈ fiber f s, 1 / (k : ℝ)) <
          ∑ j ∈ fiber f s, (p s).w j := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact (hgt j hj).le
      · exact ⟨i, hi, hgt i hi⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hsum
    have hc' : (k : ℝ) ≤ ((fiber f s).card : ℝ) := by
      exact_mod_cast hc
    have hk' : (0 : ℝ) < k := by positivity
    have hlo :
        1 ≤ ((fiber f s).card : ℝ) / (k : ℝ) := by
      apply (le_div_iff₀ hk').2
      simpa only [one_mul] using hc'
    have hup := mass_le_one (p s) (fiber f s)
    unfold mass at hup
    exact (not_lt_of_ge (hup.trans hlo)) hsum
  have hs : n ≤ (k - 1) * m := by
    calc
      n = ∑ s, (fiber f s).card := (fiber_total f).symm
      _ ≤ ∑ _s : Fin m, (k - 1) := by
        exact Finset.sum_le_sum (fun s _ => small s)
      _ = (k - 1) * m := by
        simp [smul_eq_mul, Nat.mul_comm]
  exact (not_le_of_gt hsize) hs

theorem stationary_wall {n m k T : ℕ}
    (hk : 0 < k)
    (hsize : (k - 1) * m < n)
    (p : Fin m → Row n)
    (μ : Fin T → Fin n → Row m) :
    ∃ i : Fin n,
      (T : ℝ) * (1 - 1 / (k : ℝ)) ≤
        ∑ t, (1 - hit p (μ t i) i) := by
  obtain ⟨i, hi⟩ := stationary_hole hk hsize p
  refine ⟨i, ?_⟩
  calc
    (T : ℝ) * (1 - 1 / (k : ℝ))
        = ∑ _t : Fin T, (1 - 1 / (k : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ t, (1 - hit p (μ t i) i) := by
      apply Finset.sum_le_sum
      intro t _
      exact sub_le_sub le_rfl
        (hit_le_constant p (μ t i) i _ hi)

theorem final_response_upper {n : ℕ}
    (q : Row n) (D : Finset (Fin n)) (i : Fin n) :
    mass q D - (if i ∈ D then (1 : ℝ) else 0)
      ≤ 1 - q.w i := by
  by_cases hi : i ∈ D
  · rw [if_pos hi]
    linarith only [mass_le_one q D, coord_le_one q i]
  · rw [if_neg hi, sub_zero]
    have h := mass_le_one q (insert i D)
    unfold mass at h ⊢
    rw [Finset.sum_insert hi] at h
    linarith only [h]

theorem one_state_upper {n : ℕ}
    (hn : 0 < n) (D : Finset (Fin n)) (i : Fin n) :
    mass (uniform n hn) D -
        (if i ∈ D then (1 : ℝ) else 0)
      ≤ 1 - 1 / (n : ℝ) := by
  exact final_response_upper (uniform n hn) D i

/- ================================================================
   IV. Наблюдаемое состояние и смешанный компаратор
   ================================================================ -/

/--
The adversary fixes a comparator distribution q.
After observing s it chooses a binary loss set D.
-/
def Forces {n m : ℕ} (p : Fin m → Row n) (r : ℝ) : Prop :=
  ∃ q : Row n, ∀ s : Fin m, ∃ D : Finset (Fin n),
    r ≤ mass (p s) D - mass q D

theorem weak_expert_attack {n m : ℕ}
    (p : Fin m → Row n) (i : Fin n) (b : ℝ)
    (h : ∀ s, (p s).w i ≤ b) :
    Forces p (1 - b) := by
  refine ⟨point i, ?_⟩
  intro s
  refine ⟨({i} : Finset (Fin n))ᶜ, ?_⟩
  rw [mass_compl, mass_compl]
  simpa [mass, point] using
    (sub_le_sub (le_refl (1 : ℝ)) (h s))

theorem observed_wall {n m : ℕ}
    (hn : 0 < n) (hm : m ≤ n)
    (p : Fin m → Row n) :
    Forces p ((1 - 1 / (n : ℝ)) / 2) := by
  let b : ℝ := (1 + 1 / (n : ℝ)) / 2
  by_cases h : ∃ i, ∀ s, (p s).w i ≤ b
  · obtain ⟨i, hi⟩ := h
    have h' := weak_expert_attack p i b hi
    have he : 1 - b = (1 - 1 / (n : ℝ)) / 2 := by
      unfold b
      ring
    rw [he] at h'
    exact h'
  · simp only [not_exists, not_forall, not_le] at h
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
    have hb : (1 : ℝ) / 2 ≤ b := by
      unfold b
      have hp : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith only [hp]
    have hinj : Function.Injective f := by
      intro i j he
      by_contra hij
      have hpair := pair_le_one (p (f i)) hij
      have hj := hf j
      rw [← he] at hj
      linarith only [hb, hf i, hj, hpair]
    have hnm : n ≤ m := by
      have hc := Finset.card_le_univ (Finset.univ.image f)
      rw [fin_image_card f hinj, Fintype.card_fin] at hc
      exact hc
    have heq : m = n := Nat.le_antisymm hm hnm
    subst m
    have hsurj : Function.Surjective f :=
      fin_surjective f hinj
    refine ⟨uniform n hn, ?_⟩
    intro s
    obtain ⟨i, rfl⟩ := hsurj s
    refine ⟨{i}, ?_⟩
    simp only [mass, Finset.sum_singleton]
    change (1 - 1 / (n : ℝ)) / 2 ≤
      (p (f i)).w i - 1 / (n : ℝ)
    have hi := hf i
    unfold b at hi
    linarith only [hi]

/- ================================================================
   V. Точное двухшаговое наблюдаемое покрытие
   ================================================================ -/

def Covers {n : ℕ} {S : Type}
    (p : Row n) (q : S → Row n) (r : ℝ) : Prop :=
  (∀ i, ∃ s, 2 - p.w i - (q s).w i ≤ r) ∧
  (∀ i, ∃ s, ∀ j, j ≠ i →
    1 + p.w i - (q s).w j ≤ r) ∧
  (∃ s, ∀ i, 1 - (q s).w i ≤ r)

theorem final_response_lower {n : ℕ}
    (q : Row n) (i : Fin n) :
    mass q {i}ᶜ - (if i ∈ ({i} : Finset (Fin n))ᶜ
      then (1 : ℝ) else 0) = 1 - q.w i := by
  rw [mass_compl]
  simp [mass]

theorem three_indices :
    ∀ i : Fin 3, ∃ j k : Fin 3,
      i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  decide

theorem third_index :
    ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  decide

theorem observed_two_lower
    (p : Row 2) (q : Fin 2 → Row 2) (r : ℝ)
    (h : Covers p q r) :
    2 / 3 ≤ r := by
  obtain ⟨hs, _, ht⟩ := h
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  obtain ⟨t, ht'⟩ := ht
  have hp : p.w 0 + p.w 1 = 1 := by
    simpa [Fin.sum_univ_two] using p.total
  have hq (s : Fin 2) : (q s).w 0 + (q s).w 1 = 1 := by
    simpa [Fin.sum_univ_two] using (q s).total
  have hpigeon :
      ∀ x y z : Fin 2, x = y ∨ x = z ∨ y = z := by
    decide
  rcases hpigeon t a b with he | he | he
  · subst t
    linarith only [ha, hb, hp, ht' 1, hq a,
      coord_le_one (q b) 1]
  · subst t
    linarith only [ha, hb, hp, ht' 0, hq b,
      coord_le_one (q a) 0]
  · subst b
    linarith only [ha, hb, hp, hq a]

def start2 : Row 2 where
  w := ![2 / 3, 1 / 3]
  nonneg := by
    intro i
    rcases casesFin2 i with rfl | rfl <;> norm_num
  total := by
    norm_num [Fin.sum_univ_two]

def rows2 : Fin 2 → Row 2 :=
  ![start2, point 1]

theorem observed_two_upper :
    Covers start2 rows2 (2 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨i, ?_⟩
    rcases casesFin2 i with rfl | rfl <;>
      norm_num [rows2, start2, point]
  · intro i
    refine ⟨(![1, 0] : Fin 2 → Fin 2) i, ?_⟩
    intro j hj
    rcases casesFin2 i with rfl | rfl <;>
      rcases casesFin2 j with rfl | rfl <;>
      first
      | exact (hj rfl).elim
      | norm_num [rows2, start2, point]
  · refine ⟨0, ?_⟩
    intro i
    rcases casesFin2 i with rfl | rfl <;>
      norm_num [rows2, start2]

theorem observed_three_lower
    (p : Row 3) (q : Fin 3 → Row 3) (r : ℝ)
    (h : Covers p q r) :
    1 ≤ r := by
  by_contra hbad
  have hr : r < 1 := lt_of_not_ge hbad
  obtain ⟨hs, hp, _⟩ := h
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hs
  have finj : Function.Injective f := by
    intro i j he
    by_contra hij
    have hj := hf j
    rw [← he] at hj
    linarith only [hr, hf i, hj, pair_le_one p hij,
      pair_le_one (q (f i)) hij]
  have fsurj := fin_surjective f finj
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image Finset.univ p.w
      ⟨0, Finset.mem_univ _⟩
  obtain ⟨s, hs'⟩ := hp k
  obtain ⟨j, rfl⟩ := fsurj s
  obtain ⟨i, hij, hik⟩ := third_index j k
  have hmax : p.w j ≤ p.w k := hk j (Finset.mem_univ _)
  have hpair := pair_le_one (q (f j)) hij
  linarith only [hr, hmax, hpair, hf j, hs' i hik]

def row84 (a b c : ℕ) (h : a + b + c = 84) : Row 3 where
  w := ![(a : ℝ) / 84, (b : ℝ) / 84, (c : ℝ) / 84]
  nonneg := by
    intro i
    rcases casesFin3 i with rfl | rfl | rfl
    · change 0 ≤ (a : ℝ) / 84
      positivity
    · change 0 ≤ (b : ℝ) / 84
      positivity
    · change 0 ≤ (c : ℝ) / 84
      positivity
  total := by
    have h' : (a : ℝ) + b + c = 84 := by
      exact_mod_cast h
    norm_num [Fin.sum_univ_three] <;>
      linarith only [h']

def start3 : Row 3 :=
  row84 28 28 28 (by decide)

def rows3 : Fin 3 → Row 3 :=
  ![row84 56 28 0 (by decide),
    row84 0 56 28 (by decide),
    row84 28 0 56 (by decide)]

theorem observed_three_upper :
    Covers start3 rows3 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨i, ?_⟩
    rcases casesFin3 i with rfl | rfl | rfl <;>
      norm_num [start3, rows3, row84]
  · intro i
    refine ⟨(![1, 2, 0] : Fin 3 → Fin 3) i, ?_⟩
    intro j hj
    rcases casesFin3 i with rfl | rfl | rfl <;>
      rcases casesFin3 j with rfl | rfl | rfl <;>
      first
      | exact (hj rfl).elim
      | norm_num [start3, rows3, row84]
  · refine ⟨0, ?_⟩
    intro i
    exact sub_le_self _ ((rows3 0).nonneg i)

/- ================================================================
   VI. Точная граница 6/7 для шести наблюдаемых состояний
   ================================================================ -/

private theorem card_seven_of_disjoint_images
    {S : Type} [Fintype S]
    (f g : Fin 3 → S) (t : S)
    (fi : Function.Injective f)
    (gi : Function.Injective g)
    (fg : ∀ i j, f i ≠ g j)
    (ft : ∀ i, f i ≠ t)
    (gt : ∀ i, g i ≠ t) :
    7 ≤ Fintype.card S := by
  classical
  let A : Finset S := Finset.univ.image f
  let B : Finset S := Finset.univ.image g
  have hA : A.card = 3 := fin_image_card f fi
  have hB : B.card = 3 := fin_image_card g gi
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    exact fg i j (hi.trans hj.symm)
  have hdt : Disjoint (A ∪ B) ({t} : Finset S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxt
    have he : x = t := Finset.mem_singleton.mp hxt
    subst x
    rcases Finset.mem_union.mp hx with ha | hb
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      exact ft i hi
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
      exact gt i hi
  have hc := Finset.card_le_univ ((A ∪ B) ∪ {t})
  rw [Finset.card_union_of_disjoint hdt,
    Finset.card_union_of_disjoint hd,
    hA, hB, Finset.card_singleton] at hc
  exact hc

theorem seven_rows_required {S : Type} [Fintype S]
    (p : Row 3) (q : S → Row 3) (r : ℝ)
    (h : Covers p q r) (hr : r < 6 / 7) :
    7 ≤ Fintype.card S := by
  obtain ⟨hs, hp, ht⟩ := h
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hs
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hp
  obtain ⟨t, ht'⟩ := ht

  have top (i : Fin 3) : p.w i < 5 / 14 := by
    obtain ⟨j, k, hij, hik, hjk⟩ := three_indices i
    linarith only [hr, hg i j hij.symm, hg i k hik.symm,
      pair_le_one (q (g i)) hjk]

  have bot (i : Fin 3) : 2 / 7 < p.w i := by
    obtain ⟨j, k, hij, hik, hjk⟩ := three_indices i
    linarith only [top j, top k, triple_distinct p hij hik hjk]

  have sf (i : Fin 3) : 11 / 14 < (q (f i)).w i := by
    linarith only [hr, hf i, top i]

  have sg (i j : Fin 3) (hji : j ≠ i) :
      3 / 7 < (q (g i)).w j := by
    linarith only [hr, hg i j hji, bot i]

  have sgsmall (i : Fin 3) : (q (g i)).w i < 1 / 7 := by
    obtain ⟨j, k, hij, hik, hjk⟩ := three_indices i
    linarith only [sg i j hij.symm, sg i k hik.symm,
      triple_distinct (q (g i)) hij hik hjk]

  have st (i : Fin 3) : 1 / 7 < (q t).w i := by
    linarith only [hr, ht' i]

  have stsmall (i : Fin 3) : (q t).w i < 5 / 7 := by
    obtain ⟨j, k, hij, hik, hjk⟩ := three_indices i
    linarith only [st j, st k,
      triple_distinct (q t) hij hik hjk]

  have fi : Function.Injective f := by
    intro i j he
    by_contra hij
    have hj := sf j
    rw [← he] at hj
    linarith only [sf i, hj, pair_le_one (q (f i)) hij]

  have gi : Function.Injective g := by
    intro i j he
    by_contra hij
    have hj := sg j i hij
    rw [← he] at hj
    linarith only [hj, sgsmall i]

  have fg (i j : Fin 3) : f i ≠ g j := by
    intro he
    obtain ⟨k, hki, hkj⟩ := third_index i j
    have hk := sg j k hkj
    rw [← he] at hk
    linarith only [hk, sf i, pair_le_one (q (f i)) hki]

  have ft (i : Fin 3) : f i ≠ t := by
    intro he
    have hi := sf i
    rw [he] at hi
    linarith only [hi, stsmall i]

  have gt (i : Fin 3) : g i ≠ t := by
    intro he
    have hi := sgsmall i
    rw [he] at hi
    linarith only [hi, st i]

  exact card_seven_of_disjoint_images f g t fi gi fg ft gt

theorem observed_six_lower {S : Type} [Fintype S]
    (hS : Fintype.card S ≤ 6)
    (p : Row 3) (q : S → Row 3) (r : ℝ)
    (h : Covers p q r) :
    6 / 7 ≤ r := by
  by_contra hbad
  have hr : r < 6 / 7 := lt_of_not_ge hbad
  have h7 := seven_rows_required p q r h hr
  omega

def start6 : Row 3 :=
  row84 24 30 30 (by decide)

def rows6 : Bool × Fin 3 → Row 3
  | (false, i) => point i
  | (true, i) =>
    (![row84 12 36 36 (by decide),
       row84 42 0 42 (by decide),
       row84 42 42 0 (by decide)] : Fin 3 → Row 3) i

theorem observed_six_upper :
    Covers start6 rows6 (6 / 7) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨(false, i), ?_⟩
    rcases casesFin3 i with rfl | rfl | rfl <;>
      norm_num [start6, rows6, row84, point]
  · intro i
    refine ⟨(true, i), ?_⟩
    intro j hj
    rcases casesFin3 i with rfl | rfl | rfl <;>
      rcases casesFin3 j with rfl | rfl | rfl <;>
      first
      | exact (hj rfl).elim
      | norm_num [start6, rows6, row84]
  · refine ⟨(true, 0), ?_⟩
    intro i
    rcases casesFin3 i with rfl | rfl | rfl <;>
      norm_num [rows6, row84]

theorem finite_bit_separation :
    (∀ p : Row 3, ∀ q : Fin 3 → Row 3, ∀ r : ℝ,
      Covers p q r → 1 ≤ r) ∧
    Covers start3 rows3 1 ∧
    (∀ p : Row 3, ∀ q : Bool × Fin 3 → Row 3, ∀ r : ℝ,
      Covers p q r → 6 / 7 ≤ r) ∧
    Covers start6 rows6 (6 / 7) ∧
    (6 / 7 : ℝ) < 1 := by
  refine ⟨observed_three_lower, observed_three_upper,
    ?_, observed_six_upper, by norm_num⟩
  intro p q r h
  have hc : Fintype.card (Bool × Fin 3) ≤ 6 := by
    norm_num
  exact observed_six_lower hc p q r h

/- ================================================================
   VII. Две скрытые координаты и аффинная стена T = 4
   ================================================================ -/

abbrev Prob := {x : ℝ // 0 ≤ x ∧ x ≤ 1}

structure Line where
  a : ℝ
  b : ℝ

def Line.eval (f : Line) (x : ℝ) : ℝ :=
  f.a + x * f.b

def Line.diff (f g : Line) : Line :=
  ⟨f.a - g.a, f.b - g.b⟩

theorem Line.diff_eval (f g : Line) (x : ℝ) :
    (f.diff g).eval x = f.eval x - g.eval x := by
  change f.a - g.a + x * (f.b - g.b) =
    (f.a + x * f.b) - (g.a + x * g.b)
  ring

structure BinaryKernel where
  left : Prob
  right : Prob

def BinaryKernel.line (k : BinaryKernel) : Line :=
  ⟨k.left.val, k.right.val - k.left.val⟩

theorem BinaryKernel.bounds (k : BinaryKernel) (x : Prob) :
    0 ≤ k.line.eval x.val ∧ k.line.eval x.val ≤ 1 := by
  have h0 := x.property.1
  have h1 := sub_nonneg.mpr x.property.2
  have he :
      k.line.eval x.val =
        (1 - x.val) * k.left.val + x.val * k.right.val := by
    change k.left.val + x.val * (k.right.val - k.left.val) =
      (1 - x.val) * k.left.val + x.val * k.right.val
    ring
  rw [he]
  constructor
  · exact add_nonneg
      (mul_nonneg h1 k.left.property.1)
      (mul_nonneg h0 k.right.property.1)
  · calc
      (1 - x.val) * k.left.val + x.val * k.right.val
          ≤ (1 - x.val) * 1 + x.val * 1 := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left k.left.property.2 h1)
              (mul_le_mul_of_nonneg_left k.right.property.2 h0)
      _ = 1 := by ring

def averagedTransition (p k₀ k₁ : ℝ) : ℝ :=
  p * k₀ + (1 - p) * k₁

theorem action_averaging
    (x p₀ p₁ a b c d : ℝ) :
    (1 - x) * averagedTransition p₀ a b +
      x * averagedTransition p₁ c d =
    (Line.mk (averagedTransition p₀ a b)
      (averagedTransition p₁ c d -
        averagedTransition p₀ a b)).eval x := by
  simp only [Line.eval]
  ring

theorem affine_no_peak
    (F G : Line) (x y w : ℝ)
    (hxy : F.eval x < F.eval y)
    (hyw : F.eval y < F.eval w)
    (hgx : G.eval x < G.eval y)
    (hgw : G.eval w < G.eval y) :
    False := by
  have h₁ := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hgw)
  have h₂ := mul_pos (sub_pos.mpr hyw) (sub_pos.mpr hgx)
  have hid :
      (F.eval y - F.eval x) * (G.eval y - G.eval w) +
      (F.eval w - F.eval y) * (G.eval y - G.eval x) = 0 := by
    unfold Line.eval
    ring
  exact (ne_of_gt (add_pos h₁ h₂)) hid

/--
The eight leaves are
++++, ++-+, --+-, ----, +-++, +---, -+++, -+--.
-/
theorem hidden_four_obstruction
    (a b c : ℝ)
    (F U V : BinaryKernel)
    (x y z w : Prob)
    (h₁ : a + b + F.line.eval x.val + U.line.eval x.val < 7/8)
    (h₂ : a + b - F.line.eval x.val + V.line.eval x.val < 7/8)
    (h₃ : -a - c + F.line.eval w.val -
      U.line.eval w.val + 2 < 7/8)
    (h₄ : -a - c - F.line.eval w.val -
      V.line.eval w.val + 4 < 7/8)
    (h₅ : a - b + F.line.eval y.val + U.line.eval y.val < 7/8)
    (h₆ : a - b - F.line.eval y.val -
      V.line.eval y.val + 2 < 7/8)
    (h₇ : -a + c + F.line.eval z.val + U.line.eval z.val < 7/8)
    (h₈ : -a + c - F.line.eval z.val -
      V.line.eval z.val + 2 < 7/8) :
    False := by
  let X : ℝ := 7/8 - (a + b)
  let Y : ℝ := 7/8 - (a - b) - 1/2
  let Z : ℝ := 7/8 - (-a + c) - 1/2
  let W : ℝ := 7/8 - (-a - c) - 2

  have hsum : X + Y + Z + W = 1/2 := by
    unfold X Y Z W
    ring

  have hx : F.line.eval x.val < X := by
    unfold X
    linarith only [h₁, (U.bounds x).1]

  have hw : 1 - F.line.eval w.val < W := by
    unfold W
    linarith only [h₄, (V.bounds w).2]

  have hX : 0 < X :=
    lt_of_le_of_lt (F.bounds x).1 hx

  have hW : 0 < W :=
    lt_of_le_of_lt (sub_nonneg.mpr (F.bounds w).2) hw

  have hZ : 0 < Z := by
    unfold Z
    linarith only [h₇, h₈, (U.bounds z).1, (V.bounds z).2]

  have hy₁ : 1/2 - Y < F.line.eval y.val := by
    unfold Y
    linarith only [h₆, (V.bounds y).2]

  have hy₂ : F.line.eval y.val < 1/2 + Y := by
    unfold Y
    linarith only [h₅, (U.bounds y).1]

  have hxy : F.line.eval x.val < F.line.eval y.val := by
    linarith only [hsum, hx, hy₁, hZ, hW]

  have hyw : F.line.eval y.val < F.line.eval w.val := by
    linarith only [hsum, hw, hy₂, hX, hZ]

  let G : Line := V.line.diff U.line

  have gx : G.eval x.val < 2 * X := by
    unfold G X
    rw [Line.diff_eval]
    linarith only [h₁, h₂, (U.bounds x).1]

  have gw : G.eval w.val < 2 * W := by
    unfold G W
    rw [Line.diff_eval]
    linarith only [h₃, h₄, (V.bounds w).2]

  have gy : 1 - 2 * Y < G.eval y.val := by
    unfold G Y
    rw [Line.diff_eval]
    linarith only [h₅, h₆]

  have hgx : G.eval x.val < G.eval y.val := by
    linarith only [hsum, gx, gy, hZ, hW]

  have hgw : G.eval w.val < G.eval y.val := by
    linarith only [hsum, gw, gy, hX, hZ]

  exact affine_no_peak F.line G x.val y.val w.val
    hxy hyw hgx hgw

structure HiddenFour where
  first : Prob
  secondPlus : Prob
  secondMinus : Prob
  posterior : Bool → Bool → Prob
  third : BinaryKernel
  fourthPlus : BinaryKernel
  fourthMinus : BinaryKernel

def direction (b : Bool) : ℝ :=
  if b then 1 else -1

def score4 (A : HiddenFour) (i j k l : Bool) : ℝ :=
  let s := (A.posterior i j).val
  let p₂ := if i then A.secondPlus.val else A.secondMinus.val
  let p₄ := if k then A.fourthPlus.line.eval s
    else A.fourthMinus.line.eval s
  direction i * A.first.val +
    direction j * p₂ +
    direction k * A.third.line.eval s +
    direction l * p₄ +
    max (-(direction i + direction j +
      direction k + direction l)) 0

theorem hidden_four_wall (A : HiddenFour) :
    ∃ i j k l : Bool, 7 / 8 ≤ score4 A i j k l := by
  by_contra h
  simp only [not_exists, not_le] at h
  have h₁ := h true true true true
  have h₂ := h true true false true
  have h₃ := h false false true false
  have h₄ := h false false false false
  have h₅ := h true false true true
  have h₆ := h true false false false
  have h₇ := h false true true true
  have h₈ := h false true false false
  norm_num [score4, direction, max_def] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  apply hidden_four_obstruction
    A.first.val A.secondPlus.val A.secondMinus.val
    A.third A.fourthPlus A.fourthMinus
    (A.posterior true true)
    (A.posterior true false)
    (A.posterior false true)
    (A.posterior false false)
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]
  · linarith only [h₅]
  · linarith only [h₆]
  · linarith only [h₇]
  · linarith only [h₈]

/- ================================================================
   VIII. Полная память. Точный шаг Беллмана для двух экспертов
   ================================================================ -/

def bell (x y z : ℚ) : ℚ :=
  max z (max x (max (y - 1) ((x + y) / 2)))

def roundCost (x y z p : ℚ) : ℚ :=
  max z (max (p + x) (-p + y))

theorem bell_lower (x y z p : ℚ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    bell x y z ≤ roundCost x y z p := by
  let r := roundCost x y z p
  have hr : max z (max (p + x) (-p + y)) ≤ r := le_rfl
  simp only [max_le_iff] at hr
  obtain ⟨hz, hx, hy⟩ := hr
  change max z (max x (max (y - 1) ((x + y) / 2))) ≤ r
  refine max_le hz (max_le ?_ (max_le ?_ ?_))
  · linarith only [hx, hp]
  · linarith only [hy, hp']
  · linarith only [hx, hy]

theorem bell_attained (x y z : ℚ) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧
      roundCost x y z p ≤ bell x y z := by
  let r := bell x y z
  have hr :
      max z (max x (max (y - 1) ((x + y) / 2))) ≤ r :=
    le_rfl
  simp only [max_le_iff] at hr
  obtain ⟨hz, hx, hy, hm⟩ := hr
  refine ⟨max 0 (y - r), le_max_left _ _, ?_, ?_⟩
  · apply max_le
    · norm_num
    · linarith only [hy]
  · change max z (max (max 0 (y - r) + x)
      (-(max 0 (y - r)) + y)) ≤ r
    refine max_le hz (max_le ?_ ?_)
    · apply (le_sub_iff_add_le).mp
      apply max_le
      · linarith only [hx]
      · linarith only [hm]
    · have h := le_max_right (0 : ℚ) (y - r)
      linarith only [h]

def full : ℕ → ℤ → ℚ
  | 0, d => max (-(d : ℚ)) 0
  | t + 1, d =>
      bell (full t (d + 1))
        (full t (d - 1)) (full t d)

private theorem full_one_zero : full 1 0 = 1/2 := by
  norm_num [full, bell, max_def]

private theorem full_one_pos : full 1 1 = 0 := by
  norm_num [full, bell, max_def]

private theorem full_one_neg : full 1 (-1) = 1 := by
  norm_num [full, bell, max_def]

private theorem full_one_pos_two : full 1 2 = 0 := by
  norm_num [full, bell, max_def]

private theorem full_one_neg_two : full 1 (-2) = 2 := by
  norm_num [full, bell, max_def]

private theorem full_one_pos_three : full 1 3 = 0 := by
  norm_num [full, bell, max_def]

private theorem full_one_neg_three : full 1 (-3) = 3 := by
  norm_num [full, bell, max_def]

theorem full_two : full 2 0 = 1/2 := by
  change bell (full 1 1) (full 1 (-1)) (full 1 0) = 1/2
  rw [full_one_pos, full_one_neg, full_one_zero]
  norm_num [bell, max_def]

private theorem full_two_pos : full 2 1 = 1/4 := by
  change bell (full 1 2) (full 1 0) (full 1 1) = 1/4
  rw [full_one_pos_two, full_one_zero, full_one_pos]
  norm_num [bell, max_def]

private theorem full_two_neg : full 2 (-1) = 5/4 := by
  change bell (full 1 0) (full 1 (-2)) (full 1 (-1)) = 5/4
  rw [full_one_zero, full_one_neg_two, full_one_neg]
  norm_num [bell, max_def]

private theorem full_two_pos_two : full 2 2 = 0 := by
  change bell (full 1 3) (full 1 1) (full 1 2) = 0
  rw [full_one_pos_three, full_one_pos, full_one_pos_two]
  norm_num [bell, max_def]

private theorem full_two_neg_two : full 2 (-2) = 2 := by
  change bell (full 1 (-1)) (full 1 (-3)) (full 1 (-2)) = 2
  rw [full_one_neg, full_one_neg_three, full_one_neg_two]
  norm_num [bell, max_def]

theorem full_three : full 3 0 = 3/4 := by
  change bell (full 2 1) (full 2 (-1)) (full 2 0) = 3/4
  rw [full_two_pos, full_two_neg, full_two]
  norm_num [bell, max_def]

private theorem full_three_pos : full 3 1 = 1/4 := by
  change bell (full 2 2) (full 2 0) (full 2 1) = 1/4
  rw [full_two_pos_two, full_two, full_two_pos]
  norm_num [bell, max_def]

private theorem full_three_neg : full 3 (-1) = 5/4 := by
  change bell (full 2 0) (full 2 (-2)) (full 2 (-1)) = 5/4
  rw [full_two, full_two_neg_two, full_two_neg]
  norm_num [bell, max_def]

theorem full_four : full 4 0 = 3/4 := by
  change bell (full 3 1) (full 3 (-1)) (full 3 0) = 3/4
  rw [full_three_pos, full_three_neg, full_three]
  norm_num [bell, max_def]

theorem strict_hidden_gap :
    full 4 0 < 7/8 := by
  rw [full_four]
  norm_num

/- ================================================================
   IX. Телескопическое ядро сертификатов Беллмана
   ================================================================ -/

structure Machine (S I L : Type) where
  step : S → L → S
  excess : S → L → I → ℤ
  phi : S → I → ℤ
  rate : ℤ

def Good {S I L : Type} (A : Machine S I L) : Prop :=
  ∀ s l i,
    A.excess s l i + A.phi (A.step s l) i
      ≤ A.rate + A.phi s i

def run {S I L : Type} (A : Machine S I L)
    (i : I) : S → List L → ℤ
  | _, [] => 0
  | s, l :: ls =>
      A.excess s l i + run A i (A.step s l) ls

theorem telescope {S I L : Type}
    (A : Machine S I L)
    (h : Good A)
    (hn : ∀ s i, 0 ≤ A.phi s i)
    (i : I) (s : S) (ls : List L) :
    run A i s ls ≤ (ls.length : ℤ) * A.rate + A.phi s i := by
  induction ls generalizing s with
  | nil =>
      simpa [run] using hn s i
  | cons l ls ih =>
      rw [run, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      linarith only [h s l i, ih (A.step s l)]

theorem certificate_bound {S I L : Type}
    (A : Machine S I L)
    (h : Good A)
    (hn : ∀ s i, 0 ≤ A.phi s i)
    (s : S) (B : ℤ)
    (hb : ∀ i, A.phi s i ≤ B)
    (i : I) (ls : List L) :
    run A i s ls ≤ (ls.length : ℤ) * A.rate + B := by
  exact le_trans (telescope A h hn i s ls)
    (add_le_add le_rfl (hb i))

/- ================================================================
   X. Две корзины WSLS с произвольным числом экспертов
   ================================================================ -/

section Groups

variable {n k : ℕ}

abbrev Slots (n k : ℕ) := Bool → Fin k → Fin n

def held (a : Slots n k) (s : Bool) (i : Fin n) : Prop :=
  ∃ j, a s j = i

def load (a : Slots n k) (s : Bool)
    (l : Fin n → Bool) : ℤ :=
  ((Finset.univ.filter (fun j => l (a s j) = true)).card : ℤ)

open scoped Classical in
def groups (a : Slots n k) :
    Machine Bool (Fin n) (Fin n → Bool) where
  step s l := if load a s l = (k : ℤ) then !s else s
  excess s l i :=
    load a s l - (if l i then (k : ℤ) else 0)
  phi s i := if held a s i then 0 else 1
  rate := (k : ℤ) - 1

theorem load_le (a : Slots n k) (s : Bool)
    (l : Fin n → Bool) :
    load a s l ≤ (k : ℤ) := by
  unfold load
  have h := Finset.card_le_univ
    (Finset.univ.filter (fun j => l (a s j) = true))
  simp only [Fintype.card_fin] at h
  exact_mod_cast h

theorem full_load_hit (a : Slots n k) (s : Bool)
    (l : Fin n → Bool) (i : Fin n)
    (he : load a s l = (k : ℤ))
    (hh : held a s i) :
    l i = true := by
  obtain ⟨j, rfl⟩ := hh
  let D : Finset (Fin k) :=
    Finset.univ.filter (fun u => l (a s u) = true)
  have he' : (D.card : ℤ) = (k : ℤ) := he
  have hc : D.card = k := by
    exact_mod_cast he'
  have hD : D = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    exact hc
  have hj : j ∈ D := by
    rw [hD]
    exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hj).2

private theorem groups_phi_bounds (a : Slots n k)
    (s : Bool) (i : Fin n) :
    0 ≤ (groups a).phi s i ∧ (groups a).phi s i ≤ 1 := by
  classical
  by_cases h : held a s i
  · norm_num [groups, h]
  · norm_num [groups, h]

theorem groups_good (a : Slots n k)
    (hk : 2 ≤ k)
    (cover : ∀ i, held a false i ∨ held a true i) :
    Good (groups a) := by
  classical
  intro s l i
  have hm := load_le a s l
  have hcov : held a s i ∨ held a (!s) i := by
    cases s
    · simpa using cover i
    · simpa [or_comm] using cover i
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hphi := (groups_phi_bounds a s i).1
  by_cases he : load a s l = (k : ℤ)
  · have hstep : (groups a).step s l = !s := by
      simp [groups, he]
    rw [hstep]
    by_cases hl : l i = true
    · have hex : (groups a).excess s l i = 0 := by
        simp [groups, he, hl]
      have hnext := (groups_phi_bounds a (!s) i).2
      rw [hex, zero_add]
      change (groups a).phi (!s) i ≤
        (k : ℤ) - 1 + (groups a).phi s i
      omega
    · have hmiss : ¬ held a s i :=
        fun hh => hl (full_load_hit a s l i he hh)
      have hnext : held a (!s) i := hcov.resolve_left hmiss
      have hex : (groups a).excess s l i = (k : ℤ) := by
        simp [groups, he, hl]
      have hzero : (groups a).phi (!s) i = 0 := by
        simp [groups, hnext]
      have hone : (groups a).phi s i = 1 := by
        simp [groups, hmiss]
      rw [hex, hzero, hone]
      change (k : ℤ) + 0 ≤ (k : ℤ) - 1 + 1
      omega
  · have hstep : (groups a).step s l = s := by
      simp [groups, he]
    have hlt : load a s l ≤ (k : ℤ) - 1 := by omega
    have hn : 0 ≤ (if l i then (k : ℤ) else 0) := by
      split <;> omega
    rw [hstep]
    change load a s l - (if l i then (k : ℤ) else 0) +
        (groups a).phi s i ≤
      (k : ℤ) - 1 + (groups a).phi s i
    exact add_le_add ((sub_le_self _ hn).trans hlt) le_rfl

theorem groups_anytime (a : Slots n k)
    (hk : 2 ≤ k)
    (cover : ∀ i, held a false i ∨ held a true i)
    (i : Fin n) (s : Bool) (ls : List (Fin n → Bool)) :
    run (groups a) i s ls ≤
      (ls.length : ℤ) * ((k : ℤ) - 1) + 1 := by
  exact certificate_bound (groups a) (groups_good a hk cover)
    (fun u j => (groups_phi_bounds a u j).1)
    s 1 (fun j => (groups_phi_bounds a s j).2) i ls

def canonicalSlots (hn : 0 < n) (k : ℕ) : Slots n k :=
  fun s j =>
    ⟨(j.val + if s then k else 0) % n,
      Nat.mod_lt _ hn⟩

theorem canonical_cover (hn : 0 < n)
    (hk : n ≤ 2 * k) (i : Fin n) :
    held (canonicalSlots hn k) false i ∨
    held (canonicalSlots hn k) true i := by
  by_cases hi : i.val < k
  · left
    refine ⟨⟨i.val, hi⟩, ?_⟩
    apply Fin.ext
    change (i.val + 0) % n = i.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  · right
    have hj : i.val - k < k := by
      have h := i.isLt
      omega
    refine ⟨⟨i.val - k, hj⟩, ?_⟩
    apply Fin.ext
    change (i.val - k + k) % n = i.val
    have he : i.val - k + k = i.val := by omega
    rw [he, Nat.mod_eq_of_lt i.isLt]

theorem wsls_two (hn : 0 < n) (hk : 2 ≤ k)
    (hsize : n ≤ 2 * k)
    (i : Fin n) (s : Bool) (ls : List (Fin n → Bool)) :
    run (groups (canonicalSlots hn k)) i s ls ≤
      (ls.length : ℤ) * ((k : ℤ) - 1) + 1 := by
  exact groups_anytime (canonicalSlots hn k) hk
    (canonical_cover hn hsize) i s ls

end Groups

/- ================================================================
   XI. Полный бинарный алфавит. Три эксперта
   ================================================================ -/

def loss3 (l : Fin 8) (i : Fin 3) : ℤ :=
  if l.val.testBit i.val then 1 else 0

def loss4 (l : Fin 16) (i : Fin 4) : ℤ :=
  if l.val.testBit i.val then 1 else 0

def step3 (s : Fin 3) (l : Fin 8) : Fin 3 :=
  if loss3 l s = 0 then s
  else if loss3 l (s + 1) = 0 then s + 1
  else if loss3 l (s + 2) = 0 then s + 2
  else s

def chiral3 : Machine (Fin 3) (Fin 3) (Fin 8) where
  step := step3
  excess s l i :=
    2 * loss3 l s + loss3 l (s + 1) - 3 * loss3 l i
  phi s i := (((i.val + 3 - s.val) % 3 : ℕ) : ℤ)
  rate := 1

theorem chiral3_good : Good chiral3 := by
  unfold Good
  decide +kernel

theorem chiral3_nonneg :
    ∀ s i, 0 ≤ chiral3.phi s i := by
  intro s i
  change (0 : ℤ) ≤ (((i.val + 3 - s.val) % 3 : ℕ) : ℤ)
  exact Int.ofNat_nonneg _

theorem chiral3_start :
    ∀ i, chiral3.phi 0 i ≤ 2 := by
  decide +kernel

/-- 3 R_T ≤ T + 2. -/
theorem chiral3_anytime (i : Fin 3) (ls : List (Fin 8)) :
    run chiral3 i 0 ls ≤ (ls.length : ℤ) + 2 := by
  have h := certificate_bound chiral3 chiral3_good
    chiral3_nonneg 0 2 chiral3_start i ls
  change run chiral3 i 0 ls ≤ (ls.length : ℤ) * 1 + 2 at h
  rw [mul_one] at h
  exact h

/- ================================================================
   XII. Шесть состояний NEON_D_ALL_BIT
   ================================================================ -/

/--
Masks use little-endian bits.
0 = 000, 1 = 100, 2 = 010, 3 = 110,
4 = 001, 5 = 101, 6 = 011, 7 = 111
in expert order.
-/
def step6 (s : Fin 6) (l : Fin 8) : Fin 6 :=
  (![![0,1,0,2,0,4,0,0],
     ![1,1,2,5,1,1,0,1],
     ![2,2,2,2,0,1,3,2],
     ![3,2,3,2,3,0,3,3],
     ![4,4,0,0,4,4,0,4],
     ![5,5,5,5,1,1,1,5]]
     : Fin 6 → Fin 8 → Fin 6) s l

def leader6 (s : Fin 6) : Fin 3 :=
  ⟨s.val % 3, Nat.mod_lt _ (by decide)⟩

def potential6 (s : Fin 6) (i : Fin 3) : ℤ :=
  (![![1,3,5],
     ![5,1,3],
     ![3,5,1],
     ![0,7,4],
     ![4,0,8],
     ![8,4,0]]
     : Fin 6 → Fin 3 → ℤ) s i

def neon6 : Machine (Fin 6) (Fin 3) (Fin 8) where
  step := step6
  excess s l i :=
    3 * loss3 l (leader6 s) +
    loss3 l 0 + loss3 l 1 + loss3 l 2 -
    6 * loss3 l i
  phi := potential6
  rate := 2

/-- All 144 Bellman inequalities. -/
theorem neon6_good : Good neon6 := by
  unfold Good
  decide +kernel

theorem neon6_nonneg : ∀ s i, 0 ≤ neon6.phi s i := by
  decide +kernel

theorem neon6_start : ∀ i, neon6.phi 0 i ≤ 5 := by
  decide +kernel

/-- 6 R_T ≤ 2T + 5. -/
theorem neon6_anytime (i : Fin 3) (ls : List (Fin 8)) :
    run neon6 i 0 ls ≤ (ls.length : ℤ) * 2 + 5 := by
  exact certificate_bound neon6 neon6_good
    neon6_nonneg 0 5 neon6_start i ls

theorem chiral_improves_additive_constant :
    (2 / 3 : ℚ) < 5 / 6 := by
  norm_num

/- ================================================================
   XIII. Четыре эксперта. Хиральный сертификат 5/12
   ================================================================ -/

def step4 (s : Fin 4) (l : Fin 16) : Fin 4 :=
  if loss4 l s = 0 then s
  else if loss4 l (s + 1) = 0 then s + 1
  else if loss4 l (s + 2) = 0 then s + 2
  else if loss4 l (s + 3) = 0 then s + 3
  else s

def chiral4 : Machine (Fin 4) (Fin 4) (Fin 16) where
  step := step4
  excess s l i :=
    7 * loss4 l s +
    4 * loss4 l (s + 1) +
    loss4 l (s + 2) -
    12 * loss4 l i
  phi s i := 3 * (((i.val + 4 - s.val) % 4 : ℕ) : ℤ)
  rate := 5

theorem chiral4_good : Good chiral4 := by
  unfold Good
  decide +kernel

theorem chiral4_nonneg : ∀ s i, 0 ≤ chiral4.phi s i := by
  intro s i
  change (0 : ℤ) ≤
    3 * (((i.val + 4 - s.val) % 4 : ℕ) : ℤ)
  exact mul_nonneg (by norm_num) (Int.ofNat_nonneg _)

theorem chiral4_start : ∀ i, chiral4.phi 0 i ≤ 9 := by
  decide +kernel

/-- 12 R_T ≤ 5T + 9. -/
theorem chiral4_anytime (i : Fin 4) (ls : List (Fin 16)) :
    run chiral4 i 0 ls ≤ (ls.length : ℤ) * 5 + 9 := by
  exact certificate_bound chiral4 chiral4_good
    chiral4_nonneg 0 9 chiral4_start i ls

/- ================================================================
   XIV. Пять экспертов, три состояния. Стена 8/15
   ================================================================ -/

def comparator53 (a c e : Fin 5) : Row 5 where
  w i :=
    (2/5 : ℝ) * (point a).w i +
    (2/5 : ℝ) * (point c).w i +
    (1/5 : ℝ) * (point e).w i
  nonneg i := by
    exact add_nonneg
      (add_nonneg
        (mul_nonneg (by norm_num) ((point a).nonneg i))
        (mul_nonneg (by norm_num) ((point c).nonneg i)))
      (mul_nonneg (by norm_num) ((point e).nonneg i))
  total := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Row.total]
    norm_num

theorem capacity53 (p : Fin 3 → Row 5)
    (f : Fin 5 → Fin 3)
    (hf : ∀ i, 7 / 15 < (p (f i)).w i)
    (s : Fin 3) :
    (fiber f s).card ≤ 2 := by
  have hlow :
      (∑ _i ∈ fiber f s, (7/15 : ℝ)) ≤
        ∑ i ∈ fiber f s, (p s).w i := by
    apply Finset.sum_le_sum
    intro i hi
    have he : f i = s := by
      simpa [fiber] using hi
    rw [← he]
    exact (hf i).le
  have hup := mass_le_one (p s) (fiber f s)
  unfold mass at hup
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  by_contra hb
  have hcNat : 3 ≤ (fiber f s).card := by omega
  have hc : (3 : ℝ) ≤ ((fiber f s).card : ℝ) := by
    exact_mod_cast hcNat
  linarith only [hc, hlow, hup]

theorem partition53 (f : Fin 5 → Fin 3)
    (hc : ∀ s, (fiber f s).card ≤ 2) :
    ∃ u v w : Fin 3,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (fiber f u).card = 2 ∧
      (fiber f v).card = 2 ∧
      (fiber f w).card = 1 := by
  have ht := fiber_total f
  rw [Fin.sum_univ_three] at ht
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have hcases :
      ((fiber f 0).card = 2 ∧
       (fiber f 1).card = 2 ∧
       (fiber f 2).card = 1) ∨
      ((fiber f 0).card = 2 ∧
       (fiber f 2).card = 2 ∧
       (fiber f 1).card = 1) ∨
      ((fiber f 1).card = 2 ∧
       (fiber f 2).card = 2 ∧
       (fiber f 0).card = 1) := by
    omega
  rcases hcases with h | h | h
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h⟩

theorem sorted_pair53 (f : Fin 5 → Fin 3)
    (s : Fin 3) (r : Row 5)
    (h : (fiber f s).card = 2) :
    ∃ a b : Fin 5,
      a ≠ b ∧ f a = s ∧ f b = s ∧ r.w a ≤ r.w b := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
  have ha : f a = s := by
    have hm : a ∈ fiber f s := by
      rw [he]
      simp
    exact (Finset.mem_filter.mp hm).2
  have hb : f b = s := by
    have hm : b ∈ fiber f s := by
      rw [he]
      simp
    exact (Finset.mem_filter.mp hm).2
  rcases le_total (r.w a) (r.w b) with hl | hl
  · exact ⟨a, b, hab, ha, hb, hl⟩
  · exact ⟨b, a, hab.symm, hb, ha, hl⟩

private theorem distinct_fibers53
    {f : Fin 5 → Fin 3}
    {i j : Fin 5} {u v : Fin 3}
    (hi : f i = u) (hj : f j = v) (huv : u ≠ v) :
    i ≠ j := by
  intro he
  exact huv (hi.symm.trans ((congrArg f he).trans hj))

private theorem exhaust_three53
    (u v w : Fin 3)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (s : Fin 3) :
    s = u ∨ s = v ∨ s = w := by
  have hh : ({u, v, w} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [huv, huw, hvw]
  have hs : s ∈ ({u, v, w} : Finset (Fin 3)) := by
    rw [hh]
    exact Finset.mem_univ _
  simpa using hs

theorem observed_five_three (p : Fin 3 → Row 5) :
    Forces p (8 / 15) := by
  by_cases h : ∃ i, ∀ s, (p s).w i ≤ 7 / 15
  · obtain ⟨i, hi⟩ := h
    have hw := weak_expert_attack p i (7/15) hi
    rw [show (1 : ℝ) - 7 / 15 = 8 / 15 by norm_num] at hw
    exact hw
  · simp only [not_exists, not_forall, not_le] at h
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
    obtain ⟨u, v, w, huv, huw, hvw, cu, cv, cw⟩ :=
      partition53 f (capacity53 p f hf)
    obtain ⟨a, b, hab, fa, fb, hqab⟩ :=
      sorted_pair53 f u (p w) cu
    obtain ⟨c, d, hcd, fc, fd, hqcd⟩ :=
      sorted_pair53 f v (p w) cv
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp cw
    have fe : f e = w := by
      have hm : e ∈ fiber f w := by
        rw [he]
        simp
      exact (Finset.mem_filter.mp hm).2

    have hac : a ≠ c := distinct_fibers53 fa fc huv
    have had : a ≠ d := distinct_fibers53 fa fd huv
    have hae : a ≠ e := distinct_fibers53 fa fe huw
    have hbc : b ≠ c := distinct_fibers53 fb fc huv
    have hbd : b ≠ d := distinct_fibers53 fb fd huv
    have hbe : b ≠ e := distinct_fibers53 fb fe huw
    have hce : c ≠ e := distinct_fibers53 fc fe hvw
    have hde : d ≠ e := distinct_fibers53 fd fe hvw

    have hpa := hf a
    have hpb := hf b
    have hpc := hf c
    have hpd := hf d
    have hpe := hf e
    rw [fa] at hpa
    rw [fb] at hpb
    rw [fc] at hpc
    rw [fd] at hpd
    rw [fe] at hpe

    have htotal := mass_le_one (p w) {a, b, c, d, e}
    simp [mass, hab, hac, had, hae, hbc, hbd, hbe,
      hcd, hce, hde] at htotal

    have hsmall : (p w).w a + (p w).w c ≤ 4 / 15 := by
      linarith only [hqab, hqcd, hpe, htotal]

    refine ⟨comparator53 a c e, ?_⟩
    intro s
    rcases exhaust_three53 u v w huv huw hvw s with hs | hs | hs
    · subst s
      refine ⟨{a, b}, ?_⟩
      simp [mass, comparator53, point, hab, hab.symm,
        hac, hae, hbc, hbe] <;>
        linarith only [hpa, hpb]

    · subst s
      refine ⟨{c, d}, ?_⟩
      simp [mass, comparator53, point, hcd, hcd.symm,
        hac.symm, had.symm, hce, hde] <;>
        linarith only [hpc, hpd]

    · subst s
      refine ⟨({a, c} : Finset (Fin 5))ᶜ, ?_⟩
      rw [mass_compl, mass_compl]
      simp [mass, comparator53, point,
        hac, hac.symm, hae, hce] <;>
        linarith only [hsmall]

theorem dirichlet_step_not_sharp :
    (1 / 2 : ℝ) < 8 / 15 ∧
    (8 / 15 : ℝ) - 1 / 2 = 1 / 30 := by
  norm_num

/- ================================================================
   XV. Случайный переход для (5,3).
   Целочисленный локальный сертификат средней динамики.

   Выходы в знаменателе 15:
   A = (7,7,0,0,1)
   B = (0,0,7,7,1)
   C = (2,2,2,2,7)

   Знаменатель переходных вероятностей равен 12.
   ================================================================ -/

def loss53 (s a b : Fin 3) (e : Fin 2) : ℕ :=
  if s = 0 then 7 * a.val + e.val
  else if s = 1 then 7 * b.val + e.val
  else 2 * a.val + 2 * b.val + 7 * e.val

def phi53 (s i : Fin 3) : ℕ :=
  (![![0,10,12],
     ![10,0,12],
     ![8,8,0]] : Fin 3 → Fin 3 → ℕ) s i

def cmp53 (a b : Fin 3) (e : Fin 2) (i : Fin 3) : ℕ :=
  if i = 0 then (if a = 2 then 1 else 0)
  else if i = 1 then (if b = 2 then 1 else 0)
  else e.val

def trans53 (s a b : Fin 3) (e : Fin 2) :
    Fin 3 → ℕ :=
  if s = 0 then
    if a ≠ 2 then ![12,0,0]
    else if b ≠ 2 then
      if e = 0 then ![0,6,6] else ![3,9,0]
    else if e = 0 then ![6,0,6]
    else ![12,0,0]
  else if s = 1 then
    if b ≠ 2 then ![0,12,0]
    else if a ≠ 2 then
      if e = 0 then ![6,0,6] else ![9,3,0]
    else if e = 0 then ![0,6,6]
    else ![0,12,0]
  else
    if e = 0 then ![0,0,12]
    else if a ≠ 2 then
      if b ≠ 2 then ![6,6,0] else ![8,0,4]
    else if b ≠ 2 then ![0,8,4]
    else ![0,0,12]

theorem trans53_total :
    ∀ (s a b : Fin 3) (e : Fin 2),
      trans53 s a b e 0 +
      trans53 s a b e 1 +
      trans53 s a b e 2 = 12 := by
  decide +kernel

theorem bellman53 :
    ∀ (s a b : Fin 3) (e : Fin 2) (i : Fin 3),
      12 * loss53 s a b e +
        trans53 s a b e 0 * phi53 0 i +
        trans53 s a b e 1 * phi53 1 i +
        trans53 s a b e 2 * phi53 2 i
      ≤ 12 * (8 + 15 * cmp53 a b e i + phi53 s i) := by
  decide +kernel

/- ================================================================
   XVI. Арифметические контрпримеры и разделения
   ================================================================ -/

theorem wrong_clock_constant :
    (1 - 4 / 5 : ℚ) < 1 - 1 / 2 := by
  norm_num

theorem private_start_leakage_T2 :
    (2 / 2 + 1 / 4 : ℚ) = 5 / 4 ∧
    ((2 + 1) / 2 : ℚ) = 3 / 2 ∧
    (5 / 4 : ℚ) < 3 / 2 := by
  norm_num

theorem private_start_leakage_gap (T : ℚ) :
    (T + 1) / 2 - (T / 2 + 1 / 4) = 1 / 4 := by
  ring

theorem fixed_horizon_public_formula (T : ℚ)
    (h : 0 < T) :
    T - T^2 / (2 * (T + 1)) =
      T * (T + 2) / (2 * (T + 1)) := by
  have hd : 2 * (T + 1) ≠ 0 := by positivity
  apply (eq_div_iff hd).2
  rw [sub_mul, div_mul_cancel₀ _ hd]
  ring

theorem public_beats_leaking_cycle (T : ℚ)
    (h : 0 < T) :
    T * (T + 2) / (2 * (T + 1)) < (T + 1) / 2 := by
  have hd : 0 < 2 * (T + 1) := by positivity
  apply (div_lt_iff₀ hd).2
  have hid :
      (T + 1) / 2 * (2 * (T + 1)) =
        T * (T + 2) + 1 := by
    ring
  rw [hid]
  exact lt_add_one _

theorem finite_witness_improvement :
    (6 / 7 : ℚ) < 8 / 9 ∧
    (8 / 9 : ℚ) < 11 / 12 ∧
    (11 / 12 : ℚ) < 1 := by
  norm_num

theorem gap_four_experts :
    (3 / 8 : ℚ) < 5 / 12 ∧
    (5 / 12 : ℚ) < 1 / 2 := by
  norm_num

/- ================================================================
   XVII. Внешние рубежи
   ================================================================ -/

structure ActionRateFrontier
    (R : ℕ → ℝ) where
  delta : ℝ
  delta_pos : 0 < delta
  lower : ∃ T₀ : ℕ, ∀ T ≥ T₀,
    (1 / 8 + delta) * (T : ℝ) ≤ R T
  upper : ∀ ε : ℝ, 0 < ε →
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      R T ≤ (99 / 400 + ε) * (T : ℝ)

structure FourExpertFrontier
    (R : ℕ → ℝ) where
  rate : ℝ
  lower : 3 / 8 ≤ rate
  upper : rate ≤ 5 / 12
  convergence :
    ∀ ε : ℝ, 0 < ε →
      ∃ T₀ : ℕ, ∀ T ≥ T₀,
        |R T - rate * (T : ℝ)| ≤ ε * (T : ℝ)

theorem action_rates_are_separated
    {R : ℕ → ℝ} (h : ActionRateFrontier R) :
    (1 / 8 : ℝ) < 1 / 8 + h.delta ∧
    (99 / 400 : ℝ) < 1 / 4 := by
  constructor
  · linarith only [h.delta_pos]
  · norm_num

end

end FiniteMemoryRegret.Core
