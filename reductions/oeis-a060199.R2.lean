import OMAStatements.S_oeis_a060199
import Mathlib

-- Reduction oeis-a060199.R2 of A060199: Number of primes between n^3 and (n+1)^3.
-- Credit: @OFSkean
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Under the Riemann hypothesis, Schoenfeld (Math. Comp. 30 (1976), Corollary 1) proved
`|π(x) - li(x)| < √x log x / (8π)` for `x ≥ 2657`, with `li(x) = li(2) + ∫₂ˣ dt / log t`
(`li(2) ≈ 1.04516`). For `n ≥ 14` this leaves more than three primes in `(n³, (n+1)³)`: the interval
has length `3n² + 3n`, so it holds about `(n² + n) / log (n+1)` primes, while the error is at most
`(3 / 4π) (n+1)^(3/2) log (n+1)`. For `1 ≤ n ≤ 13`, four primes are listed explicitly.

* `H1`: the Riemann hypothesis (Mathlib's statement).
* `H2`: Schoenfeld's explicit bound under the Riemann hypothesis; only differences of `li` enter
  the argument, so the constant `li(2)` is left existential.
-/

namespace OMA.R_oeis_a060199_R2

open Real

def H1 : Prop := RiemannHypothesis

def H2 : Prop :=
  RiemannHypothesis → ∃ c : ℝ, ∀ x : ℝ, 2657 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - (c + ∫ t in (2 : ℝ)..x, 1 / Real.log t)| <
      Real.sqrt x * Real.log x / (8 * π)

/-- Four increasing primes strictly between `a` and `b`. -/
lemma four_primes {a b : ℕ} (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (h : a < p ∧ p < q ∧ q < r ∧ r < s ∧ s < b) :
    4 ≤ ((Finset.Ioo a b).filter Nat.Prime).card := by
  have hsub : ({p, q, r, s} : Finset ℕ) ⊆ (Finset.Ioo a b).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_filter, Finset.mem_Ioo] <;> refine ⟨⟨by omega, by omega⟩, ?_⟩ <;>
      assumption
  have hcard : ({p, q, r, s} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact hcard ▸ Finset.card_le_card hsub

/-- `π(b - 1) - π(a)` primes lie in `(a, b)`. -/
lemma primeCounting_sub_le {a b : ℕ} (hab : a < b) :
    Nat.primeCounting (b - 1) ≤ Nat.primeCounting a + ((Finset.Ioo a b).filter Nat.Prime).card := by
  have hπ (m : ℕ) : Nat.primeCounting m = ((Finset.range (m + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hπ, hπ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo] at hx ⊢
  rcases Nat.lt_or_ge a x with h | h
  · exact Or.inr ⟨⟨h, hx.1⟩, hx.2⟩
  · exact Or.inl ⟨by omega, hx.2⟩

/-- The numerical heart: for `m ≥ 15`, `(m² - m) / log m - (3 / 4π) m √m log m > 3`. -/
lemma key_ineq {m : ℝ} (hm : 15 ≤ m) :
    3 < (m ^ 2 - m) / Real.log m - 3 / (4 * π) * (m * Real.sqrt m * Real.log m) := by
  have hm0 : 0 < m := by linarith
  set u := Real.sqrt (Real.sqrt m) with hu
  have hsq : Real.sqrt m = u ^ 2 := by rw [hu, Real.sq_sqrt (Real.sqrt_nonneg m)]
  have hm4 : m = u ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hsq, Real.sq_sqrt hm0.le]
  have hu0 : 0 < u := by positivity
  have hL : Real.log m = 4 * Real.log u := by rw [hm4, Real.log_pow]; push_cast; ring
  have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hlu : Real.log u ≤ u / Real.exp 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < u / Real.exp 1)
    rw [Real.log_div hu0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
    linarith
  have hLpos : 0 < Real.log m := Real.log_pos (by linarith)
  have hLle : Real.log m ≤ 4 * u / Real.exp 1 := by rw [hL]; rw [mul_div_assoc]; linarith
  have hLle' : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hpi : 3 < π := Real.pi_gt_three
  -- L² ≤ 16 u² / e², so the error term is at most 12 m² / (π e²) < 0.55 m².
  have hL2 : Real.log m ^ 2 ≤ 16 * u ^ 2 / Real.exp 1 ^ 2 := by
    have h0 : 0 ≤ Real.log m := hLpos.le
    calc Real.log m ^ 2 ≤ (4 * u / Real.exp 1) ^ 2 := pow_le_pow_left₀ h0 hLle 2
      _ = 16 * u ^ 2 / Real.exp 1 ^ 2 := by ring
  have herr : 3 / (4 * π) * (m * Real.sqrt m * Real.log m) * Real.log m ≤ 0.55 * m ^ 2 := by
    have he2 : 7.38 < Real.exp 1 ^ 2 := by nlinarith
    have hstep : m * Real.sqrt m * Real.log m ^ 2 ≤ m * u ^ 2 * (16 * u ^ 2 / Real.exp 1 ^ 2) := by
      rw [hsq]; exact mul_le_mul_of_nonneg_left hL2 (by positivity)
    have hu4 : m * u ^ 2 * (16 * u ^ 2 / Real.exp 1 ^ 2) = 16 * m ^ 2 / Real.exp 1 ^ 2 := by
      rw [hm4]; ring
    have hfrac : 16 * m ^ 2 / Real.exp 1 ^ 2 ≤ 16 * m ^ 2 / 7.38 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) he2.le
    calc 3 / (4 * π) * (m * Real.sqrt m * Real.log m) * Real.log m
        = 3 / (4 * π) * (m * Real.sqrt m * Real.log m ^ 2) := by ring
      _ ≤ 3 / (4 * 3) * (16 * m ^ 2 / 7.38) := by
          apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
            (hstep.trans (hu4 ▸ hfrac)) (by positivity) (by norm_num)
      _ = 400 / 738 * m ^ 2 := by ring
      _ ≤ 0.55 * m ^ 2 := by nlinarith [sq_nonneg m]
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hLpos]
  nlinarith [herr, hLle']

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060199.main := by
  intro hRH hS n hn
  obtain ⟨c, hc⟩ := hS hRH
  rcases Nat.lt_or_ge n 14 with hsmall | hbig
  · interval_cases n
    · exact four_primes 2 3 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact four_primes 11 13 17 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 29 31 37 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 67 71 73 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 127 131 137 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 223 227 229 233 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 347 349 353 359 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 521 523 541 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 733 739 743 751 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 1009 1013 1019 1021 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 1361 1367 1373 1381 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 1733 1741 1747 1753 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · exact four_primes 2203 2207 2213 2221 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
  · -- the analytic range n ≥ 14
    set a : ℕ := n ^ 3 with ha
    set b : ℕ := (n + 1) ^ 3 with hb
    have hab : a < b := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hcount := primeCounting_sub_le hab
    have ha2657 : (2657 : ℝ) ≤ (a : ℝ) := by
      have : 2744 ≤ a := by rw [ha]; nlinarith [Nat.pow_le_pow_left hbig 3]
      exact_mod_cast (show 2657 ≤ a by omega)
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
    have hlow := hc (a : ℝ) ha2657
    have hab1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hYge : (2657 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by
      rw [hb1]
      linarith
    have hhigh := hc ((b - 1 : ℕ) : ℝ) hYge
    rw [Nat.floor_natCast] at hlow hhigh
    -- notation for the reals involved
    set X : ℝ := (a : ℝ) with hX
    set Y : ℝ := ((b - 1 : ℕ) : ℝ) with hY
    have hXY : X ≤ Y := by
      rw [hb1]
      linarith
    have hX1 : 1 < X := by linarith
    -- ∫ₓʸ 1 / log ≥ (Y - X) / log Y
    have hint : (Y - X) / Real.log Y ≤
        (∫ t in (2 : ℝ)..Y, 1 / Real.log t) - ∫ t in (2 : ℝ)..X, 1 / Real.log t := by
      have hcont : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
          IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume u v := by
        intro u v hu huv
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.div continuousOn_const
        · exact Real.continuousOn_log.mono (fun t ht => by
            rw [Set.uIcc_of_le huv] at ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [ht.1])
        · intro t ht; rw [Set.uIcc_of_le huv] at ht; exact (Real.log_pos (by linarith [ht.1])).ne'
      rw [intervalIntegral.integral_interval_sub_left (hcont 2 Y (by norm_num) (by linarith))
        (hcont 2 X (by norm_num) (by linarith))]
      have hconst : ∫ _ in X..Y, (1 / Real.log Y) = (Y - X) / Real.log Y := by
        simp [intervalIntegral.integral_const]; ring
      rw [← hconst]
      apply intervalIntegral.integral_mono_on hXY intervalIntegrable_const
        (hcont X Y (by linarith) hXY)
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact one_div_le_one_div_of_le (Real.log_pos ht1) (Real.log_le_log (by linarith) ht.2)
    -- the two error terms are at most 2 E(Y)
    have hEmono : Real.sqrt X * Real.log X / (8 * π) ≤ Real.sqrt Y * Real.log Y / (8 * π) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (Real.sqrt_le_sqrt hXY) (Real.log_le_log (by linarith) hXY)
        (Real.log_nonneg hX1.le) (Real.sqrt_nonneg _)
    rw [abs_lt] at hlow hhigh
    -- reduce to m = n + 1 ≥ 15
    set m : ℝ := (n : ℝ) + 1 with hm
    have hn14 : (14 : ℝ) ≤ n := by exact_mod_cast hbig
    have hm15 : (15 : ℝ) ≤ m := by
      rw [hm]
      linarith
    have hYm : Y = m ^ 3 - 1 := by rw [hb1, hb, hm]; push_cast; ring
    have hXm : X = (m - 1) ^ 3 := by rw [hX, ha, hm]; push_cast; ring
    have hLY : Real.log Y ≤ 3 * Real.log m := by
      have h3 : Real.log (m ^ 3) = 3 * Real.log m := by
        rw [Real.log_pow]; norm_num
      rw [← h3, hYm]
      exact Real.log_le_log (by nlinarith) (by linarith)
    have hLYpos : 0 < Real.log Y := Real.log_pos (by linarith)
    have hsqY : Real.sqrt Y ≤ m * Real.sqrt m := by
      rw [show m * Real.sqrt m = Real.sqrt (m ^ 3) by
        rw [show m ^ 3 = m ^ 2 * m by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]]
      exact Real.sqrt_le_sqrt (by rw [hYm]; linarith)
    have hgap : Y - X = 3 * (m ^ 2 - m) := by rw [hYm, hXm]; ring
    have hmain : 3 < (Y - X) / Real.log Y - 2 * (Real.sqrt Y * Real.log Y / (8 * π)) := by
      have k := key_ineq hm15
      have h1 : (m ^ 2 - m) / Real.log m ≤ (Y - X) / Real.log Y := by
        rw [hgap, div_le_div_iff₀ (Real.log_pos (by linarith)) hLYpos]
        nlinarith [hLY, (show 0 ≤ m ^ 2 - m by nlinarith)]
      have h2 : 2 * (Real.sqrt Y * Real.log Y / (8 * π)) ≤
          3 / (4 * π) * (m * Real.sqrt m * Real.log m) := by
        have hpi : 0 < π := Real.pi_pos
        rw [show 2 * (Real.sqrt Y * Real.log Y / (8 * π)) = Real.sqrt Y * Real.log Y / (4 * π) by
          field_simp; ring, show 3 / (4 * π) * (m * Real.sqrt m * Real.log m) =
            (m * Real.sqrt m) * (3 * Real.log m) / (4 * π) by field_simp]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul hsqY hLY hLYpos.le (by positivity)
      linarith
    have hcard : (3 : ℝ) < ((Finset.Ioo a b).filter Nat.Prime).card := by
      have hc' : (Nat.primeCounting (b - 1) : ℝ) ≤
          (Nat.primeCounting a : ℝ) + ((Finset.Ioo a b).filter Nat.Prime).card := by
        exact_mod_cast hcount
      linarith [hlow.1, hlow.2, hhigh.1, hhigh.2, hint, hEmono]
    exact_mod_cast (show 3 < ((Finset.Ioo a b).filter Nat.Prime).card by exact_mod_cast hcard)

end OMA.R_oeis_a060199_R2
