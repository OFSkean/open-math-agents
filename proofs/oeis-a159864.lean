import OMAStatements.S_oeis_a159864
import Mathlib

/-!
A159864. Each `D j` satisfies the Fibonacci recurrence, so `D (j+1) (i+1) = D j i`: the triangle's
row `n + 2` is row `n` shifted, plus `fib (n + 2)` at the left and `D (n + 2) 0` at the right.
The corner values alternate, `D (2m+2) 0 = -fib (2m+2)` and `D (2m+3) 0 = fib (2m+3)`, which makes
the even row sums telescope to 0 and the odd ones to `2 fib`.
-/

open OMA.S_oeis_a159864 in
theorem OMA.solution : type_of% @OMA.S_oeis_a159864.main := by
  have hrec : ∀ j i : ℕ, D j (i + 2) = D j (i + 1) + D j i := by
    intro j
    induction j with
    | zero => intro i; simp [D, Nat.fib_add_two, add_comm]
    | succ j ih => intro i; simp only [D]; linear_combination ih (i + 1) - ih i
  have shift (j i : ℕ) : D (j + 1) (i + 1) = D j i := by
    simp only [D]; linear_combination hrec j i
  have corner (m : ℕ) : D (2 * m + 2) 0 = -Nat.fib (2 * m + 2) ∧
      D (2 * m + 3) 0 = Nat.fib (2 * m + 3) := by
    induction m with
    | zero => decide
    | succ m ih =>
      show D (2 * m + 4) 0 = -Nat.fib (2 * m + 4) ∧ D (2 * m + 5) 0 = Nat.fib (2 * m + 5)
      have e : D (2 * m + 4) 0 = -Nat.fib (2 * m + 4) := by
        show D (2 * m + 3) (0 + 1) - D (2 * m + 3) 0 = _
        rw [shift, ih.1, ih.2]; simp only [Nat.fib_add_two]; push_cast; ring
      refine ⟨e, ?_⟩
      show D (2 * m + 4) (0 + 1) - D (2 * m + 4) 0 = _
      rw [shift, e, ih.2]; simp only [Nat.fib_add_two]; push_cast; ring
  have row (n : ℕ) : ∑ k ∈ Finset.range (n + 3), T (n + 2) k
      = Nat.fib (n + 2) + ∑ k ∈ Finset.range (n + 1), T n k + D (n + 2) 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl fun k hk => by
      show D (k + 1) (n + 2 - (k + 1)) = D k (n - k)
      rw [show n + 2 - (k + 1) = n - k + 1 by simp at hk; omega, shift]]
    simp only [T, Nat.sub_zero, Nat.sub_self, show D 0 (n + 2) = Nat.fib (n + 2) from rfl]
    ring
  refine fun n => ⟨?_, ?_⟩
  · induction n with
    | zero => decide
    | succ m ih =>
      show ∑ k ∈ Finset.range (2 * m + 3), T (2 * m + 2) k = 0
      rw [row, ih, (corner m).1]
      ring
  · induction n with
    | zero => decide
    | succ m ih =>
      show ∑ k ∈ Finset.range (2 * m + 1 + 3), T (2 * m + 1 + 2) k = 2 * Nat.fib (2 * m + 4)
      rw [row, show 2 * m + 1 + 1 = 2 * m + 2 from rfl, ih, show 2 * m + 1 + 2 = 2 * m + 3 from rfl,
        (corner m).2]
      simp only [Nat.fib_add_two]
      push_cast
      ring
