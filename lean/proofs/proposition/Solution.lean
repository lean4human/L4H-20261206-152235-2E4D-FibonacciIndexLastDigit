import Target
import Mathlib

/-- Divisibility of Fibonacci numbers reflects divisibility of indices from index three. -/
private theorem indexOfFibDivisor {a b : ℕ} (ha : 3 ≤ a)
    (hdiv : Nat.fib a ∣ Nat.fib b) : a ∣ b := by
  have heq : Nat.fib (a.gcd b) = Nat.fib a := by
    rw [Nat.fib_gcd, Nat.gcd_eq_left_iff_dvd.mpr hdiv]
  have hupper : a.gcd b ≤ a := Nat.gcd_le_left _ (by omega)
  have hgcd : a.gcd b = a := by
    by_contra h
    have hsmall : a.gcd b ≤ a - 1 := by omega
    have hstrict : Nat.fib (a - 1) < Nat.fib a := by
      nth_rw 2 [show a = a - 1 + 1 by omega]
      exact Nat.fib_lt_fib_succ (by omega)
    exact (ne_of_lt ((Nat.fib_mono hsmall).trans_lt hstrict)) heq
  exact Nat.gcd_eq_left_iff_dvd.mp hgcd

/-- The index test uses the same divisibility reduction as WuAdjacentFibonacciResidues.result. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro k hk before here after
  have ofTwo : 2 ∣ Nat.fib k → 3 ∣ k := by
    simpa [Nat.fib_add_two] using (indexOfFibDivisor (a := 3) (b := k) le_rfl)
  have ofThree : 3 ∣ Nat.fib k → 4 ∣ k := by
    simpa [Nat.fib_add_two] using (indexOfFibDivisor (a := 4) (b := k) (by decide))
  have ofFive : 5 ∣ Nat.fib k → 5 ∣ k := by
    simpa [Nat.fib_add_two] using (indexOfFibDivisor (a := 5) (b := k) (by decide))
  have h₂ : 2 ∣ Nat.fib k := by
    by_cases evenIndex : 2 ∣ k
    · exact evenIndex.trans here
    · exact (show 2 ∣ k + 1 by omega).trans after
  have h₄ := ofThree ((ofTwo h₂).trans here)
  have lower : k % 5 ≠ 1 := by
    intro h
    have hdiv : 5 ∣ k - 1 := by omega
    have := ofFive (hdiv.trans before)
    omega
  have upper : k % 5 ≠ 4 := by
    intro h
    have hdiv : 5 ∣ k + 1 := by omega
    have := ofFive (hdiv.trans after)
    omega
  have modTen : k % 10 < 10 := Nat.mod_lt _ (by decide)
  interval_cases h : k % 10 <;> omega
