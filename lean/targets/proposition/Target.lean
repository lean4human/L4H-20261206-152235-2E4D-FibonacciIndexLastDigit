import Mathlib.Data.Nat.Fib.Basic

def wishpool_target_prop : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    (k - 1) ∣ Nat.fib k →
    k ∣ Nat.fib k →
    (k + 1) ∣ Nat.fib k →
    k % 10 = 0 ∨ k % 10 = 2 ∨ k % 10 = 8
