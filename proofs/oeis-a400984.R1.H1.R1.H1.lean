import OMAReductions.R_oeis_a400984_R1_H1_R1
import Mathlib

/-!
Step H1 of the reduction oeis-a400984.R1.H1.R1: a number k that is 2 modulo 3 never has k + 1 on
its trajectory under the Collatz map T.

T never creates a multiple of 3. For odd x, 2 * T x = 3x + 1 is prime to 3; for even x, a factor
3 of x / 2 is a factor of x. So the trajectory of k, which starts outside the multiples of 3,
never meets the multiple of 3 that is k + 1.
-/

open OMA.S_oeis_a400984

/-- If `T x` is a multiple of `3` then so is `x`. -/
theorem OMA.T_mod_three {x : ℕ} (h : x % 3 ≠ 0) : T x % 3 ≠ 0 := by
  unfold T
  split_ifs <;> omega

/-- A trajectory starting outside the multiples of `3` stays outside. -/
theorem OMA.iterate_T_mod_three {k : ℕ} (h : k % 3 ≠ 0) : ∀ j : ℕ, T^[j] k % 3 ≠ 0 := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact OMA.T_mod_three ih

theorem OMA.solution : OMA.R_oeis_a400984_R1_H1_R1.H1 := by
  intro k hk j hj
  have h := OMA.iterate_T_mod_three (k := k) (by omega) j
  rw [hj] at h
  omega
