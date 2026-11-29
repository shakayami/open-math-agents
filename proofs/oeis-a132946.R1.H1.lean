import OMAReductions.R_oeis_a132946_R1
import Mathlib

/-!
Every value used before step m is a divisor of an earlier prime minus one, hence smaller than
prime(m) - 1, so the defining set at step m contains prime(m) - 1 and the chosen value is new.
A value chosen at an earlier step is in the used set at any later step, so the values differ.
-/

namespace A132946Inj

open OMA.S_oeis_a132946

private theorem prime_pos (m : ℕ) : 0 < Nat.nth Nat.Prime m - 1 := by
  have h : 2 ≤ Nat.nth Nat.Prime m :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m).two_le
  omega

private theorem q_lt (m : ℕ) : Nat.nth Nat.Prime m - 1 < Nat.nth Nat.Prime (m + 1) - 1 := by
  have h : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)
  have h2 := prime_pos m
  omega

private theorem step_mem (m : ℕ) (hb : ∀ x ∈ used m, x < Nat.nth Nat.Prime m - 1) :
    0 < stepFrom (used m) m ∧ stepFrom (used m) m ∉ used m ∧
      stepFrom (used m) m ∣ Nat.nth Nat.Prime m - 1 := by
  have hne : {k : ℕ | 0 < k ∧ k ∉ used m ∧ k ∣ Nat.nth Nat.Prime m - 1}.Nonempty :=
    ⟨Nat.nth Nat.Prime m - 1, prime_pos m, fun h => lt_irrefl _ (hb _ h), dvd_rfl⟩
  exact Nat.sInf_mem hne

private theorem bound : ∀ m : ℕ, ∀ x ∈ used m, x < Nat.nth Nat.Prime m - 1 := by
  intro m
  induction m with
  | zero => intro x hx; simp [used] at hx
  | succ m ih =>
    intro x hx
    rw [used, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · have h := step_mem m ih
      exact lt_of_le_of_lt (Nat.le_of_dvd (prime_pos m) h.2.2) (q_lt m)
    · exact lt_trans (ih x hx) (q_lt m)

private theorem used_mono {m n : ℕ} (h : m ≤ n) : used m ⊆ used n := by
  induction n, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n hn ih =>
    refine ih.trans ?_
    rw [used]
    exact Finset.subset_insert _ _

private theorem key (m n : ℕ) (hm : 0 < m) (hmn : m < n) : A132948 m ≠ A132948 n := by
  intro heq
  have h1 : A132948 m ∈ used m := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    show stepFrom (used (j + 1 - 1)) (j + 1 - 1) ∈ used (j + 1)
    rw [Nat.add_sub_cancel, used]
    exact Finset.mem_insert_self _ _
  have h2 : A132948 m ∈ used (n - 1) := used_mono (by omega) h1
  have h3 := (step_mem (n - 1) (bound (n - 1))).2.1
  rw [heq] at h2
  exact h3 h2

theorem inj : OMA.R_oeis_a132946_R1.H1 := by
  intro m n hm hn heq
  rcases lt_trichotomy m n with h | h | h
  · exact absurd heq (key m n hm h)
  · exact h
  · exact absurd heq.symm (key n m hn h)

end A132946Inj

theorem OMA.solution : OMA.R_oeis_a132946_R1.H1 := A132946Inj.inj
