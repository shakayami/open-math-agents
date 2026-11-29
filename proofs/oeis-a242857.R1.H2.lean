import OMAReductions.R_oeis_a242857_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a242857_R1.H2 := by
  unfold OMA.R_oeis_a242857_R1.H2
  intro n
  unfold OMA.S_oeis_a242857.conv
  have hnt : ∀ k : ℕ, ¬ (GenContFract.of Real.pi).TerminatedAt k := by
    intro k hk
    obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat Real.pi).1 ⟨k, hk⟩
    exact irrational_pi ⟨q, hq.symm⟩
  set k := n - 1 with hk
  have habs := GenContFract.abs_sub_convs_le (hnt k)
  have d1 : (1 : ℝ) ≤ (GenContFract.of Real.pi).dens k := by
    have h := GenContFract.succ_nth_fib_le_of_nth_den (v := Real.pi) (n := k)
      (by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (hnt (k - 1)))
    have hf : (1 : ℝ) ≤ (Nat.fib (k + 1) : ℝ) := by
      exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos k)
    linarith
  have d2 : (1 : ℝ) ≤ (GenContFract.of Real.pi).dens (k + 1) :=
    le_trans d1 GenContFract.of_den_mono
  have hprod : (1 : ℝ) ≤ (GenContFract.of Real.pi).dens k * (GenContFract.of Real.pi).dens (k + 1) := by
    nlinarith
  have hle : 1 / ((GenContFract.of Real.pi).dens k * (GenContFract.of Real.pi).dens (k + 1)) ≤ (1 : ℝ) := by
    rw [div_le_one (by linarith)]
    exact hprod
  have h3 := Real.pi_gt_three
  have := (abs_le.1 (le_trans habs hle)).2
  intro h0
  rw [h0] at this
  linarith
