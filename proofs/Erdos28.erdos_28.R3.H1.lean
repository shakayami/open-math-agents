import OMAReductions.R_Erdos28_erdos_28_R3
import Mathlib

namespace E28Bridge

theorem bridge (f : ℕ → ℕ) (h : ∀ M N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ M ≤ f n) :
    Filter.limsup (fun (n : ℕ) => (f n : ℕ∞)) Filter.atTop = (⊤ : ℕ∞) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, iInf_eq_top]
  intro N
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  obtain ⟨n, hn, hM⟩ := h M N
  exact le_iSup₂_of_le n hn (by exact_mod_cast hM)

end E28Bridge

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R3.H1 :=
  fun h A hA => E28Bridge.bridge _ (h A hA)
