import OMAReductions.R_oeis_a053194_R1
import Mathlib

namespace A053194H1

theorem tot_add_le (k m : ℕ) (hk : 0 < k) (hm : m ∣ k) (hlt : m < k) :
    Nat.totient k + m ≤ k := by
  have hsub : insert k m.divisors ⊆ k.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors_self _ hk.ne'
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hm, hk.ne'⟩
  have hnot : k ∉ m.divisors := by
    intro h
    have := Nat.divisor_le h
    omega
  have h1 : ∑ d ∈ insert k m.divisors, Nat.totient d ≤ ∑ d ∈ k.divisors, Nat.totient d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hnot, Nat.sum_totient, Nat.sum_totient] at h1
  exact h1

theorem core (k : ℕ) (h : 1 < k - Nat.totient k) :
    k ≤ (k - Nat.totient k) ^ 2 ∧ (k = (k - Nat.totient k) ^ 2 → (k - Nat.totient k).Prime) := by
  have hk2 : 2 ≤ k := by omega
  have hnp : ¬ k.Prime := by
    intro hp
    rw [Nat.totient_prime hp] at h
    omega
  obtain ⟨m, hm⟩ := Nat.minFac_dvd k
  have hpp : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  have hmdiv : k / Nat.minFac k = m := by
    exact Nat.div_eq_of_eq_mul_right hpp.pos hm
  have hpm : Nat.minFac k ≤ m := by
    have := Nat.minFac_le_div (by omega) hnp
    rwa [hmdiv] at this
  have hmlt : m < k := by
    have := hpp.two_le
    nlinarith
  have hcot := tot_add_le k m (by omega) (Dvd.intro_left _ hm.symm) hmlt
  generalize Nat.minFac k = p at *
  have hc : m ≤ k - Nat.totient k := by omega
  generalize k - Nat.totient k = c at *
  constructor
  · rw [hm]; nlinarith
  · intro he
    have hcm : c = m := by
      by_contra hne
      have : m < c := by omega
      nlinarith
    have hmp : m = p := by
      subst hcm
      have : p * c = c * c := by rw [← hm, he]; ring
      exact (Nat.eq_of_mul_eq_mul_right hmpos this).symm
    rw [hcm, hmp]; exact hpp

end A053194H1

theorem OMA.solution : OMA.R_oeis_a053194_R1.H1 := by
  intro k h
  exact A053194H1.core k h
