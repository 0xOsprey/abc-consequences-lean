module

public import AbcConsequences.Basic
public import Mathlib.NumberTheory.Primorial

/-! # Conditional Finiteness in Brocard's Problem from *abc* (Overholt 1993) -/

@[expose] public section

namespace AbcConsequences

private lemma prime_le_of_dvd_factorial {p n : ℕ} (hp : p.Prime) (hdvd : p ∣ n.factorial) : p ≤ n := by
  induction n with
  | zero =>
      rw [Nat.factorial_zero] at hdvd
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hp.two_le; omega)
  | succ n ih =>
      rw [Nat.factorial_succ] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos n) h1
      · exact (ih h2).trans (Nat.le_succ n)

private lemma radical_factorial_le (n : ℕ) : radical n.factorial ≤ primorial n := by
  unfold radical
  have hsub : n.factorial.primeFactors ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := prime_le_of_dvd_factorial hprime hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hprime⟩
  rw [primorial]
  exact radical_subset_le hsub fun p hp => (Finset.mem_filter.mp hp).2.one_le

private lemma factorial_shift_ge (t : ℕ) : (t + 8192).factorial ≥ 8192 ^ t := by
  induction t with
  | zero => exact Nat.factorial_pos 8192
  | succ t ih =>
      rw [Nat.succ_add, Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) ih

/-- Under `AbcConst`, there are only finitely many integers `n` for which `n! + 1` is a square. -/
theorem brocard_finite_of_abc (habc : AbcConst) :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2}.Finite := by
  obtain ⟨K, hK_pos, hK⟩ := habc (1 / 2) (by norm_num)
  let M0 : ℕ := Nat.ceil (K ^ 4) + 1
  let B : ℕ := 8192 + 12 * 8192 + M0
  refine (Set.finite_Iic B).subset ?_
  intro n ⟨m, hm⟩
  by_contra hgt
  have hn_gt : B < n := Set.notMem_Iic.mp hgt
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    have := Nat.factorial_pos n
    omega
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hm2_pos : 0 < m ^ 2 := pow_pos hm_pos 2
  have hsum : 1 + n.factorial = m ^ 2 := by omega
  have htrip := pairwise_coprime_triple (Nat.coprime_one_left n.factorial) hsum
  have habc_res := hK 1 n.factorial (m ^ 2) Nat.one_pos hfac_pos hm2_pos htrip hsum
  have hexp : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [hexp] at habc_res
  have hrad : radical (1 * n.factorial * m ^ 2) ≤ 4 ^ n * m := by
    have hfac4 : radical n.factorial ≤ 4 ^ n :=
      (radical_factorial_le n).trans (primorial_le_four_pow n)
    have hm2_le : radical (m ^ 2) ≤ m :=
      (radical_pow_le m 2).trans (radical_le_self hm_pos)
    calc
      radical (1 * n.factorial * m ^ 2) = radical (n.factorial * m ^ 2) := by ring_nf
      _ ≤ radical n.factorial * radical (m ^ 2) := radical_mul_le _ _
      _ ≤ 4 ^ n * m := Nat.mul_le_mul hfac4 hm2_le
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hpow_le : (m : ℝ) ^ (2 : ℝ) ≤ K * (8 : ℝ) ^ n * (m : ℝ) ^ (3 / 2 : ℝ) := by
    have hm2_eq : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ (2 : ℝ) := by norm_cast
    have hrad_R : (radical (1 * n.factorial * m ^ 2) : ℝ) ≤ (4 : ℝ) ^ n * (m : ℝ) := by
      exact_mod_cast hrad
    calc
      (m : ℝ) ^ (2 : ℝ) ≤ K * (radical (1 * n.factorial * m ^ 2) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← hm2_eq]; exact habc_res
      _ ≤ K * ((4 : ℝ) ^ n * (m : ℝ)) ^ (3 / 2 : ℝ) := by gcongr
      _ = K * (((4 : ℝ) ^ n) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hmR_pos.le]
      _ = K * (8 : ℝ) ^ n * (m : ℝ) ^ (3 / 2 : ℝ) := by
          have h4_eq : ((4 : ℝ) ^ n) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ n := by
            have h4n : (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n := by norm_num
            rw [h4n, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (2 * n),
              ← Real.rpow_mul (by norm_num)]
            have hexp8 : ((2 * n : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 * n : ℕ) : ℝ) := by
              push_cast; ring
            rw [hexp8, Real.rpow_natCast, pow_mul]
            norm_num
          rw [h4_eq]
          ring
  have hm_half : (m : ℝ) ^ (1 / 2 : ℝ) ≤ K * (8 : ℝ) ^ n := by
    have hm32 : 0 < (m : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hdiv : (m : ℝ) ^ (2 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) ≤ K * (8 : ℝ) ^ n :=
      (div_le_iff₀ hm32).mpr hpow_le
    have hsub : (m : ℝ) ^ (2 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub hmR_pos]
      norm_num
    rwa [hsub] at hdiv
  have hm_sq : (m ^ 2 : ℝ) ≤ K ^ 4 * (4096 : ℝ) ^ n := by
    have h4 := pow_le_pow_left₀ (by positivity) hm_half 4
    have hL : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = (m : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hmR_pos.le]
      norm_num
    have hR : (K * (8 : ℝ) ^ n) ^ 4 = K ^ 4 * (4096 : ℝ) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 4, pow_mul]
      norm_num
    rw [hL, hR] at h4
    exact_mod_cast h4
  have hfac_lt_nat : n.factorial < M0 * 4096 ^ n := by
    have hlt_R : (n.factorial : ℝ) < (M0 : ℝ) * (4096 : ℝ) ^ n := by
      have hm_gt : (n.factorial : ℝ) < (m : ℝ) ^ 2 := by
        exact_mod_cast (show n.factorial < m ^ 2 by omega)
      have hK4_lt : K ^ 4 < (M0 : ℝ) := by
        have h1 : K ^ 4 ≤ (Nat.ceil (K ^ 4) : ℝ) := Nat.le_ceil _
        dsimp [M0]
        push_cast
        linarith
      have h4096_pos : (0 : ℝ) < (4096 : ℝ) ^ n := by positivity
      calc
        (n.factorial : ℝ) < (m : ℝ) ^ 2 := hm_gt
        _ ≤ K ^ 4 * (4096 : ℝ) ^ n := hm_sq
        _ < (M0 : ℝ) * (4096 : ℝ) ^ n := mul_lt_mul_of_pos_right hK4_lt h4096_pos
    exact_mod_cast hlt_R
  let t : ℕ := n - 8192
  have hn_eq : t + 8192 = n := by omega
  have ht_ge : 12 * 8192 + M0 ≤ t := by omega
  have hfac_ge : 8192 ^ t ≤ n.factorial := by
    rw [← hn_eq]
    exact factorial_shift_ge t
  have h2t_ge : 4096 ^ 8192 * M0 ≤ 2 ^ t := by
    have hpow_mono : 2 ^ (12 * 8192 + M0) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht_ge
    have hsplit : 2 ^ (12 * 8192 + M0) = 4096 ^ 8192 * 2 ^ M0 := by
      rw [pow_add, pow_mul, show (2 ^ 12 : ℕ) = 4096 by norm_num]
    have hM0_le : M0 ≤ 2 ^ M0 := Nat.lt_two_pow_self.le
    rw [hsplit] at hpow_mono
    exact (Nat.mul_le_mul_left (4096 ^ 8192) hM0_le).trans hpow_mono
  have h8192_pow : M0 * 4096 ^ n ≤ 8192 ^ t := by
    have h8192_eq : 8192 ^ t = 2 ^ t * 4096 ^ t := by
      rw [show (8192 : ℕ) = 2 * 4096 by norm_num, mul_pow]
    have h4096_eq : 4096 ^ n = 4096 ^ t * 4096 ^ 8192 := by
      rw [← pow_add, hn_eq]
    rw [h8192_eq, h4096_eq]
    calc
      M0 * (4096 ^ t * 4096 ^ 8192) = (4096 ^ 8192 * M0) * 4096 ^ t := by
          rw [mul_comm (4096 ^ t) (4096 ^ 8192), ← mul_assoc, mul_comm M0 (4096 ^ 8192)]
      _ ≤ 2 ^ t * 4096 ^ t := Nat.mul_le_mul_right _ h2t_ge
  have : M0 * 4096 ^ n ≤ n.factorial := h8192_pow.trans hfac_ge
  omega

end AbcConsequences
