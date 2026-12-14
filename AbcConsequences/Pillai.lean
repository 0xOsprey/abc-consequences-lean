module

public import AbcConsequences.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Conditional Proof of Pillai's Conjecture from *abc*

Matches the exact theorem signature of `Catalan.pillais_conjecture` in
`FormalConjectures/Wikipedia/Catalan.lean`.
-/

@[expose] public section

namespace AbcConsequences

private lemma pillai_recip_le {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hne : (m, n) ≠ (2, 2)) :
    (1 / (m : ℝ)) + 1 / (n : ℝ) ≤ 5 / 6 := by
  by_cases hm3 : 3 ≤ m
  · have hm_le : (1 / (m : ℝ)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
    have hn_le : (1 / (n : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith
  · have hm2 : m = 2 := by omega
    subst hm2
    have hn3 : 3 ≤ n := by
      by_contra hn2
      have : n = 2 := by omega
      exact hne (by simp [this])
    have hn_le : (1 / (n : ℝ)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn3)
    linarith [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num]

private lemma pillai_rpow_le {a x n B : ℕ} (ha : 0 < a) (hx : 0 < x) (hn : 0 < n)
    (hle : a * x ^ n ≤ B) : (x : ℝ) ≤ (B : ℝ) ^ (1 / (n : ℝ)) := by
  have hx_le : x ^ n ≤ B := (Nat.le_mul_of_pos_left (x ^ n) ha).trans hle
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : (x : ℝ) = ((x : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_mul hx0, mul_one_div_cancel hnR, Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have hcast : ((x : ℝ) ^ (n : ℝ)) = ((x ^ n : ℕ) : ℝ) := by norm_cast
  rw [hcast]
  exact_mod_cast hx_le

/-- Under `AbcConst`, Pillai's equation `a * x^n - b * y^m = c` has finitely many solutions
with `1 < x, y, m, n` and `(m, n) ≠ (2, 2)`. -/
theorem pillais_conjecture_of_abc (habc : AbcConst) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x ^ n - b * y ^ m = c }.Finite := by
  obtain ⟨K, hK_pos, hK⟩ := habc (1 / 10) (by norm_num)
  let C0 : ℝ := K * (c : ℝ) * ((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ)
  have hC0_pos : 0 < C0 := by positivity
  let M : ℕ := max 2 (Nat.ceil (C0 ^ (12 : ℝ)))
  have hIic : (Set.Iic M ×ˢ Set.Iic M ×ˢ Set.Iic M ×ˢ Set.Iic M :
      Set (ℕ × ℕ × ℕ × ℕ)).Finite :=
    Set.finite_Iic M |>.prod (Set.finite_Iic M |>.prod (Set.finite_Iic M |>.prod (Set.finite_Iic M)))
  refine hIic.subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hne, hsub⟩
  have hx_pos : 0 < x := by omega
  have hy_pos : 0 < y := by omega
  have hadd : b * y ^ m + c = a * x ^ n := by
    have hle : b * y ^ m < a * x ^ n := by
      by_contra hge
      have : a * x ^ n - b * y ^ m = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hge)
      omega
    omega
  let d : ℕ := Nat.gcd (b * y ^ m) c
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hc
  have hd_le_c : d ≤ c := Nat.gcd_le_right _ hc
  have hd_dvd_by : d ∣ b * y ^ m := Nat.gcd_dvd_left _ _
  have hd_dvd_c : d ∣ c := Nat.gcd_dvd_right _ _
  have hd_dvd_ax : d ∣ a * x ^ n := by
    rw [← hadd]
    exact Nat.dvd_add hd_dvd_by hd_dvd_c
  let u : ℕ := b * y ^ m / d
  let v : ℕ := c / d
  let w : ℕ := a * x ^ n / d
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hb (pow_pos hy_pos m)) hd_dvd_by) hd_pos
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hc hd_dvd_c) hd_pos
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos ha (pow_pos hx_pos n)) hd_dvd_ax) hd_pos
  have huv : u + v = w := by
    have hmul : (u + v) * d = w * d := by
      rw [add_mul, Nat.div_mul_cancel hd_dvd_by, Nat.div_mul_cancel hd_dvd_c,
        Nat.div_mul_cancel hd_dvd_ax]
      exact hadd
    exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
  have hcop_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hd_pos
  have htrip := pairwise_coprime_triple hcop_uv huv
  have habc_res := hK u v w hu hv hw htrip huv
  have hexp : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
  rw [hexp] at habc_res
  have hrad_bd : radical (u * v * w) ≤ (a * b * c) * x * y := by
    have hu_le : radical u ≤ b * y := by
      calc
        radical u ≤ radical (b * y ^ m) :=
            radical_mono_of_dvd (Nat.mul_pos hb (pow_pos hy_pos m)) (Nat.div_dvd_of_dvd hd_dvd_by)
        _ ≤ radical b * radical (y ^ m) := radical_mul_le _ _
        _ ≤ radical b * radical y := Nat.mul_le_mul_left _ (radical_pow_le _ _)
        _ ≤ b * y := Nat.mul_le_mul (radical_le_self hb) (radical_le_self hy_pos)
    have hv_le : radical v ≤ c := by
      calc
        radical v ≤ radical c := radical_mono_of_dvd hc (Nat.div_dvd_of_dvd hd_dvd_c)
        _ ≤ c := radical_le_self hc
    have hw_le : radical w ≤ a * x := by
      calc
        radical w ≤ radical (a * x ^ n) :=
            radical_mono_of_dvd (Nat.mul_pos ha (pow_pos hx_pos n)) (Nat.div_dvd_of_dvd hd_dvd_ax)
        _ ≤ radical a * radical (x ^ n) := radical_mul_le _ _
        _ ≤ radical a * radical x := Nat.mul_le_mul_left _ (radical_pow_le _ _)
        _ ≤ a * x := Nat.mul_le_mul (radical_le_self ha) (radical_le_self hx_pos)
    calc
      radical (u * v * w) ≤ radical (u * v) * radical w := radical_mul_le _ _
      _ ≤ (radical u * radical v) * radical w := Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ ≤ (b * y * c) * (a * x) := Nat.mul_le_mul (Nat.mul_le_mul hu_le hv_le) hw_le
      _ = (a * b * c) * x * y := by ring
  let W : ℝ := (a * x ^ n : ℕ)
  have hW_ge4 : (4 : ℝ) ≤ W := by
    have hx2 : 2 ≤ x := hx
    have hn2 : 2 ≤ n := hn
    have h4 : 4 ≤ a * x ^ n := by
      have : 4 ≤ x ^ n := calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ x ^ 2 := Nat.pow_le_pow_left hx2 2
        _ ≤ x ^ n := Nat.pow_le_pow_right hx_pos hn2
      nlinarith
    dsimp [W]
    exact_mod_cast h4
  have hW_pos : 0 < W := by linarith
  have hW_ge1 : 1 ≤ W := by linarith
  have hx_bd : (x : ℝ) ≤ W ^ (1 / (n : ℝ)) :=
    pillai_rpow_le ha hx_pos (by omega) le_rfl
  have hy_bd : (y : ℝ) ≤ W ^ (1 / (m : ℝ)) :=
    pillai_rpow_le hb hy_pos (by omega) (by omega)
  have hrecip : (1 / (n : ℝ)) + 1 / (m : ℝ) ≤ 5 / 6 := by
    rw [add_comm]
    exact pillai_recip_le hm hn (fun h => hne h)
  have hrad_real : (radical (u * v * w) : ℝ) ≤ ((a * b * c : ℕ) : ℝ) * W ^ (5 / 6 : ℝ) := by
    calc
      (radical (u * v * w) : ℝ) ≤ ((a * b * c : ℕ) : ℝ) * (x : ℝ) * (y : ℝ) := by
          exact_mod_cast hrad_bd
      _ ≤ ((a * b * c : ℕ) : ℝ) * W ^ (1 / (n : ℝ)) * W ^ (1 / (m : ℝ)) := by gcongr
      _ = ((a * b * c : ℕ) : ℝ) * (W ^ (1 / (n : ℝ)) * W ^ (1 / (m : ℝ))) := by ring
      _ = ((a * b * c : ℕ) : ℝ) * W ^ ((1 / (n : ℝ)) + 1 / (m : ℝ)) := by
          rw [← Real.rpow_add hW_pos]
      _ ≤ ((a * b * c : ℕ) : ℝ) * W ^ (5 / 6 : ℝ) := by gcongr
  have hw_ge_W_div : W / (c : ℝ) ≤ (w : ℝ) := by
    have hd_le_R : (d : ℝ) ≤ (c : ℝ) := by exact_mod_cast hd_le_c
    have hc_posR : (0 : ℝ) < c := by exact_mod_cast hc
    have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hwd : (w : ℝ) * (d : ℝ) = W := by
      dsimp [w, W]
      exact_mod_cast Nat.div_mul_cancel hd_dvd_ax
    calc
      W / (c : ℝ) ≤ W / (d : ℝ) := div_le_div_of_nonneg_left hW_pos.le hd_posR hd_le_R
      _ = (w : ℝ) := (eq_div_iff hd_posR.ne').mpr hwd |>.symm
  have hW_ineq : W ≤ C0 * W ^ (11 / 12 : ℝ) := by
    have h1 : W / (c : ℝ) ≤ K * (((a * b * c : ℕ) : ℝ) * W ^ (5 / 6 : ℝ)) ^ (11 / 10 : ℝ) :=
      hw_ge_W_div.trans (habc_res.trans (by gcongr))
    have hc_posR : (0 : ℝ) < c := by exact_mod_cast hc
    have h2 : W ≤ (c : ℝ) * (K * (((a * b * c : ℕ) : ℝ) * W ^ (5 / 6 : ℝ)) ^ (11 / 10 : ℝ)) := by
      have := (div_le_iff₀ hc_posR).mp h1
      linarith
    refine h2.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hW_pos.le]
    dsimp [C0]
    ring_nf
  have hW_pow : W ^ (1 / 12 : ℝ) ≤ C0 := by
    have hpow11 : 0 < W ^ (11 / 12 : ℝ) := by positivity
    have hdiv : W / W ^ (11 / 12 : ℝ) ≤ C0 := (div_le_iff₀ hpow11).mpr hW_ineq
    have : W / W ^ (11 / 12 : ℝ) = W ^ (1 / 12 : ℝ) := by
      nth_rw 1 [← Real.rpow_one W]
      rw [← Real.rpow_sub hW_pos]
      norm_num
    simpa [this] using hdiv
  have hW_bd : W ≤ C0 ^ (12 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hW_pow (by norm_num : (0 : ℝ) ≤ 12)
    rw [← Real.rpow_mul hW_pos.le, show (1 / 12 : ℝ) * 12 = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hW_nat : a * x ^ n ≤ M := by
    have hceil : ((a * x ^ n : ℕ) : ℝ) ≤ (Nat.ceil (C0 ^ (12 : ℝ)) : ℝ) :=
      hW_bd.trans (Nat.le_ceil _)
    have hNat : a * x ^ n ≤ Nat.ceil (C0 ^ (12 : ℝ)) := by exact_mod_cast hceil
    exact hNat.trans (le_max_right 2 _)
  have hx_M : x ≤ M := by
    have h1 : x ≤ x ^ n := Nat.le_self_pow (by omega) x
    exact (h1.trans (Nat.le_mul_of_pos_left _ ha)).trans hW_nat
  have hy_M : y ≤ M := by
    have hby : b * y ^ m ≤ a * x ^ n := by omega
    have h1 : y ≤ y ^ m := Nat.le_self_pow (by omega) y
    exact ((h1.trans (Nat.le_mul_of_pos_left _ hb)).trans hby).trans hW_nat
  have hm_M : m ≤ M := by
    have hby : b * y ^ m ≤ a * x ^ n := by omega
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ y ^ m := Nat.pow_le_pow_left hy m
    exact ((h1.le.trans h2).trans (Nat.le_mul_of_pos_left _ hb)).trans (hby.trans hW_nat)
  have hn_M : n ≤ M := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ x ^ n := Nat.pow_le_pow_left hx n
    exact ((h1.le.trans h2).trans (Nat.le_mul_of_pos_left _ ha)).trans hW_nat
  exact ⟨hx_M, hy_M, hm_M, hn_M⟩

end AbcConsequences
