module

public import AbcConsequences.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Conditional Proof of the Weak Hall Conjecture from *abc*

Matches the exact definitions `HallIneq` and `HallConjectureExp` from
`FormalConjectures/Wikipedia/Hall.lean`.
-/

@[expose] public section

namespace AbcConsequences

def HallIneq (C : ℝ) (e : ℝ) : Prop :=
  ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |((y ^ 2 - x ^ 3 : ℤ) : ℝ)| > C * (|((x : ℤ) : ℝ)|) ^ e

def HallConjectureExp (e : ℝ) : Prop := ∃ C : ℝ, C > 0 ∧ HallIneq C e

private lemma abs_int_cast_eq_natAbs (z : ℤ) :
    |((z : ℤ) : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · have hz : 0 ≤ (z : ℝ) := by exact_mod_cast (show 0 ≤ z by omega)
    rw [abs_of_nonneg hz]
    simpa using congrArg ((↑) : ℤ → ℝ) (show z = (z.natAbs : ℤ) by omega)
  · have hz : (z : ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
    rw [abs_of_nonpos hz]
    simpa using congrArg ((↑) : ℤ → ℝ) (show -z = (z.natAbs : ℤ) by omega)

private lemma coprime_of_add_eq {a b z : ℕ} (hab : Nat.Coprime a b) (hz : a + z = b) :
    Nat.Coprime a z := by
  refine Nat.coprime_of_dvd fun p hp hpa hpz => ?_
  have hpb : p ∣ b := hz ▸ dvd_add hpa hpz
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  rw [hab.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

private lemma abc_diff_const_bound {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + δ))
    {A B Z : ℕ} (hA : 0 < A) (hB : 0 < B) (hZ : 0 < Z)
    (hsum : A + Z = B ∨ B + Z = A) :
    ((max A B : ℕ) : ℝ) ≤ K * ((radical A : ℝ) * (radical B : ℝ) * (Z : ℝ)) ^ (1 + δ) := by
  let d : ℕ := Nat.gcd A B
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B hA
  have hd_dvd_A : d ∣ A := Nat.gcd_dvd_left A B
  have hd_dvd_B : d ∣ B := Nat.gcd_dvd_right A B
  have hd_dvd_Z : d ∣ Z := by
    rcases hsum with h | h
    · have : Z = B - A := by omega
      rw [this]
      exact Nat.dvd_sub hd_dvd_B hd_dvd_A
    · have : Z = A - B := by omega
      rw [this]
      exact Nat.dvd_sub hd_dvd_A hd_dvd_B
  let a : ℕ := A / d
  let b : ℕ := B / d
  let z : ℕ := Z / d
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hA hd_dvd_A) hd_pos
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hB hd_dvd_B) hd_pos
  have hz : 0 < z := Nat.div_pos (Nat.le_of_dvd hZ hd_dvd_Z) hd_pos
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
  have hrad_bd : radical (a * b * z) ≤ radical A * radical B * z := by
    have ha_le : radical a ≤ radical A := radical_mono_of_dvd hA (Nat.div_dvd_of_dvd hd_dvd_A)
    have hb_le : radical b ≤ radical B := radical_mono_of_dvd hB (Nat.div_dvd_of_dvd hd_dvd_B)
    have hz_le : radical z ≤ z := radical_le_self hz
    calc
      radical (a * b * z) ≤ radical (a * b) * radical z := radical_mul_le _ _
      _ ≤ (radical a * radical b) * radical z := Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ ≤ (radical A * radical B) * z :=
          Nat.mul_le_mul (Nat.mul_le_mul ha_le hb_le) hz_le
  have hrad_real : (radical (a * b * z) : ℝ) ≤
      (radical A : ℝ) * (radical B : ℝ) * ((Z : ℝ) / (d : ℝ)) := by
    have hZ_eq : (z : ℝ) = (Z : ℝ) / (d : ℝ) := by
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      dsimp [z]
      refine (eq_div_iff hdR).mpr ?_
      exact_mod_cast Nat.div_mul_cancel hd_dvd_Z
    rw [← hZ_eq]
    exact_mod_cast hrad_bd
  have hmax_div : ((max A B : ℕ) : ℝ) / (d : ℝ) ≤
      K * ((radical A : ℝ) * (radical B : ℝ) * ((Z : ℝ) / (d : ℝ))) ^ (1 + δ) := by
    have hM_bound : ((max A B : ℕ) : ℝ) / (d : ℝ) ≤
        K * (radical (a * b * z) : ℝ) ^ (1 + δ) := by
      rcases hsum with h | h
      · have hab_z : a + z = b := by
          have hmul : (a + z) * d = b * d := by
            rw [add_mul, Nat.div_mul_cancel hd_dvd_A, Nat.div_mul_cancel hd_dvd_Z,
              Nat.div_mul_cancel hd_dvd_B]
            exact h
          exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
        have hcop_az : Nat.Coprime a z := coprime_of_add_eq hcop_ab hab_z
        have htrip := pairwise_coprime_triple hcop_az hab_z
        have habc_res := habc a z b ha hz hb htrip hab_z
        have hrad_eq : radical (a * z * b) = radical (a * b * z) := by ring_nf
        rw [hrad_eq] at habc_res
        have hmax_eq : max A B = B := max_eq_right (by omega)
        have hbR : (b : ℝ) = (B : ℝ) / (d : ℝ) := by
          have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          dsimp [b]
          refine (eq_div_iff hdR).mpr ?_
          exact_mod_cast Nat.div_mul_cancel hd_dvd_B
        rw [hmax_eq, ← hbR]
        exact habc_res
      · have hba_z : b + z = a := by
          have hmul : (b + z) * d = a * d := by
            rw [add_mul, Nat.div_mul_cancel hd_dvd_B, Nat.div_mul_cancel hd_dvd_Z,
              Nat.div_mul_cancel hd_dvd_A]
            exact h
          exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
        have hcop_bz : Nat.Coprime b z := coprime_of_add_eq hcop_ab.symm hba_z
        have htrip := pairwise_coprime_triple hcop_bz hba_z
        have habc_res := habc b z a hb hz ha htrip hba_z
        have hrad_eq : radical (b * z * a) = radical (a * b * z) := by ring_nf
        rw [hrad_eq] at habc_res
        have hmax_eq : max A B = A := max_eq_left (by omega)
        have haR : (a : ℝ) = (A : ℝ) / (d : ℝ) := by
          have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          dsimp [a]
          refine (eq_div_iff hdR).mpr ?_
          exact_mod_cast Nat.div_mul_cancel hd_dvd_A
        rw [hmax_eq, ← haR]
        exact habc_res
    refine hM_bound.trans ?_
    gcongr
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hdiv_pow : ((radical A : ℝ) * (radical B : ℝ) * ((Z : ℝ) / (d : ℝ))) ^ (1 + δ) =
      ((radical A : ℝ) * (radical B : ℝ) * (Z : ℝ)) ^ (1 + δ) / (d : ℝ) ^ (1 + δ) := by
    have heq : (radical A : ℝ) * (radical B : ℝ) * ((Z : ℝ) / (d : ℝ)) =
        ((radical A : ℝ) * (radical B : ℝ) * (Z : ℝ)) / (d : ℝ) := by ring
    rw [heq, Real.div_rpow (by positivity) hd_posR.le]
  rw [hdiv_pow] at hmax_div
  have hmul := (div_le_iff₀ hd_posR).mp hmax_div
  refine hmul.trans ?_
  have hd_pow_le : (d : ℝ) / (d : ℝ) ^ (1 + δ) ≤ 1 := by
    have hpow_ge : (d : ℝ) ≤ (d : ℝ) ^ (1 + δ) := by
      calc
        (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (d : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
    have hdp : 0 < (d : ℝ) ^ (1 + δ) := by positivity
    exact (div_le_one hdp).mpr hpow_ge
  calc
    K * (((radical A : ℝ) * (radical B : ℝ) * (Z : ℝ)) ^ (1 + δ) / (d : ℝ) ^ (1 + δ)) * (d : ℝ)
        = (K * ((radical A : ℝ) * (radical B : ℝ) * (Z : ℝ)) ^ (1 + δ)) *
            ((d : ℝ) / (d : ℝ) ^ (1 + δ)) := by ring
    _ ≤ (K * ((radical A : ℝ) * (radical B : ℝ) * (Z : ℝ)) ^ (1 + δ)) * 1 := by gcongr
    _ = K * ((radical A : ℝ) * (radical B : ℝ) * (Z : ℝ)) ^ (1 + δ) := mul_one _

/-- Under `AbcConst`, the weak Hall conjecture holds for every `ε > 0`. -/
theorem weak_hall_conjecture_of_abc (habc : AbcConst) (ε : ℝ) (hε : 0 < ε) :
    HallConjectureExp (2⁻¹ - ε) := by
  by_cases h_large : (2 : ℝ)⁻¹ ≤ ε
  · refine ⟨1 / 2, by norm_num, fun x y hxy => ?_⟩
    have hexp_le : (2 : ℝ)⁻¹ - ε ≤ 0 := by linarith
    have hdiff_ge1 : (1 : ℝ) ≤ |((y ^ 2 - x ^ 3 : ℤ) : ℝ)| := by
      have hne : y ^ 2 - x ^ 3 ≠ 0 := sub_ne_zero.mpr hxy
      have habs : 1 ≤ Int.natAbs (y ^ 2 - x ^ 3) := Int.natAbs_pos.mpr hne
      rw [abs_int_cast_eq_natAbs]
      exact_mod_cast habs
    have hpow_le1 : (|((x : ℤ) : ℝ)|) ^ ((2 : ℝ)⁻¹ - ε) ≤ 1 := by
      by_cases hx0 : x = 0
      · subst hx0
        simp only [Int.cast_zero, abs_zero]
        by_cases he0 : (2 : ℝ)⁻¹ - ε = 0
        · rw [he0, Real.rpow_zero]
        · rw [Real.zero_rpow he0]
          norm_num
      · have hx_ge1 : (1 : ℝ) ≤ |((x : ℤ) : ℝ)| := by
          have : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0
          rw [abs_int_cast_eq_natAbs]
          exact_mod_cast this
        calc
          (|((x : ℤ) : ℝ)|) ^ ((2 : ℝ)⁻¹ - ε) ≤ (|((x : ℤ) : ℝ)|) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp_le
          _ = 1 := Real.rpow_zero _
    linarith
  · have hε_lt : ε < (2 : ℝ)⁻¹ := lt_of_not_ge h_large
    let e : ℝ := (2 : ℝ)⁻¹ - ε
    have he_pos : 0 < e := by dsimp [e]; linarith
    let δ : ℝ := ε / 4
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨K, hK_pos, hK⟩ := habc δ hδ_pos
    let M0 : ℝ := K * (2 : ℝ) ^ ((1 + δ) / 2)
    have hM0_pos : 0 < M0 := by positivity
    let C1 : ℝ := (1 / M0) ^ (1 / (1 + δ))
    have hC1_pos : 0 < C1 := by positivity
    let C : ℝ := min (1 / 2) (C1 / 2)
    have hC_pos : 0 < C := lt_min (by norm_num) (by positivity)
    refine ⟨C, hC_pos, fun x y hxy => ?_⟩
    have hZ_eq : |((y ^ 2 - x ^ 3 : ℤ) : ℝ)| = ((Int.natAbs (y ^ 2 - x ^ 3) : ℕ) : ℝ) :=
      abs_int_cast_eq_natAbs (y ^ 2 - x ^ 3)
    have hZ_pos : 0 < Int.natAbs (y ^ 2 - x ^ 3) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
    have hx_abs : |((x : ℤ) : ℝ)| = ((x.natAbs : ℕ) : ℝ) :=
      abs_int_cast_eq_natAbs x
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Int.cast_zero, abs_zero]
      rw [Real.zero_rpow he_pos.ne', mul_zero, hZ_eq]
      exact_mod_cast hZ_pos
    · have hX_pos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
      have hX_ge1 : (1 : ℝ) ≤ (x.natAbs : ℝ) := by exact_mod_cast hX_pos
      have he_le1 : e ≤ 1 := by dsimp [e]; linarith
      have hx_pow_le : (x.natAbs : ℝ) ^ e ≤ (x.natAbs : ℝ) := by
        calc
          (x.natAbs : ℝ) ^ e ≤ (x.natAbs : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 he_le1
          _ = (x.natAbs : ℝ) := Real.rpow_one _
      have hC_le_half : C ≤ 1 / 2 := min_le_left _ _
      by_cases hx_neg : x < 0
      · have hdiff_ge : x.natAbs ≤ Int.natAbs (y ^ 2 - x ^ 3) := by
          have hx3_neg : x ^ 3 ≤ -1 := by
            have hx1 : x ≤ -1 := by omega
            have hsq : 1 ≤ x ^ 2 := by nlinarith
            nlinarith
          have hy2_nn : (0 : ℤ) ≤ y ^ 2 := sq_nonneg y
          have h1 : (x.natAbs : ℤ) = -x := by omega
          have h2 : (-x) ≤ (-x) ^ 3 := by
            have h1x : 1 ≤ -x := by omega
            have hsq : 1 ≤ (-x) ^ 2 := by nlinarith
            nlinarith
          have h3 : (-x) ^ 3 = -(x ^ 3) := by ring
          have h4 : (Int.natAbs (y ^ 2 - x ^ 3) : ℤ) = y ^ 2 - x ^ 3 := by
            rw [← Int.abs_eq_natAbs]
            exact abs_of_nonneg (by linarith)
          omega
        rw [hZ_eq, hx_abs]
        have h1 : C * (x.natAbs : ℝ) ^ e ≤ (1 / 2) * (x.natAbs : ℝ) := by
          have : 0 ≤ (x.natAbs : ℝ) ^ e := by positivity
          have : (x.natAbs : ℝ) ^ ((2 : ℝ)⁻¹ - ε) = (x.natAbs : ℝ) ^ e := rfl
          rw [this]
          nlinarith [hx_pow_le, hC_le_half]
        have h2 : (1 / 2) * (x.natAbs : ℝ) < (x.natAbs : ℝ) := by linarith
        exact h1.trans_lt (h2.trans_le (by exact_mod_cast hdiff_ge))
      · have hx_posZ : 0 < x := by omega
        have hx_cast : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx_posZ.le
        by_cases hy0 : y = 0
        · subst hy0
          rw [hZ_eq, hx_abs]
          have hX3 : x.natAbs ≤ Int.natAbs (0 ^ 2 - x ^ 3) := by
            have : Int.natAbs (0 ^ 2 - x ^ 3) = x.natAbs ^ 3 := by
              have : (0 : ℤ) ^ 2 - x ^ 3 = -((x.natAbs : ℤ) ^ 3) := by rw [hx_cast]; ring
              rw [this, Int.natAbs_neg]
              norm_cast
            rw [this]
            exact Nat.le_self_pow (by decide) _
          have h1 : C * (x.natAbs : ℝ) ^ ((2 : ℝ)⁻¹ - ε) ≤ (1 / 2) * (x.natAbs : ℝ) := by
            have : 0 ≤ (x.natAbs : ℝ) ^ e := by positivity
            have he_eq : (x.natAbs : ℝ) ^ ((2 : ℝ)⁻¹ - ε) = (x.natAbs : ℝ) ^ e := rfl
            rw [he_eq]
            nlinarith [hx_pow_le, hC_le_half]
          have h2 : (1 / 2) * (x.natAbs : ℝ) < (x.natAbs : ℝ) := by linarith
          exact h1.trans_lt (h2.trans_le (by exact_mod_cast hX3))
        · have hY_pos : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
          let X : ℕ := x.natAbs
          let Y : ℕ := y.natAbs
          let Z : ℕ := Int.natAbs (y ^ 2 - x ^ 3)
          have hy_sq : y ^ 2 = (Y ^ 2 : ℤ) := (Int.natAbs_sq y).symm
          have hx_cu : x ^ 3 = (X ^ 3 : ℤ) := by
            dsimp [X]
            rw [← hx_cast]
            norm_cast
          have hZ_cases : X ^ 3 + Z = Y ^ 2 ∨ Y ^ 2 + Z = X ^ 3 := by
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · right
              have hZ_eq_sub : (Z : ℤ) = x ^ 3 - y ^ 2 := by
                dsimp [Z]
                rw [← Int.abs_eq_natAbs, abs_of_neg (sub_neg.mpr hlt)]
                ring
              have hsumZ : ((Y ^ 2 + Z : ℕ) : ℤ) = ((X ^ 3 : ℕ) : ℤ) := by
                push_cast
                rw [← hy_sq, ← hx_cu, hZ_eq_sub]
                ring
              exact_mod_cast hsumZ
            · left
              have hZ_eq_sub : (Z : ℤ) = y ^ 2 - x ^ 3 := by
                dsimp [Z]
                rw [← Int.abs_eq_natAbs, abs_of_pos (sub_pos.mpr hgt)]
              have hsumZ : ((X ^ 3 + Z : ℕ) : ℤ) = ((Y ^ 2 : ℕ) : ℤ) := by
                push_cast
                rw [← hy_sq, ← hx_cu, hZ_eq_sub]
                ring
              exact_mod_cast hsumZ
          by_cases hY_big : 2 * X ^ 3 ≤ Y ^ 2
          · have hZ_ge : X ^ 3 ≤ Z := by omega
            have hX_le_Z : X ≤ Z := (Nat.le_self_pow (by decide) X).trans hZ_ge
            rw [hZ_eq, hx_abs]
            have h1 : C * (X : ℝ) ^ ((2 : ℝ)⁻¹ - ε) ≤ (1 / 2) * (X : ℝ) := by
              have : 0 ≤ (X : ℝ) ^ e := by positivity
              have he_eq : (X : ℝ) ^ ((2 : ℝ)⁻¹ - ε) = (X : ℝ) ^ e := rfl
              rw [he_eq]
              nlinarith [hx_pow_le, hC_le_half]
            have h2 : (1 / 2) * (X : ℝ) < (X : ℝ) := by linarith
            exact h1.trans_lt (h2.trans_le (by exact_mod_cast hX_le_Z))
          · have hY_lt : Y ^ 2 < 2 * X ^ 3 := by omega
            have hA_pos : 0 < X ^ 3 := pow_pos hX_pos 3
            have hB_pos : 0 < Y ^ 2 := pow_pos hY_pos 2
            have hsum' : Y ^ 2 + Z = X ^ 3 ∨ X ^ 3 + Z = Y ^ 2 := hZ_cases.symm
            have hmax_bd := abc_diff_const_bound hK_pos hδ_pos hK hB_pos hA_pos hZ_pos hsum'
            have hX3_le_max : ((X ^ 3 : ℕ) : ℝ) ≤ ((max (Y ^ 2) (X ^ 3) : ℕ) : ℝ) := by
              exact_mod_cast le_max_right (Y ^ 2) (X ^ 3)
            have hrad_B : (radical (Y ^ 2) : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (3 / 2 : ℝ) := by
              have hrY : (radical (Y ^ 2) : ℝ) ≤ (Y : ℝ) := by
                exact_mod_cast (radical_pow_le Y 2).trans (radical_le_self hY_pos)
              refine hrY.trans ?_
              have hY2_R : (Y : ℝ) ^ 2 ≤ 2 * (X : ℝ) ^ 3 := by exact_mod_cast hY_lt.le
              have hsqrt : (Y : ℝ) = ((Y : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg Y)]
                norm_num
              rw [hsqrt]
              calc
                ((Y : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ (2 * (X : ℝ) ^ 3) ^ (1 / 2 : ℝ) :=
                    Real.rpow_le_rpow (by positivity) hY2_R (by norm_num)
                _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) ^ (3 : ℝ)) ^ (1 / 2 : ℝ) := by
                    rw [Real.mul_rpow (by norm_num) (by positivity)]
                    norm_cast
                _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 2 : ℝ) := by
                    rw [← Real.rpow_mul (Nat.cast_nonneg X)]
                    norm_num
            have hrad_A : (radical (X ^ 3) : ℝ) ≤ (X : ℝ) := by
              exact_mod_cast (radical_pow_le X 3).trans (radical_le_self hX_pos)
            have hprod_bd :
                (radical (Y ^ 2) : ℝ) * (radical (X ^ 3) : ℝ) * (Z : ℝ) ≤
                  (2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (5 / 2 : ℝ) * (Z : ℝ) := by
              have hZX : 0 ≤ (Z : ℝ) := by positivity
              have h1 : (radical (Y ^ 2) : ℝ) * (radical (X ^ 3) : ℝ) ≤
                  ((2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 2 : ℝ)) * (X : ℝ) :=
                mul_le_mul hrad_B hrad_A (by positivity) (by positivity)
              have h2 : ((2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 2 : ℝ)) * (X : ℝ) =
                  (2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (5 / 2 : ℝ) := by
                have hXexp : (X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) = (X : ℝ) ^ (5 / 2 : ℝ) := by
                  calc
                    (X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ)
                        = (X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                    _ = (X : ℝ) ^ ((3 / 2 : ℝ) + 1) :=
                        (Real.rpow_add (Nat.cast_pos.mpr hX_pos) (3 / 2) 1).symm
                    _ = (X : ℝ) ^ (5 / 2 : ℝ) := by norm_num
                rw [mul_assoc, hXexp]
              rw [h2] at h1
              exact mul_le_mul_of_nonneg_right h1 hZX
            have hpow_bd :
                (X : ℝ) ^ (3 : ℝ) ≤
                  M0 * (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) * (Z : ℝ) ^ (1 + δ) := by
              have hcast3 : ((X ^ 3 : ℕ) : ℝ) = (X : ℝ) ^ (3 : ℝ) := by norm_cast
              calc
                (X : ℝ) ^ (3 : ℝ) ≤ ((max (Y ^ 2) (X ^ 3) : ℕ) : ℝ) := by
                    rw [← hcast3]; exact hX3_le_max
                _ ≤ K * ((radical (Y ^ 2) : ℝ) * (radical (X ^ 3) : ℝ) * (Z : ℝ)) ^ (1 + δ) := hmax_bd
                _ ≤ K * ((2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (5 / 2 : ℝ) * (Z : ℝ)) ^ (1 + δ) := by
                    gcongr
                _ = K * (((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 + δ) * ((X : ℝ) ^ (5 / 2 : ℝ)) ^ (1 + δ) *
                      (Z : ℝ) ^ (1 + δ)) := by
                    rw [Real.mul_rpow (by positivity) (by positivity),
                      Real.mul_rpow (by positivity) (by positivity)]
                _ = M0 * (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) * (Z : ℝ) ^ (1 + δ) := by
                    dsimp [M0]
                    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg X)]
                    ring_nf
            have hdiv_X : (X : ℝ) ^ (3 - (5 / 2 : ℝ) * (1 + δ)) ≤
                M0 * (Z : ℝ) ^ (1 + δ) := by
              have hXp : 0 < (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) := by positivity
              rw [Real.rpow_sub (Nat.cast_pos.mpr hX_pos)]
              exact (div_le_iff₀ hXp).mpr (by linarith [hpow_bd])
            have hZ_pow_ge : C1 ^ (1 + δ) * (X : ℝ) ^ (3 - (5 / 2 : ℝ) * (1 + δ)) ≤
                (Z : ℝ) ^ (1 + δ) := by
              have hC1pow : C1 ^ (1 + δ) = 1 / M0 := by
                dsimp [C1]
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
              rw [hC1pow]
              have : (1 / M0) * (X : ℝ) ^ (3 - (5 / 2 : ℝ) * (1 + δ)) ≤
                  (1 / M0) * (M0 * (Z : ℝ) ^ (1 + δ)) := by gcongr
              have hMne : M0 ≠ 0 := hM0_pos.ne'
              simpa [div_eq_mul_inv, mul_assoc, hMne] using this
            have hZ_ge : C1 * (X : ℝ) ^ ((3 - (5 / 2 : ℝ) * (1 + δ)) / (1 + δ)) ≤ (Z : ℝ) := by
              have hexp_nn : 0 ≤ 1 / (1 + δ) := by positivity
              have h1 : (C1 ^ (1 + δ) * (X : ℝ) ^ (3 - (5 / 2 : ℝ) * (1 + δ))) ^ (1 / (1 + δ)) ≤
                  ((Z : ℝ) ^ (1 + δ)) ^ (1 / (1 + δ)) :=
                Real.rpow_le_rpow (by positivity) hZ_pow_ge hexp_nn
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hC1_pos.le, ← Real.rpow_mul (Nat.cast_nonneg X),
                ← Real.rpow_mul (Nat.cast_nonneg Z),
                mul_one_div_cancel (by positivity), Real.rpow_one, Real.rpow_one] at h1
              simpa [div_eq_mul_inv] using h1
            have hexp_cmp : e ≤ (3 - (5 / 2 : ℝ) * (1 + δ)) / (1 + δ) := by
              have h1d : 0 < 1 + δ := by positivity
              rw [le_div_iff₀ h1d]
              have hsq : 0 ≤ δ * δ := mul_self_nonneg δ
              dsimp [e, δ]
              nlinarith
            have hXp_mono : (X : ℝ) ^ e ≤ (X : ℝ) ^ ((3 - (5 / 2 : ℝ) * (1 + δ)) / (1 + δ)) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_cmp
            have hC_lt_C1 : C < C1 := by
              calc
                C ≤ C1 / 2 := min_le_right _ _
                _ < C1 := by linarith
            rw [hZ_eq, hx_abs]
            have hXp_pos : 0 < (X : ℝ) ^ e := by positivity
            have he_eq : (X : ℝ) ^ ((2 : ℝ)⁻¹ - ε) = (X : ℝ) ^ e := rfl
            rw [he_eq]
            calc
              C * (X : ℝ) ^ e < C1 * (X : ℝ) ^ e := by gcongr
              _ ≤ C1 * (X : ℝ) ^ ((3 - (5 / 2 : ℝ) * (1 + δ)) / (1 + δ)) := by gcongr
              _ ≤ (Z : ℝ) := hZ_ge

end AbcConsequences
