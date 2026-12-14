module

public import AbcConsequences.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Conditional Proof of the Fermat–Catalan Conjecture from *abc*

Matches the exact definitions `FermatCatalanSet'` and `FermatCatalanSet` from
`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`.
-/

@[expose] public section

namespace AbcConsequences

open scoped Function

def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
  { f : Fin 6 → ℕ |
      (∀ i, 0 < f i) ∧
      (({0, 1, 2} : Set (Fin 6)).Pairwise (Nat.Coprime on f)) ∧
      (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
      ∑ i ∈ Finset.Icc 3 5, (1 / (f i : ℝ)) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
  (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

private lemma recip_sum_le_41_42_sorted {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hbc : b ≤ c)
    (h : (1 / (a : ℝ)) + 1 / (b : ℝ) + 1 / (c : ℝ) < 1) :
    (1 / (a : ℝ)) + 1 / (b : ℝ) + 1 / (c : ℝ) ≤ 41 / 42 := by
  have ha2 : 2 ≤ a := by
    by_contra ha1
    have : a = 1 := by omega
    subst this
    have h0 : 0 < (1 / (b : ℝ)) + 1 / (c : ℝ) := by positivity
    linarith [show (1 / ((1 : ℕ) : ℝ)) = 1 by norm_num]
  by_cases ha_ge4 : 4 ≤ a
  · have ha_le : (1 / (a : ℝ)) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha_ge4)
    have hb_le : (1 / (b : ℝ)) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (ha_ge4.trans hab))
    have hc_le : (1 / (c : ℝ)) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (ha_ge4.trans (hab.trans hbc)))
    linarith
  · have ha23 : a = 2 ∨ a = 3 := by omega
    rcases ha23 with rfl | rfl
    · have hb3 : 3 ≤ b := by
        by_contra hb2
        have : b = 2 := by omega
        subst this
        have hpos : 0 < (1 / (c : ℝ)) := by positivity
        linarith [show (1 / ((2 : ℕ) : ℝ)) + 1 / ((2 : ℕ) : ℝ) = 1 by norm_num]
      by_cases hb_ge7 : 7 ≤ b
      · have hb_le : (1 / (b : ℝ)) ≤ 1 / 7 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb_ge7)
        have hc_le : (1 / (c : ℝ)) ≤ 1 / 7 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hb_ge7.trans hbc))
        linarith [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num]
      · have hb_cases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
        rcases hb_cases with rfl | rfl | rfl | rfl
        · have hc7 : 7 ≤ c := by
            by_contra hc6
            have : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> norm_num at h
          have hc_le : (1 / (c : ℝ)) ≤ 1 / 7 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc7)
          linarith [show (1 / ((2 : ℕ) : ℝ)) + 1 / ((3 : ℕ) : ℝ) = 5 / 6 by norm_num]
        · have hc5 : 5 ≤ c := by
            by_contra hc4
            have : c = 4 := by omega
            subst this
            norm_num at h
          have hc_le : (1 / (c : ℝ)) ≤ 1 / 5 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc5)
          linarith [show (1 / ((2 : ℕ) : ℝ)) + 1 / ((4 : ℕ) : ℝ) = 3 / 4 by norm_num]
        · have hc_le : (1 / (c : ℝ)) ≤ 1 / 5 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hbc)
          linarith [show (1 / ((2 : ℕ) : ℝ)) + 1 / ((5 : ℕ) : ℝ) = 7 / 10 by norm_num]
        · have hc_le : (1 / (c : ℝ)) ≤ 1 / 6 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hbc)
          linarith [show (1 / ((2 : ℕ) : ℝ)) + 1 / ((6 : ℕ) : ℝ) = 2 / 3 by norm_num]
    · by_cases hb3 : b = 3
      · subst hb3
        have hc4 : 4 ≤ c := by
          by_contra hc3
          have : c = 3 := by omega
          subst this
          norm_num at h
        have hc_le : (1 / (c : ℝ)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc4)
        linarith [show (1 / ((3 : ℕ) : ℝ)) + 1 / ((3 : ℕ) : ℝ) = 2 / 3 by norm_num]
      · have hb4 : 4 ≤ b := by omega
        have hb_le : (1 / (b : ℝ)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb4)
        have hc_le : (1 / (c : ℝ)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hb4.trans hbc))
        linarith [show (1 / ((3 : ℕ) : ℝ)) = 1 / 3 by norm_num]

private lemma recip_sum_le_41_42 {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) < 1) :
    (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) ≤ 41 / 42 := by
  rcases le_total m n with hmn | hnm
  · rcases le_total n k with hnk | hkn
    · exact recip_sum_le_41_42_sorted hm hn hk hmn hnk h
    · rcases le_total m k with hmk | hkm
      · have h' : (1 / (m : ℝ)) + 1 / (k : ℝ) + 1 / (n : ℝ) < 1 := by linarith
        linarith [recip_sum_le_41_42_sorted hm hk hn hmk hkn h']
      · have h' : (1 / (k : ℝ)) + 1 / (m : ℝ) + 1 / (n : ℝ) < 1 := by linarith
        linarith [recip_sum_le_41_42_sorted hk hm hn hkm hmn h']
  · rcases le_total m k with hmk | hkm
    · have h' : (1 / (n : ℝ)) + 1 / (m : ℝ) + 1 / (k : ℝ) < 1 := by linarith
      linarith [recip_sum_le_41_42_sorted hn hm hk hnm hmk h']
    · rcases le_total n k with hnk | hkn
      · have h' : (1 / (n : ℝ)) + 1 / (k : ℝ) + 1 / (m : ℝ) < 1 := by linarith
        linarith [recip_sum_le_41_42_sorted hn hk hm hnk hkm h']
      · have h' : (1 / (k : ℝ)) + 1 / (n : ℝ) + 1 / (m : ℝ) < 1 := by linarith
        linarith [recip_sum_le_41_42_sorted hk hn hm hkn hnm h']

private lemma nat_rpow_recip_le {x c : ℕ} {e : ℕ} (hx : 0 < x) (he : 0 < e)
    (hle : x ^ e ≤ c) : (x : ℝ) ≤ (c : ℝ) ^ (1 / (e : ℝ)) := by
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have h1 : (x : ℝ) = ((x : ℝ) ^ (e : ℝ)) ^ (1 / (e : ℝ)) := by
    rw [← Real.rpow_mul hx0, mul_one_div_cancel heR, Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have hcast : ((x : ℝ) ^ (e : ℝ)) = ((x ^ e : ℕ) : ℝ) := by norm_cast
  rw [hcast]
  exact_mod_cast hle

/-- Under `AbcFinite`, the Fermat–Catalan solution set `FermatCatalanSet` is finite. -/
theorem fermat_catalan_of_abc (habc : AbcFinite) : FermatCatalanSet.Finite := by
  let E : Set (ℕ × ℕ × ℕ) :=
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical (a * b * c) : ℝ) ^ (1 + (1 / 84 : ℝ)) < c}
  have hE_fin : E.Finite := habc (1 / 84) (by norm_num)
  refine hE_fin.subset ?_
  rintro ⟨A, B, C⟩ ⟨f, hf, hEq⟩
  obtain ⟨hAeq, hBeq, hCeq⟩ : f 0 ^ f 3 = A ∧ f 1 ^ f 4 = B ∧ f 2 ^ f 5 = C := by
    simpa using hEq
  subst hAeq hBeq hCeq
  rcases hf with ⟨hpos, hcop, hsum, hrecip⟩
  have ha : 0 < f 0 := hpos 0
  have hb : 0 < f 1 := hpos 1
  have hc : 0 < f 2 := hpos 2
  have hm : 0 < f 3 := hpos 3
  have hn : 0 < f 4 := hpos 4
  have hk : 0 < f 5 := hpos 5
  have hA : 0 < (f 0) ^ (f 3) := pow_pos ha _
  have hB : 0 < (f 1) ^ (f 4) := pow_pos hb _
  have hC : 0 < (f 2) ^ (f 5) := pow_pos hc _
  have hC2 : 2 ≤ (f 2) ^ (f 5) := by linarith
  have h01 : Nat.Coprime (f 0) (f 1) := hcop (by simp) (by simp) (by decide)
  have h02 : Nat.Coprime (f 0) (f 2) := hcop (by simp) (by simp) (by decide)
  have h12 : Nat.Coprime (f 1) (f 2) := hcop (by simp) (by simp) (by decide)
  have hpow01 : Nat.Coprime ((f 0) ^ (f 3)) ((f 1) ^ (f 4)) := h01.pow _ _
  have hpow02 : Nat.Coprime ((f 0) ^ (f 3)) ((f 2) ^ (f 5)) := h02.pow _ _
  have hpow12 : Nat.Coprime ((f 1) ^ (f 4)) ((f 2) ^ (f 5)) := h12.pow _ _
  have hABC_cop : ({(f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5)} : Set ℕ).Pairwise Nat.Coprime :=
    pairwise_coprime_triple hpow01 hsum
  have hsum_rec : (1 / ((f 3 : ℕ) : ℝ)) + 1 / ((f 4 : ℕ) : ℝ) + 1 / ((f 5 : ℕ) : ℝ) < 1 := by
    have h35 : (Finset.Icc (3 : Fin 6) 5 : Finset (Fin 6)) = {3, 4, 5} := by decide
    rw [h35, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hrecip
    linarith
  have hle_41 : (1 / ((f 3 : ℕ) : ℝ)) + 1 / ((f 4 : ℕ) : ℝ) + 1 / ((f 5 : ℕ) : ℝ) ≤ 41 / 42 :=
    recip_sum_le_41_42 hm hn hk hsum_rec
  have hrad_le : radical ((f 0) ^ (f 3) * (f 1) ^ (f 4) * (f 2) ^ (f 5)) ≤ f 0 * f 1 * f 2 := by
    calc
      radical ((f 0) ^ (f 3) * (f 1) ^ (f 4) * (f 2) ^ (f 5))
          ≤ radical ((f 0) ^ (f 3) * (f 1) ^ (f 4)) * radical ((f 2) ^ (f 5)) := radical_mul_le _ _
      _ ≤ (radical ((f 0) ^ (f 3)) * radical ((f 1) ^ (f 4))) * radical ((f 2) ^ (f 5)) :=
          Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ ≤ (radical (f 0) * radical (f 1)) * radical (f 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (radical_pow_le _ _) (radical_pow_le _ _))
            (radical_pow_le _ _)
      _ ≤ (f 0 * f 1) * f 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (radical_le_self ha) (radical_le_self hb))
            (radical_le_self hc)
  have hf0_bd : (f 0 : ℝ) ≤ (((f 2) ^ (f 5) : ℕ) : ℝ) ^ (1 / (f 3 : ℝ)) :=
    nat_rpow_recip_le ha hm (hsum ▸ Nat.le_add_right _ _)
  have hf1_bd : (f 1 : ℝ) ≤ (((f 2) ^ (f 5) : ℕ) : ℝ) ^ (1 / (f 4 : ℝ)) :=
    nat_rpow_recip_le hb hn (hsum ▸ Nat.le_add_left _ _)
  have hf2_bd : (f 2 : ℝ) ≤ (((f 2) ^ (f 5) : ℕ) : ℝ) ^ (1 / (f 5 : ℝ)) :=
    nat_rpow_recip_le hc hk le_rfl
  let Cval : ℝ := (((f 2) ^ (f 5) : ℕ) : ℝ)
  have hC_ge2 : (2 : ℝ) ≤ Cval := by
    dsimp [Cval]
    exact_mod_cast hC2
  have hC_pos : 0 < Cval := by linarith
  have hC_gt1 : 1 < Cval := by linarith
  have hrad_real : (radical ((f 0) ^ (f 3) * (f 1) ^ (f 4) * (f 2) ^ (f 5)) : ℝ) ≤
      Cval ^ (41 / 42 : ℝ) := by
    calc
      (radical ((f 0) ^ (f 3) * (f 1) ^ (f 4) * (f 2) ^ (f 5)) : ℝ)
          ≤ (f 0 : ℝ) * (f 1 : ℝ) * (f 2 : ℝ) := by exact_mod_cast hrad_le
      _ ≤ Cval ^ (1 / (f 3 : ℝ)) * Cval ^ (1 / (f 4 : ℝ)) * Cval ^ (1 / (f 5 : ℝ)) := by gcongr
      _ = Cval ^ ((1 / (f 3 : ℝ)) + 1 / (f 4 : ℝ) + 1 / (f 5 : ℝ)) := by
          rw [← Real.rpow_add hC_pos, ← Real.rpow_add hC_pos]
      _ ≤ Cval ^ (41 / 42 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hC_gt1.le hle_41
  have hpow_lt : (radical ((f 0) ^ (f 3) * (f 1) ^ (f 4) * (f 2) ^ (f 5)) : ℝ) ^
      (1 + (1 / 84 : ℝ)) < Cval := by
    have hr_nn : 0 ≤ (radical ((f 0) ^ (f 3) * (f 1) ^ (f 4) * (f 2) ^ (f 5)) : ℝ) := by positivity
    calc
      (radical ((f 0) ^ (f 3) * (f 1) ^ (f 4) * (f 2) ^ (f 5)) : ℝ) ^ (1 + (1 / 84 : ℝ))
          ≤ (Cval ^ (41 / 42 : ℝ)) ^ (1 + (1 / 84 : ℝ)) :=
          Real.rpow_le_rpow hr_nn hrad_real (by norm_num)
      _ = Cval ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) := by rw [← Real.rpow_mul hC_pos.le]
      _ < Cval ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hC_gt1 (by norm_num)
      _ = Cval := Real.rpow_one Cval
  exact ⟨hA, hB, hC, hABC_cop, hsum, by simpa [Cval] using hpow_lt⟩

end AbcConsequences
