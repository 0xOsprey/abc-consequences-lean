module

public import AbcConsequences.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Conditional Infinitude of Non-Wieferich Primes from *abc* (Silverman 1988) -/

@[expose] public section

namespace AbcConsequences

private lemma int_pow_mod_sq_linear {p : ℕ} (x : ℤ) (hdiv : (p : ℤ) ∣ x - 1) (m : ℕ) :
    (p : ℤ) ^ 2 ∣ x ^ m - 1 - (m : ℤ) * (x - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rcases hdiv with ⟨t, ht⟩
      have hx : x = 1 + (p : ℤ) * t := by linarith
      rcases ih with ⟨q, hq⟩
      have hxm : x ^ m = 1 + (m : ℤ) * ((p : ℤ) * t) + (p : ℤ) ^ 2 * q := by
        have hsub : x - 1 = (p : ℤ) * t := ht
        rw [hsub] at hq
        linarith
      have hdiff : x ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℤ) * (x - 1) =
          (p : ℤ) ^ 2 * (q * (1 + (p : ℤ) * t) + (m : ℤ) * t ^ 2) := by
        rw [pow_succ, hxm, hx]
        push_cast
        ring
      exact ⟨q * (1 + (p : ℤ) * t) + (m : ℤ) * t ^ 2, hdiff⟩

private lemma not_sq_dvd_wieferich {a n p : ℕ} (ha : 2 ≤ a) (hn : 0 < n)
    (hp : p.Prime) (hdvd : p ∣ a ^ n - 1) (hnodvd : ¬ p ^ 2 ∣ a ^ n - 1) :
    ¬ p ^ 2 ∣ a ^ (p - 1) - 1 := by
  have hp_gt1 : 1 < p := hp.one_lt
  have hpa_ndvd : ¬ p ∣ a := by
    intro hpa
    have hpan : p ∣ a ^ n := hpa.pow hn.ne'
    have han_pos : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
    have hp1 : p ∣ 1 := by
      have hsub : a ^ n - (a ^ n - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hpan hdvd
    exact hp.not_dvd_one hp1
  have : Fact p.Prime := ⟨hp⟩
  have haZ_ne : (a : ZMod p) ≠ 0 := by
    intro hz
    exact hpa_ndvd ((ZMod.natCast_eq_zero_iff a p).mp hz)
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one haZ_ne
  have han_eq1 : (a : ZMod p) ^ n = 1 := by
    have han_pos : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
    have hmod : (a ^ n - 1 : ℕ) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have hz : ((a ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hcast : ((a ^ n - 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n - 1 := by
      rw [Nat.cast_sub han_pos, Nat.cast_pow, Nat.cast_one]
    rw [hcast, sub_eq_zero] at hz
    exact hz
  let d : ℕ := orderOf (a : ZMod p)
  have hd_pos : 0 < d := by
    dsimp [d]
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, han_eq1⟩)
  have hd_dvd_n : d ∣ n := orderOf_dvd_iff_pow_eq_one.mpr han_eq1
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hfermat
  have had_dvd : p ∣ a ^ d - 1 := by
    have had_pos : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
    have hpow : (a : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
    have hz : ((a ^ d - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub had_pos, Nat.cast_pow, Nat.cast_one, hpow, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  have had_not_sq : ¬ p ^ 2 ∣ a ^ d - 1 := by
    intro hsq
    have han_pos : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
    have had_pos : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
    rcases hd_dvd_n with ⟨q, hq⟩
    have hdivZ : ((a ^ d : ℤ) - 1) ∣ ((a ^ d : ℤ) ^ q - 1) := by
      simpa using sub_dvd_pow_sub_pow (a ^ d : ℤ) 1 q
    have hdivN : a ^ d - 1 ∣ a ^ n - 1 := by
      have hdivZ' : ((a ^ d - 1 : ℕ) : ℤ) ∣ ((a ^ n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub had_pos, Nat.cast_sub han_pos, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_one, hq, pow_mul]
        exact hdivZ
      exact_mod_cast hdivZ'
    exact hnodvd (hsq.trans hdivN)
  intro hwief
  rcases hd_dvd_pm1 with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hk_lt : k < p := by
    have : k ≤ p - 1 := by
      calc
        k = 1 * k := (one_mul k).symm
        _ ≤ d * k := Nat.mul_le_mul_right k hd_pos
        _ = p - 1 := hk.symm
    omega
  have hp_ndvd_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk_pos hk_lt
  have hdivZ : (p : ℤ) ∣ (a ^ d : ℤ) - 1 := by
    have had_pos : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
    have : ((p : ℕ) : ℤ) ∣ ((a ^ d - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr had_dvd
    simpa [Nat.cast_sub had_pos] using this
  have hlin := int_pow_mod_sq_linear (a ^ d : ℤ) hdivZ k
  have hwiefZ : (p : ℤ) ^ 2 ∣ (a ^ d : ℤ) ^ k - 1 := by
    have hpm1_pos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ a (by omega)
    have : ((p ^ 2 : ℕ) : ℤ) ∣ ((a ^ (p - 1) - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hwief
    rw [Nat.cast_sub hpm1_pos, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, hk, pow_mul] at this
    exact_mod_cast this
  have hprod_sq : (p : ℤ) ^ 2 ∣ (k : ℤ) * ((a ^ d : ℤ) - 1) := by
    have heq : (k : ℤ) * ((a ^ d : ℤ) - 1) =
        ((a ^ d : ℤ) ^ k - 1) - ((a ^ d : ℤ) ^ k - 1 - (k : ℤ) * ((a ^ d : ℤ) - 1)) := by ring
    rw [heq]
    exact dvd_sub hwiefZ hlin
  rcases hdivZ with ⟨r, hr⟩
  have hpr : (p : ℤ) ^ 2 ∣ (p : ℤ) * ((k : ℤ) * r) := by
    simpa [hr, mul_left_comm, mul_assoc] using hprod_sq
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_dvd_kr : (p : ℤ) ∣ (k : ℤ) * r := by
    rw [sq] at hpr
    exact (mul_dvd_mul_iff_left hpZ_ne).mp hpr
  have hpZ_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_r : (p : ℤ) ∣ r := by
    rcases hpZ_prime.dvd_or_dvd hp_dvd_kr with hpk | hpr'
    · exact absurd (Int.ofNat_dvd.mp hpk) hp_ndvd_k
    · exact hpr'
  have had_sq : (p : ℤ) ^ 2 ∣ (a ^ d : ℤ) - 1 := by
    rw [hr, sq]
    exact mul_dvd_mul_left (p : ℤ) hp_dvd_r
  have had_sqN : p ^ 2 ∣ a ^ d - 1 := by
    have had_pos : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
    have hcast : ((p ^ 2 : ℕ) : ℤ) ∣ ((a ^ d - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub had_pos, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
      exact had_sq
    exact Int.ofNat_dvd.mp hcast
  exact had_not_sq had_sqN

private lemma prod_sq_dvd_of_primeFactors {N : ℕ}
    (F : Finset ℕ) (hF : F ⊆ N.primeFactors.filter (fun p => p ^ 2 ∣ N)) :
    (F.prod id) ^ 2 ∣ N := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
      rw [Finset.prod_insert hps, mul_pow, id_eq]
      have hpF := Finset.mem_filter.mp (hF (Finset.mem_insert_self p s))
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hpF.1
      have ih' := ih (Finset.Subset.trans (Finset.subset_insert p s) hF)
      have hcop : Nat.Coprime (p ^ 2) ((s.prod id) ^ 2) := by
        refine (Nat.Coprime.prod_right fun q hq => ?_).pow 2 2
        have hqF := Finset.mem_filter.mp (hF (Finset.mem_insert_of_mem hq))
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqF.1
        exact (Nat.coprime_primes hp_pr hq_pr).mpr (fun heq => hps (heq ▸ hq))
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpF.2 ih'

/-- Under `AbcConst`, there are infinitely many non-Wieferich primes to every base `a ≥ 2`. -/
theorem infinite_non_wieferich_of_abc (habc : AbcConst) (a : ℕ) (ha : 2 ≤ a) :
    {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1}.Infinite := by
  by_contra hnot
  have hfin : {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1}.Finite := Set.not_infinite.mp hnot
  let S : Finset ℕ := hfin.toFinset
  let P : ℕ := S.prod id
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => ((hfin.mem_toFinset.mp hp).1).pos
  obtain ⟨K, hK_pos, hK⟩ := habc (1 / 2) (by norm_num)
  let C0 : ℝ := K * ((a : ℝ) * (P : ℝ)) ^ (3 / 2 : ℝ)
  have hC0_pos : 0 < C0 := by positivity
  let m : ℕ := Nat.ceil C0 + 1
  let n : ℕ := 4 * m
  have hn_pos : 0 < n := by omega
  have han_ge2 : 2 ≤ a ^ n := by
    calc
      2 ≤ a := ha
      _ ≤ a ^ n := Nat.le_self_pow hn_pos.ne' a
  have han_sub_pos : 0 < a ^ n - 1 := by omega
  have hsum : 1 + (a ^ n - 1) = a ^ n := by omega
  have htrip := pairwise_coprime_triple (Nat.coprime_one_left (a ^ n - 1)) hsum
  have habc_res := hK 1 (a ^ n - 1) (a ^ n) Nat.one_pos han_sub_pos (by omega) htrip hsum
  have hexp : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [hexp] at habc_res
  let F := (a ^ n - 1).primeFactors
  let F1 := F.filter (fun p => ¬ p ^ 2 ∣ a ^ n - 1)
  let F2 := F.filter (fun p => p ^ 2 ∣ a ^ n - 1)
  have hF1_sub : F1 ⊆ S := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpF, hnosq⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpF
    have hdvd : p ∣ a ^ n - 1 := Nat.dvd_of_mem_primeFactors hpF
    exact hfin.mem_toFinset.mpr ⟨hprime, not_sq_dvd_wieferich ha hn_pos hprime hdvd hnosq⟩
  have hF1_le : F1.prod id ≤ P :=
    radical_subset_le hF1_sub fun p hp => ((hfin.mem_toFinset.mp hp).1).one_le
  have hF2_sq : (F2.prod id) ^ 2 ≤ a ^ n := by
    have hdvd : (F2.prod id) ^ 2 ∣ a ^ n - 1 := prod_sq_dvd_of_primeFactors F2 Finset.Subset.rfl
    exact (Nat.le_of_dvd han_sub_pos hdvd).trans (Nat.sub_le _ _)
  have hF2_R : ((F2.prod id : ℕ) : ℝ) ≤ (a : ℝ) ^ ((n : ℝ) / 2) := by
    have hsq_R : (((F2.prod id : ℕ) : ℝ)) ^ (2 : ℝ) ≤ ((a : ℝ) ^ (n : ℝ)) := by
      exact_mod_cast hF2_sq
    have hF2_nn : 0 ≤ ((F2.prod id : ℕ) : ℝ) := by positivity
    have h1 : ((F2.prod id : ℕ) : ℝ) = ((((F2.prod id : ℕ) : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hF2_nn]
      norm_num
    rw [h1]
    calc
      ((((F2.prod id : ℕ) : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ((a : ℝ) ^ (n : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hsq_R (by norm_num)
      _ = (a : ℝ) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div]
  have hrad_sub_le : radical (a ^ n - 1) ≤ F1.prod id * F2.prod id := by
    unfold radical
    have hF_eq : F = F1 ∪ F2 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, F1, F2]
      tauto
    change F.prod id ≤ F1.prod id * F2.prod id
    rw [hF_eq]
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    rw [Finset.prod_union hdisj]
  have hrad_total : (radical (1 * (a ^ n - 1) * a ^ n) : ℝ) ≤
      (a : ℝ) * (P : ℝ) * (a : ℝ) ^ ((n : ℝ) / 2) := by
    have ha_pos : 0 < a := by omega
    have hnat_rad : radical (1 * (a ^ n - 1) * a ^ n) ≤ F1.prod id * F2.prod id * a := by
      have h1 : radical (a ^ n) ≤ a := (radical_pow_le a n).trans (radical_le_self ha_pos)
      calc
        radical (1 * (a ^ n - 1) * a ^ n) = radical ((a ^ n - 1) * a ^ n) := by ring_nf
        _ ≤ radical (a ^ n - 1) * radical (a ^ n) := radical_mul_le _ _
        _ ≤ (F1.prod id * F2.prod id) * a := Nat.mul_le_mul hrad_sub_le h1
    have hcast : (radical (1 * (a ^ n - 1) * a ^ n) : ℝ) ≤
        ((F1.prod id : ℕ) : ℝ) * ((F2.prod id : ℕ) : ℝ) * (a : ℝ) := by exact_mod_cast hnat_rad
    calc
      (radical (1 * (a ^ n - 1) * a ^ n) : ℝ) ≤ ((F1.prod id : ℕ) : ℝ) * ((F2.prod id : ℕ) : ℝ) * (a : ℝ) := hcast
      _ ≤ (P : ℝ) * (a : ℝ) ^ ((n : ℝ) / 2) * (a : ℝ) := by
          gcongr
      _ = (a : ℝ) * (P : ℝ) * (a : ℝ) ^ ((n : ℝ) / 2) := by ring
  have han_bound : (a : ℝ) ^ (n : ℝ) ≤ C0 * (a : ℝ) ^ (3 * (n : ℝ) / 4) := by
    have han_eq : ((a ^ n : ℕ) : ℝ) = (a : ℝ) ^ (n : ℝ) := by norm_cast
    calc
      (a : ℝ) ^ (n : ℝ) ≤ K * (radical (1 * (a ^ n - 1) * a ^ n) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← han_eq]; exact habc_res
      _ ≤ K * ((a : ℝ) * (P : ℝ) * (a : ℝ) ^ ((n : ℝ) / 2)) ^ (3 / 2 : ℝ) := by gcongr
      _ = K * (((a : ℝ) * (P : ℝ)) ^ (3 / 2 : ℝ) * ((a : ℝ) ^ ((n : ℝ) / 2)) ^ (3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = C0 * (a : ℝ) ^ (3 * (n : ℝ) / 4) := by
          rw [← Real.rpow_mul (by positivity)]
          dsimp [C0]
          ring_nf
  have ha_ge2R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_posR : (0 : ℝ) < (a : ℝ) := by linarith
  have hn_div : (a : ℝ) ^ ((n : ℝ) / 4) ≤ C0 := by
    have h34_pos : 0 < (a : ℝ) ^ (3 * (n : ℝ) / 4) := by positivity
    have h1 : (a : ℝ) ^ (n : ℝ) / (a : ℝ) ^ (3 * (n : ℝ) / 4) ≤ C0 := (div_le_iff₀ h34_pos).mpr han_bound
    have h2 : (a : ℝ) ^ (n : ℝ) / (a : ℝ) ^ (3 * (n : ℝ) / 4) = (a : ℝ) ^ ((n : ℝ) / 4) := by
      rw [← Real.rpow_sub ha_posR]
      congr 1
      ring
    rwa [h2] at h1
  have hm_eq : (n : ℝ) / 4 = (m : ℝ) := by
    dsimp [n]
    push_cast
    ring
  rw [hm_eq, Real.rpow_natCast] at hn_div
  have hm_lt_pow : (m : ℝ) < (a : ℝ) ^ m := by
    have hnat : m < a ^ m := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left ha m)
    exact_mod_cast hnat
  have hC0_lt_m : C0 < (m : ℝ) := by
    dsimp [m]
    push_cast
    linarith [Nat.le_ceil C0]
  linarith

end AbcConsequences
