module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic

/-! # Core Definitions and Helper Lemmas for Conditional *abc* Consequences -/

@[expose] public section

namespace AbcConsequences

/-- The radical of `n : ℕ` is the product of its distinct prime factors (`radical 0 = 1`, `radical 1 = 1`). -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Standard finite-exception formulation of the *abc* conjecture (matches `ClassicalABC.abc`). -/
def AbcFinite : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite

/-- Multiplicative-constant formulation of the *abc* conjecture. -/
def AbcConst : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)

theorem radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem radical_dvd_self (n : ℕ) : radical n ∣ n :=
  Nat.prod_primeFactors_dvd n

theorem radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn (radical_dvd_self n)

theorem radical_subset_le {s t : Finset ℕ} (hsub : s ⊆ t)
    (ht : ∀ p ∈ t, 1 ≤ p) : s.prod id ≤ t.prod id := by
  have hdisj : Disjoint (t \ s) s := disjoint_sdiff_self_left
  have hprod : (t \ s).prod id * s.prod id = t.prod id := by
    rw [← Finset.prod_union hdisj, Finset.sdiff_union_of_subset hsub]
  have hge1 : 1 ≤ (t \ s).prod id :=
    Finset.one_le_prod fun p hp => ht p (Finset.mem_sdiff.mp hp).1
  rw [← hprod]
  exact Nat.le_mul_of_pos_left (s.prod id) hge1

theorem radical_mono_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : radical a ≤ radical b := by
  unfold radical
  exact radical_subset_le (Nat.primeFactors_mono h hb.ne') fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).one_le

theorem radical_mul_le (m n : ℕ) : radical (m * n) ≤ radical m * radical n := by
  by_cases hm : m = 0
  · subst hm
    have h0 : radical 0 = 1 := by simp [radical, Nat.primeFactors_zero]
    rw [zero_mul, h0, one_mul]
    exact radical_pos n
  · by_cases hn : n = 0
    · subst hn
      have h0 : radical 0 = 1 := by simp [radical, Nat.primeFactors_zero]
      rw [mul_zero, h0, mul_one]
      exact radical_pos m
    · unfold radical
      rw [Nat.primeFactors_mul hm hn]
      have h1 : (m.primeFactors ∪ n.primeFactors) \ m.primeFactors ⊆ n.primeFactors := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpu, hpm⟩
        rcases Finset.mem_union.mp hpu with h | h
        · exact absurd h hpm
        · exact h
      have hsplit : ((m.primeFactors ∪ n.primeFactors) \ m.primeFactors).prod id *
          m.primeFactors.prod id = (m.primeFactors ∪ n.primeFactors).prod id := by
        rw [← Finset.prod_union disjoint_sdiff_self_left,
          Finset.sdiff_union_of_subset Finset.subset_union_left]
      have hsub := radical_subset_le h1 fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
      rw [← hsplit, mul_comm (m.primeFactors.prod id)]
      exact Nat.mul_le_mul_right (m.primeFactors.prod id) hsub

theorem radical_pow_le (a k : ℕ) : radical (a ^ k) ≤ radical a := by
  by_cases hk : k = 0
  · subst hk
    have h1 : radical 1 = 1 := by simp [radical, Nat.primeFactors_one]
    rw [pow_zero, h1]
    exact radical_pos a
  · by_cases ha : a = 0
    · subst ha
      rw [zero_pow hk]
    · unfold radical
      have hsub : (a ^ k).primeFactors ⊆ a.primeFactors := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ a ^ k := Nat.dvd_of_mem_primeFactors hp
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_prime.dvd_of_dvd_pow hdvd, ha⟩
      exact radical_subset_le hsub fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le

theorem pairwise_coprime_triple {a b c : ℕ} (hab : Nat.Coprime a b) (hsum : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := by
    rw [← hsum]
    simpa [Nat.coprime_add_self_left] using hab
  have hbc : Nat.Coprime b c := by
    rw [← hsum, add_comm]
    simpa [Nat.coprime_add_self_left] using hab.symm
  intro x hx y hy hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy

theorem abcConst_of_abcFinite (h : AbcFinite) : AbcConst := by
  intro ε hε
  let S : Finset (ℕ × ℕ × ℕ) := (h ε hε).toFinset
  let ratio : ℕ × ℕ × ℕ → ℝ := fun t => (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + ε)
  let K : ℝ := 1 + S.sum ratio
  have hratio_nonneg : ∀ t ∈ S, 0 ≤ ratio t := fun t _ => by positivity
  have hK_ge1 : 1 ≤ K := by
    dsimp [K]
    linarith [Finset.sum_nonneg hratio_nonneg]
  refine ⟨K, by linarith, ?_⟩
  intro a b c ha hb hc hcop hsum
  by_cases hmem : (a, b, c) ∈ S
  · have hle : ratio (a, b, c) ≤ S.sum ratio :=
      Finset.single_le_sum (fun t ht => hratio_nonneg t ht) hmem
    have hrad_pos : 0 < (radical (a * b * c) : ℝ) ^ (1 + ε) := by
      have : (0 : ℝ) < radical (a * b * c) := Nat.cast_pos.mpr (radical_pos _)
      positivity
    have hdiv : (c : ℝ) / (radical (a * b * c) : ℝ) ^ (1 + ε) ≤ K := by
      dsimp [ratio] at hle
      linarith
    exact (div_le_iff₀ hrad_pos).mp hdiv
  · have hnot : ¬ ((radical (a * b * c) : ℝ) ^ (1 + ε) < c) := by
      intro hlt
      apply hmem
      exact (h ε hε).mem_toFinset.mpr ⟨ha, hb, hc, hcop, hsum, hlt⟩
    have hcle : (c : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) := le_of_not_gt hnot
    have hrad_nn : 0 ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) := by positivity
    nlinarith [hcle, hK_ge1, hrad_nn]

theorem abcConst_effective_half (h : AbcConst) :
    ∃ C : ℕ, 3 ≤ C ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨K, _, hK⟩ := h (1 / 2) (by norm_num)
  let C : ℕ := max 3 ⌈K⌉₊
  refine ⟨C, le_max_left 3 _, ?_⟩
  intro a b c ha hb hsum hcop
  have hc : 0 < c := by omega
  have htrip := pairwise_coprime_triple hcop hsum
  have hbound := hK a b c ha hb hc htrip hsum
  have hKC : K ≤ (C : ℝ) := by
    calc
      K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
      _ ≤ (C : ℝ) := by exact_mod_cast le_max_right 3 ⌈K⌉₊
  have hrad_nn : 0 ≤ (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hexp : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [hexp] at hbound
  unfold radical at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hKC hrad_nn)

end AbcConsequences
