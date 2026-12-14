module

public import AbcConsequences.Basic
public import AbcConsequences.ErdosWoodsCore

/-! # Conditional Erdős–Woods Theorems and Unconditional `k = 2` Sharpness

Wraps `AbcConsequences.ErdosWoodsCore` (adapted verbatim from
`0xOsprey/erdos-woods-lean`'s pure-Mathlib `ErdosWoodsConditional.lean`)
to take `AbcConst` directly.
-/

@[expose] public section

namespace AbcConsequences

/-- Unconditional infinitude of Erdős–Woods counterexample pairs at `k = 2`. -/
theorem erdos_woods_k2_infinite :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < 2, ∀ q : ℕ, q.Prime → (q ∣ p.1 + i ↔ q ∣ p.2 + i)}.Infinite :=
  AbcConsequences.ErdosWoodsCore.erdos_woods_k2_infinite

/-- Under `AbcConst`, there are only finitely many `k = 3` Erdős–Woods pairs
(matching the exact `FormalConjectures/ErdosProblems/850.lean` predicate). -/
theorem erdos_850_solutions_finite_of_abc (habc : AbcConst) :
    {p : ℕ × ℕ |
      p.1 ≠ p.2 ∧
      p.1.primeFactors = p.2.primeFactors ∧
      (p.1 + 1).primeFactors = (p.2 + 1).primeFactors ∧
      (p.1 + 2).primeFactors = (p.2 + 2).primeFactors}.Finite := by
  obtain ⟨C, hC, hC_bound⟩ := abcConst_effective_half habc
  exact AbcConsequences.ErdosWoodsCore.erdos_850_solutions_finite_of_abc C hC hC_bound

/-- Under `AbcConst`, the full existential Erdős–Woods conjecture holds on `ℕ`. -/
theorem erdos_woods_prime_dvd_of_abc (habc : AbcConst) :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, ∀ p : ℕ, p.Prime → (p ∣ x + i ↔ p ∣ y + i)) → x = y := by
  obtain ⟨C, hC, hC_bound⟩ := abcConst_effective_half habc
  exact AbcConsequences.ErdosWoodsCore.erdos_woods_prime_dvd_of_abc C hC hC_bound

end AbcConsequences
