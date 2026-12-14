module

public import Mathlib

/-!
# Classical Diophantine Consequences of the *abc* Conjecture (Pure Mathlib)

This human-auditable challenge module states eight theorems using only standard Mathlib
primitives (`ℕ`, `ℤ`, `ℝ`, `Nat.Prime`, `Nat.Coprime`, `Nat.primeFactors`, `Set.Finite`,
`Set.Infinite`), with zero external trust dependencies beyond Lean core and Mathlib:

1. `fermat_catalan_of_abc`: `AbcFinite` implies `FermatCatalanConjecture.fermat_catalan`
   (matching `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`).
2. `weak_hall_conjecture_of_abc`: `AbcConst` implies `Hall.weak_hall_conjecture` for all `ε > 0`
   (matching `FormalConjectures/Wikipedia/Hall.lean`).
3. `pillais_conjecture_of_abc`: `AbcConst` implies `Catalan.pillais_conjecture`
   (matching `FormalConjectures/Wikipedia/Catalan.lean`).
4. `brocard_finite_of_abc`: Overholt's 1993 theorem that `AbcConst` implies `{n | ∃ m, n! + 1 = m^2}.Finite`
   (companion to `FormalConjectures/ErdosProblems/398.lean`).
5. `infinite_non_wieferich_of_abc`: Silverman's 1988 theorem that `AbcConst` implies infinitely many
   non-Wieferich primes to every integer base `a ≥ 2`.
6. `erdos_850_solutions_finite_of_abc`: Langevin's theorem for `k = 3` in the exact predicate of
   `FormalConjectures/ErdosProblems/850.lean`.
7. `erdos_woods_prime_dvd_of_abc`: Full conditional Erdős–Woods conjecture on `ℕ`.
8. `erdos_woods_k2_infinite`: Unconditional sharpness showing `k = 2` fails infinitely often.
-/

@[expose] public section

namespace AbcConsequencesChallenge

/-- Under the finite-exception *abc* conjecture, the set of distinct triples of powered values
`(a^m, b^n, c^k)` solving the Fermat–Catalan equation (with `a, b, c, m, n, k > 0`,
`a, b, c` pairwise coprime, `a^m + b^n = c^k`, and `1/m + 1/n + 1/k < 1`) is finite. Note
that infinitely many exponent tuples can map to the same powered triple (e.g. `1^m + 2^3 = 3^2`
for all `m > 6` gives `(1, 8, 9)`). -/
theorem fermat_catalan_of_abc
    (habc : ∀ ε : ℝ, 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ |
        0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ ((((a * b * c).primeFactors.prod id : ℕ) : ℝ)) ^ (1 + ε) < c}.Finite) :
    ((fun f : Fin 6 → ℕ => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) ''
      { f : Fin 6 → ℕ |
          (∀ i, 0 < f i) ∧
          (({0, 1, 2} : Set (Fin 6)).Pairwise (Function.onFun Nat.Coprime f)) ∧
          (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
          ∑ i ∈ Finset.Icc 3 5, (1 / (f i : ℝ)) < 1 }).Finite := by
  sorry

/-- Under the multiplicative-constant *abc* conjecture, the weak Hall conjecture holds for every
`ε > 0`. For `x ≠ 0` and `y ^ 2 ≠ x ^ 3`, this gives the ordinary real-power lower bound
`|y ^ 2 - x ^ 3| > C * |x| ^ (1 / 2 - ε)`. At `x = 0` (`y ≠ 0`), Mathlib evaluates `(0 : ℝ) ^ 0 = 1`
when `ε = 1 / 2` (giving `y ^ 2 > C`, accommodated by taking `C < 1` since `y = ±1` is admissible)
and `(0 : ℝ) ^ (1 / 2 - ε) = 0` for all other `ε > 0` (reducing to `y ^ 2 > 0`). -/
theorem weak_hall_conjecture_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, C > 0 ∧
      ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |((y ^ 2 - x ^ 3 : ℤ) : ℝ)| > C * (|((x : ℤ) : ℝ)|) ^ (2⁻¹ - ε) := by
  sorry

/-- Under the multiplicative-constant *abc* conjecture, for each fixed triple of positive
natural numbers `a, b, c` (`0 < a`, `0 < b`, `0 < c`), Pillai's equation `a * x^n - b * y^m = c`
has finitely many solutions `(x, y, m, n)` with `1 < x, y, m, n` and `(m, n) ≠ (2, 2)`. Fixing
`c > 0` excludes degenerate cases like `x^3 - y^3 = 0` with infinitely many `x = y > 1`. -/
theorem pillais_conjecture_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x ^ n - b * y ^ m = c }.Finite := by
  sorry

/-- Under *abc*, only finitely many integers `n` satisfy `n! + 1 = m^2` (Overholt 1993). -/
theorem brocard_finite_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2}.Finite := by
  sorry

/-- Under *abc*, there are infinitely many non-Wieferich primes to every base `a ≥ 2` (Silverman 1988). -/
theorem infinite_non_wieferich_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (a : ℕ) (ha : 2 ≤ a) :
    {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1}.Infinite := by
  sorry

/-- Under *abc*, there are finitely many `k = 3` Erdős–Woods pairs (`FormalConjectures/ErdosProblems/850.lean`). -/
theorem erdos_850_solutions_finite_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    {p : ℕ × ℕ |
      p.1 ≠ p.2 ∧
      p.1.primeFactors = p.2.primeFactors ∧
      (p.1 + 1).primeFactors = (p.2 + 1).primeFactors ∧
      (p.1 + 2).primeFactors = (p.2 + 2).primeFactors}.Finite := by
  sorry

/-- Under *abc*, the full existential Erdős–Woods conjecture holds on `ℕ`. -/
theorem erdos_woods_prime_dvd_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, ∀ p : ℕ, p.Prime → (p ∣ x + i ↔ p ∣ y + i)) → x = y := by
  sorry

/-- Unconditional sharpness: Erdős–Woods fails infinitely often at `k = 2`. -/
theorem erdos_woods_k2_infinite :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < 2, ∀ q : ℕ, q.Prime → (q ∣ p.1 + i ↔ q ∣ p.2 + i)}.Infinite := by
  sorry

end AbcConsequencesChallenge
