# Classical Consequences of the *abc* Conjecture in Lean 4 (Pure Mathlib)

A **100% pure-Mathlib** Lean 4 (`v4.36.0`) library proving six classical Diophantine implications of the integer *abc* conjecture together with unconditional sharpness for the Erdős–Woods conjecture at $`k = 2`$.

Zero `sorry`s · Zero `native_decide` · Zero custom axioms (`[propext, Classical.choice, Quot.sound]`) · **Zero non-Mathlib imports** (verifiable directly by Lean's kernel and Palomar Comparator).

Created by **0xOsprey** and **Antigravity**.

---

## Verified Main Theorems (`AbcConsequencesChallenge`)

All eight statements in [`Challenge.lean`](Challenge.lean) import **only `Mathlib`**, use exclusively standard Mathlib primitives (`ℕ`, `ℤ`, `ℝ`, `Fin 6`, `Nat.Prime`, `Nat.Coprime`, `Nat.primeFactors`, `Set.Finite`, `Set.Infinite`), and are proved constructively in [`Solution.lean`](Solution.lean):

| Theorem | Mathematical Statement | Reference Alignment | Source Module |
| :--- | :--- | :--- | :--- |
| **`fermat_catalan_of_abc`** | Finite-exception *abc* implies finiteness of coprime $`a^m + b^n = c^k`$ with $`\frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1`$ | `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` | [`FermatCatalan.lean`](AbcConsequences/FermatCatalan.lean) |
| **`weak_hall_conjecture_of_abc`** | For every $`\varepsilon > 0`$, *abc* implies $`\lvert y^2 - x^3 \rvert > C \lvert x \rvert^{1/2 - \varepsilon}`$ for $`y^2 \neq x^3`$ | `FormalConjectures/Wikipedia/Hall.lean` | [`Hall.lean`](AbcConsequences/Hall.lean) |
| **`pillais_conjecture_of_abc`** | *abc* implies finiteness of $`a x^n - b y^m = c`$ with $`x, y, m, n > 1`$, $`(m, n) \neq (2, 2)`$ | `FormalConjectures/Wikipedia/Catalan.lean` | [`Pillai.lean`](AbcConsequences/Pillai.lean) |
| **`brocard_finite_of_abc`** | *abc* implies $`\{n : \exists m,\; n! + 1 = m^2\}`$ is finite (Overholt 1993) | Companion to `FormalConjectures/ErdosProblems/398.lean` | [`Brocard.lean`](AbcConsequences/Brocard.lean) |
| **`infinite_non_wieferich_of_abc`** | *abc* implies infinitely many non-Wieferich primes $`p^2 \nmid a^{p-1} - 1`$ for every base $`a \ge 2`$ (Silverman 1988) | Companion to `FormalConjectures/Wikipedia/WieferichPrime.lean` | [`NonWieferich.lean`](AbcConsequences/NonWieferich.lean) |
| **`erdos_850_solutions_finite_of_abc`** | *abc* implies finiteness of $`k = 3`$ Erdős–Woods pairs (Langevin 1981) | `FormalConjectures/ErdosProblems/850.lean` | [`ErdosWoods.lean`](AbcConsequences/ErdosWoods.lean) |
| **`erdos_woods_prime_dvd_of_abc`** | *abc* implies full existential Erdős–Woods conjecture on $`\mathbb{N}`$ | Companion to `ErdosProblems/850.lean` | [`ErdosWoods.lean`](AbcConsequences/ErdosWoods.lean) |
| **`erdos_woods_k2_infinite`** | **Unconditional:** infinitely many pairs satisfy $`p \mid x+i \iff p \mid y+i`$ for $`i < 2`$ | Sharpness witness $`2^{r+2}-2`$ | [`ErdosWoodsCore.lean`](AbcConsequences/ErdosWoodsCore.lean) |

---

## Why Pure-Mathlib Conditional Formalization?

- Conditional theorems stated directly as `abc -> target` inside standard Mathlib carry **zero external trust boundary**: Lean verifies both the *abc* assumption and the Diophantine deduction using only Lean 4 and Mathlib (`v4.36.0`).
- Every statement in [`Challenge.lean`](Challenge.lean) is written directly in standard Mathlib types (`<= 140` lines, well within Palomar's 300-line review surface) and pairs 1-to-1 with [`Solution.lean`](Solution.lean) and [`comparator.json`](comparator.json).
- If paired separately with any external *abc* proof (such as `openai/math` commit `0a7d702`, whose `ClassicalABC` / `EffectiveABC` modules passed `lake comparator`), these conditional theorems immediately instantiate unconditional results without touching the pure-Mathlib core.

---

## Reproducing Locally

```bash
git clone https://github.com/0xOsprey/abc-consequences-lean.git
cd abc-consequences-lean
lake exe cache get
lake build AbcConsequences Challenge Solution
```

Verify standard axioms on every exported theorem:

```bash
lake env lean --stdin <<'EOF'
import Solution

#print axioms AbcConsequencesChallenge.fermat_catalan_of_abc
#print axioms AbcConsequencesChallenge.weak_hall_conjecture_of_abc
#print axioms AbcConsequencesChallenge.pillais_conjecture_of_abc
#print axioms AbcConsequencesChallenge.brocard_finite_of_abc
#print axioms AbcConsequencesChallenge.infinite_non_wieferich_of_abc
#print axioms AbcConsequencesChallenge.erdos_850_solutions_finite_of_abc
#print axioms AbcConsequencesChallenge.erdos_woods_prime_dvd_of_abc
#print axioms AbcConsequencesChallenge.erdos_woods_k2_infinite
EOF
```
