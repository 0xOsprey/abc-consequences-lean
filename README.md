# Classical Consequences of the *abc* Conjecture in Lean 4 (Pure Mathlib)

A **100% pure-Mathlib** Lean 4 (`v4.36.0`) library proving seven conditional Diophantine implications of the integer *abc* conjecture (`abc -> target`) together with one unconditional sharpness theorem for the Erdős–Woods conjecture at $`k = 2`$.

Zero `sorry`s · Zero `native_decide` · Zero custom axioms (`[propext, Classical.choice, Quot.sound]`) · **Zero non-Mathlib imports** (verifiable directly by Lean's kernel and Palomar Comparator).

Created by **0xOsprey** and **Antigravity**.

---

## Verified Main Theorems (`AbcConsequencesChallenge`)

All eight statements in [`Challenge.lean`](Challenge.lean) import **only `Mathlib`**, use exclusively standard Mathlib primitives (`ℕ`, `ℤ`, `ℝ`, `Fin 6`, `Nat.Prime`, `Nat.Coprime`, `Nat.primeFactors`, `Set.Finite`, `Set.Infinite`), and are proved from scratch in [`Solution.lean`](Solution.lean). Where noted, the target conclusions restate or adapt statement shapes from Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) without importing that repository or reusing any proofs.

| Theorem | Mathematical Statement | Reference Alignment | Source Module |
| :--- | :--- | :--- | :--- |
| **`fermat_catalan_of_abc`** | Finite-exception *abc* implies finiteness of the set of distinct powered triples $`(a^m, b^n, c^k)`$ with coprime $`a, b, c > 0`$, $`a^m + b^n = c^k`$, and $`\frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1`$ | Restates `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` target under finite-exception *abc* | [`FermatCatalan.lean`](AbcConsequences/FermatCatalan.lean) |
| **`weak_hall_conjecture_of_abc`** | For every $`\varepsilon > 0`$, multiplicative-constant *abc* implies $`\lvert y^2 - x^3 \rvert > C \lvert x \rvert^{1/2 - \varepsilon}`$ for $`y^2 \neq x^3`$ (ordinary real power for $`x \neq 0`$; at $`x = 0`$, $`y^2 > C`$ for $`\varepsilon = 1/2`$ and $`y^2 > 0`$ for all other $`\varepsilon > 0`$) | Restates `FormalConjectures/Wikipedia/Hall.lean` target under *abc* | [`Hall.lean`](AbcConsequences/Hall.lean) |
| **`pillais_conjecture_of_abc`** | For each fixed triple of positive natural numbers $`a, b, c > 0`$, multiplicative-constant *abc* implies finiteness of $`(x, y, m, n)`$ solving $`a x^n - b y^m = c`$ with $`x, y, m, n > 1`$ and $`(m, n) \neq (2, 2)`$ | Restates `FormalConjectures/Wikipedia/Catalan.lean` Pillai target under *abc* | [`Pillai.lean`](AbcConsequences/Pillai.lean) |
| **`brocard_finite_of_abc`** | Multiplicative-constant *abc* implies $`\{n : \exists m,\; n! + 1 = m^2\}`$ is finite (Overholt 1993) | Companion to `FormalConjectures/ErdosProblems/398.lean`; proof supplied from scratch | [`Brocard.lean`](AbcConsequences/Brocard.lean) |
| **`infinite_non_wieferich_of_abc`** | Multiplicative-constant *abc* implies infinitely many non-Wieferich primes $`p^2 \nmid a^{p-1} - 1`$ for every base $`a \ge 2`$ (Silverman 1988) | Companion to `FormalConjectures/Wikipedia/WieferichPrime.lean`; proof supplied from scratch | [`NonWieferich.lean`](AbcConsequences/NonWieferich.lean) |
| **`erdos_850_solutions_finite_of_abc`** | Multiplicative-constant *abc* implies finiteness of $`k = 3`$ Erdős–Woods pairs (Langevin 1993) | Restates `FormalConjectures/ErdosProblems/850.lean` target under *abc* | [`ErdosWoods.lean`](AbcConsequences/ErdosWoods.lean) |
| **`erdos_woods_prime_dvd_of_abc`** | Multiplicative-constant *abc* implies the full existential Erdős–Woods conjecture on $`\mathbb{N}`$ | Derived here from the effective k = 3 bound and Bertrand's postulate | [`ErdosWoods.lean`](AbcConsequences/ErdosWoods.lean) |
| **`erdos_woods_k2_infinite`** | **Unconditional:** infinitely many pairs satisfy $`p \mid x+i \iff p \mid y+i`$ for $`i < 2`$ | Sharpness witness $`2^{r+2}-2`$; proof supplied from scratch | [`ErdosWoodsCore.lean`](AbcConsequences/ErdosWoodsCore.lean) |

---

## Statement Details & Scope

- **Conditional scope:** Lean verifies the **conditional implications** (`habc -> target`) for the first seven theorems and the unconditional theorem `erdos_woods_k2_infinite`, using only Lean core (`propext`, `Classical.choice`, `Quot.sound`) and Mathlib (`v4.36.0`). Obtaining unconditional Diophantine results from the conditional theorems is purely hypothetical here and would require separate formal proofs of the exact finite-exception or multiplicative-constant *abc* hypotheses taken as parameters in [`Challenge.lean`](Challenge.lean).
- **Fermat–Catalan counting:** `fermat_catalan_of_abc` proves finiteness of the image set of **distinct powered triples** $`(a^m, b^n, c^k)`$. Multiple exponent tuples can share the same powered triple (for example, $`1^m + 2^3 = 3^2`$ satisfies $`\frac{1}{m} + \frac{1}{3} + \frac{1}{2} < 1`$ for every $`m > 6`$, all mapping to $`(1, 8, 9)`$).
- **Pillai fixed parameters:** `pillais_conjecture_of_abc` quantifies separately over each **fixed triple of positive natural numbers** $`a, b, c > 0`$. Fixing $`c > 0`$ is essential (for instance, with $`a = b = 1`$ and $`c = 0`$, $`x^3 - y^3 = 0`$ has infinitely many solutions $`x = y > 1`$).
- **Weak Hall at $`x = 0`$:** For all $`x \neq 0`$ with $`y^2 \neq x^3`$, `weak_hall_conjecture_of_abc` gives the ordinary real-power lower bound $`\lvert y^2 - x^3 \rvert > C \lvert x \rvert^{1/2 - \varepsilon}`$. The quantifier also permits $`x = 0`$ and $`y \neq 0`$: when $`\varepsilon = 1/2`$, Mathlib evaluates `(0 : ℝ) ^ (0 : ℝ) = 1`, so the bound becomes $`y^2 > C`$ (accommodated by taking $`C < 1`$ since $`y = \pm 1`$ is admissible); for every other $`\varepsilon > 0`$ (both $`0 < \varepsilon < 1/2`$ and $`\varepsilon > 1/2`$), Mathlib sets `(0 : ℝ) ^ (1/2 - ε) = 0`, reducing the bound at $`x = 0`$ to $`y^2 > 0`$.
- **Clean verification interface:** Every statement in [`Challenge.lean`](Challenge.lean) is written directly in standard Mathlib types and pairs 1-to-1 with [`Solution.lean`](Solution.lean) and [`comparator.json`](comparator.json).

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
