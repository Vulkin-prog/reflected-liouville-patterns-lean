# Findings and coverage

Source [10.5281/zenodo.22959603](https://doi.org/10.5281/zenodo.22959603). The [concordance](concordance.md) fixes the precise version, statements, page numbers and TeX ranges. The following are alternative arguments and proposed extensions, with no priority claim. The original article has not been changed.

## Combined proof of the main conclusions

The additional [v1.0.2 build](../scripts/goldbach/README.md) supplies the single input from the [pinned proof by goldbach-proofs](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/ed8973cdab5372e520a9be0f301d96791eddc615). See the [attribution](../scripts/goldbach/NOTICE). The imported argument, including its use of the GRH proof, is credited to its authors. The new work here consists of the migration, the application and the transfer to reflected signs.

[Conclusion](../scripts/goldbach/Conclusion.lean.in) first identifies the two unweighted real Möbius sums over the same range. The term at zero vanishes and all ordered pairs are retained. The fixed residue estimate follows from the local Tauberian argument. This gives `all_tight`, `all_budgets`, `all_liouville` and `all_counts`. In particular, `main_11`, `main_12`, `main_13` and `main_14` have no outstanding analytic premise. The last theorem gives the stated logarithmic bounds for every sufficiently large integer. The set of exceptional primes above an existential threshold is empty by `no_exceptional_primes`. These results provide no explicit numerical threshold.

The [additional report](goldbach.json) binds the local proof manifest to the exact source and transformation hashes for 810 upstream files compiled as 815 modules. The external result and all eleven applications use only `propext`, `Classical.choice` and `Quot.sound`. The combined module passed `leanchecker --fresh --verbose Conclusion`. This is a separate verification from the six kernels in the comparison. The independent Liouville route still has the two premises below. The original auxiliary statements and the review work listed at the end remain open.

## Statements in the standalone comparison

| Original | Lean entry points | Scope |
|---|---|---|
| Theorems 1.1 and 1.2 | `single_input`, `single_budget`, `liouville_density`, `robust` | Conditional on `MobPairs` in the single-input route. The density lower bound is linear, with independent signs on the two sides. |
| Corollary 1.3 | `counting_budget`, `single_counting` | The dyadic sum is unconditional. The final density uses the same single input. |
| Theorem 1.4 | `single_prime` | Same premise. Both the minority and every pattern satisfy the displayed logarithmic bounds for all large integers. The resulting exception set is empty above the threshold. No numerical threshold, effective propagation through the external theorem, or new theorem on real zeros is asserted. |
| Lemma 4.1 and the cocycle | `short_descent`, `primorial_bound`, `exponential_descent`, `unchanged_cost` | Unconditional. A different recurrence works for all positive multipliers and retains singular inputs. |
| Proposition 11.1 | `switch_lt`, `switch_misses`, `necessary` | Unconditional implication. The assumption here is precisely uniform existence for a fixed reciprocal budget. No truth value for that assumption is inferred. |

### A single Möbius estimate

The comparison takes `MobPairs` as an explicit premise. It states an unweighted estimate for every sufficiently large integer total. The relevant external reference is [goldbach-proofs, software v1.0.0](https://doi.org/10.5281/zenodo.24971842). The [pinned theorem](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/ed8973cdab5372e520a9be0f301d96791eddc615/Conjectures/Goldbach/KcTargetThm15TwoMoebiusAllN.lean) uses the same range and endpoint convention. The upstream Lean version differs. An external project reporting a proof does not make it part of this comparison.

[Abel](../ReflectedPatterns/Abel.lean) through [Fourier](../ReflectedPatterns/Fourier.lean) derive fixed progression cancellation for every bounded sequence with small additive self-convolution. Each geometric twist multiplies the convolution at total N by a single phase. The polynomial approximation has zero constant coefficient and summable pointwise error. This proves `mob_AP_of_pairs` without a second imported analytic theorem.

The detector at a site is μ(n)(f(n)+s). Its sign can be negative, so [the counting inequality](../ReflectedPatterns/Witness.lean) bounds an absolute sum. For odd totals only even first summands are kept. Interchange of summands makes the surviving unrestricted Möbius term exactly half the original. For even totals both parities stay. Using an arbitrary half at an even total would require additional cancellation.

The leading product can also be negative. A local factor is the signed mean over a prime square. The prime 2 selector prevents a zero when the total is odd and the perturbations have opposite orientations. [Small](../ReflectedPatterns/Small.lean) treats 2 and 3 exactly. [Cost](../ReflectedPatterns/Cost.lean) and [Product](../ReflectedPatterns/Product.lean) replace the first coarse charge of 64 times the entire local loss by the first-order loss plus a summable remainder. The exponent paid for the reciprocal budget drops from 256M to 4M. This is an improvement to the new proof, distinct from the published exponents.

The [switch from the periodic model to full weights](../ReflectedPatterns/Replacement.lean) pays for large exceptional primes and large prime squares. The modulus may be enormous. It is fixed after choosing the required tail error. No uniformity in a growing modulus is used. The constant in front of N depends only on M. The threshold also needs control of the tail. This distinction matters at the endpoint.

### Independent Liouville route

[KenRui Lin, Quantitative Reflected Chowla](https://doi.org/10.5281/zenodo.24868587), Theorem 1 and Section 7, motivates the fixed masks in `Reflections`. The other premise `Marginals` concerns fixed arithmetic progressions. These are separate hypotheses. No code from that manuscript is imported in this route.

Take the union of both sets of small exceptional primes and form d from those not dividing the total. Restrict the first summand to d times an integer avoiding the whole union. The second summand then avoids the union too. The [sifted count](../ReflectedPatterns/Sift.lean) loses the product of local survival factors and 1/d. The [cost of a large prime](../ReflectedPatterns/Collisions.lean) carries the same factor 1/d up to one endpoint. Bounding the cost before restriction would lose that factor and break the tightness argument. [The transfer](../ReflectedPatterns/Linear.lean) uses only finitely many fixed masks for any chosen cutoff.

### Descent and endpoint

[Dirichlet](../ReflectedPatterns/Dirichlet.lean) sends each nonsingular error into the first or last strip by a multiplier strictly below b. [Strip](../ReflectedPatterns/Strip.lean) bounds the outer strips by two reflection costs. The singular class costs at most b−1 and is kept. The new recurrence has coefficient b+1 at all preceding errors. This improves the published recurrence since the first error vanishes and b+1 ≤ b·2^(r−1) for r≥2. Paying for the full step only at primes gives b² times the square of the primorial, bounded by 64^b. No coprimality is required. The separate symmetric-difference assertion requires invertibility of the tested multiplier only.

[Endpoint](../ReflectedPatterns/Endpoint.lean) completes a prescribed finite prime set to signs by multiplying through the list of prime factors with repetitions. At total p, take the positive primes to be the quadratic residues below p. Reflection multiplies the resulting value by the Legendre symbol of −1. One prescribed pair with positive first sign is impossible, even before any limit.

## Reproduction and limitations

The Zenodo finite diagnostic reproduces byte for byte. [A second calculation](../scripts/diagnostics.py) compares complete local periods with independent closed forms for every prime through 101, all total classes and all four orientations. Ten numerators are negative. Removing the odd-total rule gives four zeros at 2. The [record](diagnostics.json) distinguishes the two tests. These finite checks are supplementary.

The original classical inputs 2.1–2.5, Lemma 2.6, Sections 3, 5–10 and Lemma 4.2 have no complete Lean reconstruction here. Their original roles include the rectangular and inverse estimates, the signed supply after deletion and the exceptional-zero argument. Uniform quantitative versions of Burgess, the sieve and the analytic character estimates would be a separate major development. Both new routes bypass that chain. They do not certify those independent statements, any bibliography update or the author's approval of a revision. The project remains open.
