# Reflected sign patterns of the Liouville function at every large total

Lean 4 project for Brice Pouly's [Zenodo article](https://doi.org/10.5281/zenodo.22959603). One Palomar record is intended. The verified comparison is **partial**. It proves two new reductions of the density problem, a stronger dilation descent and the endpoint implication. No submission has been made.

**Combined proof.** The [larger Lean build](scripts/goldbach/README.md) now discharges the Möbius premise of the first reduction. [The application](scripts/goldbach/Conclusion.lean.in) proves the conclusions of Theorems 1.1, 1.2, Corollary 1.3 and Theorem 1.4 with no remaining analytic hypothesis. It gives a uniform linear lower bound for the four patterns under tightness. The [fresh kernel replay](docs/goldbach.json) includes the external analytic theorem and its dependencies. The 70-statement Palomar comparison remains separate.

The [eight-page research note](docs/mobius-transfer.pdf) ([TeX](docs/mobius-transfer.tex)) describes both arguments and links to the [proof commit](https://github.com/Vulkin-prog/reflected-liouville-patterns-lean/tree/2b40bac4bc12717b7237ff61ae0e5ed5741ab47d).

## New results

For completely multiplicative signs let the exceptional primes be those with value +1. Allow the two functions to vary independently with the total. Assume their exceptional primes have uniformly vanishing reciprocal tails. [The main reduction](ReflectedPatterns/Reduction.lean) needs just one estimate

$$\sum_{1\le n<N}\mu(n)\mu(N-n)=o(N).$$

Using the [ported proof of this estimate](scripts/goldbach) and a common upper bound $M$ for the reciprocal masses, each of the four patterns occurs at least

$$\frac18\exp\left(-4M-42\sum_p p^{-2}\right)N$$

times for all sufficiently large $N$. The threshold can depend on the **whole tail condition**. A power budget as in Theorem 1.2 suffices. [The alternative proof](ReflectedPatterns/Linear.lean) uses fixed Liouville masks. The [proof inventory and open work](docs/findings.md) identify the exact hypotheses and source coverage.

* [A Tauberian lemma](ReflectedPatterns/Fourier.lean) recovers fixed residue means of every bounded complex sequence from its additive self-convolution.
* [A uniform local bound](ReflectedPatterns/Cost.lean) includes the exceptional small primes with both orientations independent.
* [Dilation descent](ReflectedPatterns/Growth.lean) gives an exponential bound including nonunits. [The Legendre obstruction](ReflectedPatterns/Endpoint.lean) gives Proposition 11.1. Neither needs the analytic assumption.

## Checks

Use [Lean 4.37.0-rc2](lean-toolchain) with the committed manifest.

```sh
lake exe cache get
lake build
python3 scripts/axioms.py
python3 scripts/check_sources.py
python3 scripts/diagnostics.py /path/to/reflected_liouville_patterns_publication_sources.zip
```

The first Python check lists the axioms of all [328 named declarations](docs/axioms.json). The second checks every indexed TeX span against the source, optionally using a local download directory. The last replays the deposited program and checks [303,988 additional prime periods](docs/diagnostics.json).

[Challenge](Challenge.lean) states 70 goals using Mathlib alone. All its intentional holes are listed in [the comparison specification](comparator.json). [Solution](Solution.lean) proves these statements through the research library. See the [rendering report](docs/rendering.json) and [source concordance](docs/concordance.md).

All six local kernel reports succeeded on a clean comparison. See the [comparator report](docs/comparator-report.json) and [source hashes](docs/validation.json). Server-side Palomar checks remain separate.

Reproduce the larger proof by following [these additional instructions](scripts/goldbach/README.md). The port pins the [goldbach-proofs revision](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/ed8973cdab5372e520a9be0f301d96791eddc615). See [upstream authors and notices](scripts/goldbach/NOTICE).

OpenAI Codex (GPT-6) developed these additions for Brice Pouly. The software is [Apache-2.0](LICENSE). [NOTICE](NOTICE) identifies the CC BY 4.0 source.
