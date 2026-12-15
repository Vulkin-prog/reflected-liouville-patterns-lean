# From the binary Möbius theorem to four sign patterns

[Conclusion.lean.in](Conclusion.lean.in) imports the local proof and one external theorem. Its first proof turns the estimate of [goldbach-proofs](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/ed8973cdab5372e520a9be0f301d96791eddc615) into `MobPairs` by the filter definition alone. Both sums run over `range N`, include the term at zero and count ordered representations. No comparison of distinct asymptotic conventions is needed. The remaining ten proofs apply the reduction in this repository.

The [software DOI](https://doi.org/10.5281/zenodo.24971842) points to an earlier release. The extractor uses the Git revision above, v1.0.2. The credits, license and changes are recorded in [NOTICE](NOTICE), [GRH-NOTICE](GRH-NOTICE), [GRH-ATTRIBUTION.md](GRH-ATTRIBUTION.md) and [port.json](port.json). The binary theorem and the imported GRH proof are due to those projects.

## Reproduction

On a 64-bit Linux host with Lean 4.37.0-rc2, Git and Python 3.11 or later, run from the project root in a clean checkout. Allow several hours and several GiB of disk beyond the ordinary build. A single worker also works.

```sh
lake exe cache get
lake build
lake env python3 -B scripts/goldbach/build.py --jobs 2
lake env python3 -B scripts/goldbach/check.py --fresh
```

The default work area is `.lake/goldbach`. Both commands accept `--work /path/to/a/dedicated/directory`. Point `build.py --src /path/to/checkout` to an existing clone at the pinned revision to avoid a network fetch. Use `--prepare-only` to inspect the generated Lean source without compiling. Each input is read from Git and checked against the manifest. Line edits update Lean and Mathlib usage. Splitting the longest file at declaration boundaries avoids compiling its whole elaboration state in one process. The split pieces are ordinary Lean modules. The manifest fixes the SHA-256 of every resulting file.

`build.py` orders the 815 modules by their imports. Incremental reuse assumes locally produced objects. For an independent replay start with an empty work area. The check verifies the import graph, the generated source and the hashes in [the local validation record](../../docs/validation.json). It compiles the application with `--trust=0`, checks the transitive axiom set of the external result and each new theorem, and with `--fresh` calls `leanchecker --fresh --verbose Conclusion`. The machine-readable report is `bridge.json` in the work area.

## Scope

The standalone [Palomar candidate](../../formalization.yaml) compares the two reductions and related results. Its 70 comparisons and six verifier results apply to the local modules. This extra build checks a different, larger import graph. It keeps the origin and cost of the external analytic input visible. A local kernel replay confers no registration or independent editorial review.
