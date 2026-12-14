# Source concordance

Brice Pouly, [Reflected sign patterns of the Liouville function at every large total](https://doi.org/10.5281/zenodo.22959603). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 28 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `reflected_liouville_patterns_publication_en.pdf`


### `reflected_liouville_patterns_publication_sources/reflected_liouville_patterns_en.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 105–112 | `Four patterns at every large total` |
| Theorem 1.2 | 3 | 136–143 | `Uniform prime perturbations` |
| Corollary 1.3 | 3 | 151–156 | `A counting formulation of the budget` |
| Theorem 1.4 | 3 | 174–198 | `Prime totals with a logarithmic loss` |
| Classical input 2.1 | 7 | 306–312 | `Prime counts and the Liouville mean` |
| Classical input 2.2 | 7 | 314–320 | `Burgess at parameter two` |
| Classical input 2.3 | 7 | 322–328 | `Brun--Titchmarsh` |
| Classical input 2.4 | 8 | 330–342 | `A quadratic convolution and Siegel` |
| Classical input 2.5 | 8 | 344–346 | `Nonvanishing and Landau--Page` |
| Lemma 2.6 | 8 | 356–369 | `lem:uniformcosts` |
| Lemma 3.1 | 9 | 383–391 | `Rectangular product energy` |
| Lemma 3.2 | 9 | 396–406 | `Uniform reconstruction` |
| Lemma 4.1 | 11 | 475–482 | `Reflection-to-dilation descent` |
| Lemma 4.2 | 11 | 520–530 | `Quadratic averaging with small denominators` |
| Lemma 5.1 | 13 | 614–625 | `Prime-product moment` |
| Proposition 5.2 | 15 | 705–713 | `Oriented non-concentration` |
| Theorem 5.3 | 16 | 750–761 | `Generic logarithmic inverse` |
| Proposition 5.4 | 16 | 768–775 | `High-precision structured branch` |
| Lemma 6.1 | 17 | 798–815 | `lem:sourcemean` |
| Lemma 6.2 | 18 | 853–868 | `Unit means and sign masks` |
| Proposition 6.3 | 20 | 932–941 | `Common-deletion inventory` |
| Lemma 6.4 | 20 | 968–976 | `Quantitative signed supply` |
| Lemma 7.1 | 21 | 1017–1022 | `A positive upper bound` |
| Proposition 7.2 | 22 | 1036–1049 | `Uniform infinite-prime filtering` |
| Lemma 8.1 | 24 | 1141–1150 | `Disjoint-block selection` |
| Proposition 10.1 | 25 | 1218–1224 | `Value and derivative at a possible exception` |
| Lemma 10.2 | 26 | 1256–1261 | `lem:secondderivative` |
| Proposition 11.1 | 27 | 1311–1317 | `A necessary condition for uniform reciprocal robustness` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
