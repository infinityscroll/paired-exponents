# Paired exponents in Budaghyan–Helleseth semifields

[Read the paper](output/pdf/paired-exponents.pdf) · [Inspect the Lean statements](lean/BHClassification.lean) · [Download the offline verifier](https://github.com/infinityscroll/paired-exponents/releases/latest/download/witness.html)

**A proposed correction to [Feng and Li, Theorem 4.1](https://arxiv.org/pdf/1805.01637v1#page=6).** Over the field of $3^8=6{,}561$ elements, the two products with exponents 1 and 3 are isotopic, even though $3\not\equiv1\pmod4$. Three matrices on page 2 suffice to test this claim. The PDF also locates the disputed coefficient in the proof and gives a family of solutions with both coefficients nonzero.

For any odd prime power $q$ and fixed $\ell>1$, use the reduced exponents $0<d<\ell$ coprime to $\ell$ with $d+\ell$ odd. Allow the nonsquare and trace-zero parameters to vary.

| Relation | Necessary and sufficient condition | Lean declaration |
| --- | --- | --- |
| Isotopy | $d=d'$ or $d+d'=\ell$ | `BH.bh_isotopy_iff` |
| Strong isotopy | $d=d'$ | `BH.bh_strong_iff` |

In particular there are $\varphi(\ell)/2$ ordinary classes for each $\ell>2$. The complementary pairing follows also from earlier results of [Bierbrauer and Kantor](https://arxiv.org/pdf/1201.0366#page=15). [Göloğlu and Kölsch](https://arxiv.org/pdf/2109.04923#page=5) already give the aggregate count. Our focus is the discrepancy in the [2018 paper](https://doi.org/10.1016/j.ffa.2018.06.001), explicit maps, two proofs of necessity, and machine-checkable statements. We make no priority claim for the pairing or the aggregate count.

## Try to break the certificate

Save [witness.html](output/witness.html) and open it locally in a browser. It uses no external libraries. At $(1,\theta)$ the first product has encoding 921, and both routes give 259. Changing the first column of $M$ from 6485 to 6486 preserves invertibility but breaks eight basis comparisons. The exhaustive check finds its first mismatch at $(1,1)$.

For a separate calculation using only Python 3.10 or later, run

```sh
python3 -BES src/certificate.py
python3 -BES src/pair.py 3 1 4 1 --certificate
```

The first program computes in the polynomial quotient from scratch and checks both the isotopy and equation (4.2) on all 64 basis pairs. Bilinearity suffices. The second regenerates the columns using Appendices A and B. To obtain another triple, omit `--certificate` or supply other values of $p,e,\ell,d$. This implementation uses trial division and works best at modest sizes.

## Reproduce the calculations

```sh
sh reproduce.sh
sh reproduce.sh full
```

Both commands use the Python standard library. The second adds a C++17 compiler and an exhaustive test via field logarithms. It checks all **43,046,721** ordered pairs, including the zero-divisor test. The scripts compare with the checked-in [logs](output). The general program verifies 27 further cases. A different quadratic tower checks the normalized formulas and transports the certificate. Other scripts test the rank lemma, the input-slot equations and 29,344 distinct autotopisms across four small examples. These are checks within the project.

## Verify the formal statements

The project pins Lean and mathlib v4.36.0. With the Lean toolchain manager and enough disk space for mathlib, run

```sh
cd lean
lake exe cache get
lake build
```

The first setup requires network access. If the pinned compiler and built mathlib are already available through `PATH` and `LEAN_PATH`, run `sh lean/recheck.sh` from the repository root for a fresh sequential build. It treats warnings as errors.

* [BHTrace](lean/BHTrace.lean) and [BHCoordinates](lean/BHCoordinates.lean) give the two formulas for the complementary change of variables. [BHParameters](lean/BHParameters.lean) allows both coefficients to change.
* [BHDivision](lean/BHDivision.lean) proves the presemifield properties. [BHCounterexample](lean/BHCounterexample.lean) proves the family for $q\equiv3\pmod4$ and the explicit negation `BH.not_feng_li_6561`.
* [BHClassification](lean/BHClassification.lean) proves both directions of the table using the coefficient argument in Appendix C. Read the declarations to see the exact quantifiers. [BHRepresentatives](lean/BHRepresentatives.lean) allows the two presentations to have different field parameters on the same underlying field. It proves that isotopy forces the same parameters and verifies the splitting conclusion of Appendix D. For $\ell>2$ there are two strong classes of commutative isotopes. The second has a BH representative exactly when $\ell$ is even. At $\ell=2$ there is just one. The specific matrices, conics and autotopism counts are separate arguments.
* [BHFixedTotals](lean/BHFixedTotals.lean) and [BHTotals](lean/BHTotals.lean) count sets of classes at fixed parameters and across a whole field order. [BHExamples](lean/BHExamples.lean) instantiates these results on Galois fields. At order 6,561 there is one ordinary class for the parameters of our certificate, and a second for $(q,\ell)=(9,2)$. At order 729 there is one ordinary class with two commutative strong classes, only one of which contains a BH product.

The 34 Lean modules use the pinned dependencies in [lake-manifest.json](lean/lake-manifest.json). [The local log](output/lean.log) records the axioms and an optional export check. In a matching environment with `leanexport`, `con-ron`, `con-leche` and `nanoda_bin` installed, `sh lean/recheck.sh export` additionally checks the exported declarations. The only permitted axioms in that check are `propext`, `Classical.choice` and `Quot.sound`. These extra tools are optional. A machine proof checks the encoded propositions. The correspondence with the cited text is open to review.

## Paper and provenance

To rebuild the PDF, install pdfLaTeX with Latin Modern, TikZ and the packages listed in [paper.tex](paper.tex), plus Python with pypdf and ReportLab. Run `sh draft.sh` and `python3 -B finish.py` from the root.

Jitendra Prajapati directed the project and supplied the research context through [his work on Ferrers diagram codes](https://arxiv.org/abs/2608.08478v2). OpenAI Codex developed the derivations, proofs, code and manuscript and ran the checks. This is a research draft awaiting independent review. No author or journal endorsement is implied.

Corrections are welcome, especially a different reading of the hypotheses of Theorem 4.1, a failing certificate, or earlier references to the same discrepancy.
