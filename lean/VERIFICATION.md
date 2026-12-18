# Formal verification of the paper in Lean

This document explains, for readers who may not use Lean, what has been verified and how. The side-by-side list of every
result with its Lean theorem is `VERIFICATION_TABLE.md` (generated, see below); the row-by-row record with the details of
each formalisation is `COVERAGE_mlejets.md`, and the inventory of the intermediate results still taken as hypotheses is
`INPUTS_mlejets.md`.

## In one paragraph

The paper and its complete supplement contain 136 numbered results (theorems, propositions, corollaries and lemmas). All
136 are stated in Lean. **70 of the 136 are fully verified from the paper's assumptions** (class F). **The other 66 are
formalised with their argument checked in Lean from explicitly named intermediate results** (class C): the Lean proof
derives the result from the paper's assumptions together with a list of named intermediate statements, which are proved in
the paper but not yet in Lean. **All eleven inputs that we judged at high risk of error were checked by hand, line by line,
and their delicate steps were checked in Lean** (section "High-risk inputs" below). The formalisation found one error in
a lemma of the paper and one false sentence in a proof; both are fixed in the current version, and neither changes the
statement of a main result.

## What Lean certifies

Lean is a proof assistant: a program that checks every step of a proof down to the axioms of mathematics, using the
mathematical library Mathlib for standard results (measure theory, Fourier analysis, linear algebra, probability). If a
file compiles, every theorem in it is proved, unless it uses `sorry` (an admitted gap) or an added axiom. The build checks
both: `AxiomsCheck.lean` lists the axioms used by every declaration of the formalisation (12,348 declarations in this
repository) and fails if
any declaration depends on anything other than the three standard axioms of Lean's logic (`propext`, `Classical.choice`,
`Quot.sound`); there is no `sorry` and no added axiom.

Lean certifies the Lean statement, not the paper's text: whether the Lean statement says what the paper says is a matter of
reading both. Each fully verified Lean statement was checked against the paper's statement and assumptions, and
`VERIFICATION_TABLE.md` puts the paper's number and label next to the Lean theorem name so that readers can compare them.

## The two classes

- **F, fully verified.** The Lean theorem has the paper's conclusion, and its hypotheses are the paper's assumptions (or
  weaker ones), together with standing conditions of the setting stated in the paper (for example a bounded domain, or
  `0 < h <= 1` for the grid spacing). Nothing else is assumed. Where the Lean form differs in an inessential way from the
  text (for example an additive instead of a multiplicative error, or a constant made explicit), `COVERAGE_mlejets.md`
  records the reading.
- **C, verified from named hypotheses.** The Lean theorem has the paper's conclusion and is proved from the paper's
  assumptions plus named intermediate results. Each named input is a Lean proposition stated as a hypothesis, never an
  axiom, and corresponds to a step that the paper proves (often a lemma of the supplement, or a link between an abstract
  statement and the concrete Gaussian model). So the argument that assembles the result is machine-checked, and what
  remains is to formalise the named inputs. For each C row, `VERIFICATION_TABLE.md` names the inputs still open.

## Totals by part of the paper

From `COVERAGE_mlejets.md`. "Main text" collects the theorems and corollaries of the main text and those moved to the
supplement; the five tools of the supplement are "Trace" (trace representation), "Test" (test vectors), "KL"
(identifiability), "Likelihood" (the abstract likelihood theorem) and "Far" (the far region for unknown smoothness);
"Part 1" is general designs without measurement error, "Part 2" measurement error, "Part 3" regular grids.

| Part | F | C | Total |
|---|---|---|---|
| Main text | 1 | 11 | 12 |
| Part 2 (measurement error) | 0 | 11 | 11 |
| Trace | 14 | 1 | 15 |
| Test | 14 | 1 | 15 |
| KL | 3 | 0 | 3 |
| Likelihood | 10 | 2 | 12 |
| Far | 6 | 5 | 11 |
| Part 1 (general designs) | 4 | 20 | 24 |
| REML and Bernstein-von Mises | 0 | 2 | 2 |
| Misspecification | 0 | 1 | 1 |
| Part 3 (regular grids) | 18 | 12 | 30 |
| **All** | **70** | **66** | **136** |

## Results of the main text

| Result | Class | Comment |
|---|---|---|
| Theorem 1 (efficiency of maximum likelihood) | F | readable form of the likelihood theorem of the supplement (Theorem S2), fully verified on the concrete Gaussian experiment, including the unknown-mean part |
| Theorem 2 (any design) | C | the information bounds, LAN and maximum likelihood are derived from the test-vector lower bound and the verification lemma for general designs, which are taken as named inputs |
| Theorem 3 (regular grids) | C | derived from the grid lemmas; the far region in the smoothness on grids and part (f) remain |
| Corollary 1 (Matérn model on grids) | C | all constants fully verified; the claims follow from Theorem 3 |
| Corollary 2 (spectral moment estimator on grids) | C | the constants of (b) fully verified; via Theorem 3 |
| Theorem 4 (any design, with measurement error) | C | derived from the measurement-error propositions of the supplement, taken as named inputs |
| Theorem 5 (grids, with measurement error) | C | via the nugget theorem of the supplement; its exponents and constants are checked in Lean |
| Corollaries S9, S10, S15, S16 (designs covered, quadrature estimator, unknown mean, Bernstein-von Mises) | C | |
| Corollary S17 (only the jet needs to be modelled) | F | fully verified on the concrete Gaussian experiment |

The main supporting results on regular grids are fully verified, among them the information limit, LAN, maximum likelihood
and REML (Theorems S10, S11, S12, and S13, S14 with unknown smoothness), LAN with a nuisance parameter (Theorem S16), joint
maximum likelihood (Theorem S18), the one-step estimator (Theorem S21; known and unknown smoothness, with and without a
nuisance) and the uniform expansion (Proposition S14).

## High-risk inputs

Before the final checks, every intermediate result still taken as a hypothesis by a C row was ranked by the risk that the
paper's statement or proof of it is wrong or misses a condition. Eleven were ranked high: they are new in the paper and
delicate (orders of limits, uniformity, constants that depend on other quantities, boundary orders, measurement-error
rates, random designs). Each was checked by hand against the supplement, step by step, and its delicate steps were proved
in Lean. The labels H1 to H11 are used in `VERIFICATION_TABLE.md`.

| | Input | Outcome of the hand check | Checked in Lean |
|---|---|---|---|
| H1 | Lower bounds by test vectors (Steps 1-3 of the lower-bound theorem for general designs, and its measurement-error version): five limits taken in a fixed order | no error; the order of the limits and the uniformity in the direction confirmed | Steps 2-3 for power envelopes, uniformly in the direction |
| H2 | Far and near regions in the smoothness, with measurement error and on grids | no error; constants, rates and noise cut-offs confirmed | the rate and exponent bookkeeping (15 results) and a band-transfer lemma |
| H3 | Universal information limit on arbitrary designs at the boundary order, and uniform identifiability | no error; one wording fix (a threshold must not depend on the parameter), applied | the uniform band step and the constant part of the identifiability bound |
| H4 | Verification of the likelihood theorem with measurement error (nugget theorem) | no error | the envelope chain and the decoupling exponents (17 results) |
| H5 | Quadrature estimator on random designs, and its use of the companion paper | no error; the cited results of the companion paper confirmed | the rate of the regularity modulus used in the leakage bound |
| H6 | Far region for REML and profile likelihood | one false sentence in a proof, conclusion correct; fixed (see below) | a counterexample to the false sentence, and the corrected argument on the concrete model |
| H7 | Unknown smoothness together with a nuisance parameter | the combined assumptions are those of the paper; no missing condition | the one-step theorem and the uniform expansion fully verified in all four cases (known or unknown smoothness, with or without a nuisance) |
| H8 | Second-order limit of the information with measurement error | no error | the interchange of limits in Step 4 and the localisation estimates |
| H9 | Periodic sampling patterns | no error; two wording fixes (last digit of two constants; scope of a sentence), applied; independent numerical check of the constant | the domination bound used without proof in the paper is now proved |
| H10 | Designs with a density, measurement error | no error | the Schur-test step, derived from ball counts |
| H11 | Score bias at a wrong nuisance value | no error; one optional wording point | the assembly of the exceptional-set estimate from its four parts |

## What the formalisation found in the paper

- **Lemma S19 (`lem:tv-sum`, sums over test vectors), power-envelope clause.** As stated, the clause was false for `K`
  near 1, where `K` is the upper frequency of the band; the attempt to prove it in Lean led to a counterexample. The clause is only used for large `K`, so no result
  depending on it was affected. Fix: the clause now reads "for power envelopes and `K >= 2`", and it is fully verified in
  this form.
- **Proof of Theorem S4(c) (`thm:far-U`, far region, profile likelihood).** The proof stated that "the profile
  log-likelihood ratio is at least the full one at the true mean". This is false: with `n = 2`, mean design `M = e_1`,
  `Sigma_0 = I` and `Sigma_1 = diag(4, 1)`, the difference is `-3 y_1^2 / 8 < 0` almost surely (Lean:
  `MLEJets.ProfileFullCounter.profile_lt_full`). The conclusion holds by a different route: the profile log-likelihood
  ratio equals the restricted one plus a term bounded by the eigenvalue bounds. The proof now uses this argument, which is
  verified in Lean on the concrete model (`MLEJets.MeanE.MeanData.far_U_c_concrete`).
- **Wording.** A threshold in Assumption S11(iv) (`ass:L`) must not depend on the parameter (now stated); two constants in the
  table of periodic-pattern constants had the last digit wrong (corrected); the scope of a sentence on the dominating
  function for patterns was made precise.

## What the checks found in the Lean statements

Checking each Lean statement against the paper also caught problems on the Lean side, all corrected before the rows were
counted:

- **A hypothesis that is false for the model (vacuous statements).** Several statements with a nuisance parameter assumed
  that the laws of the whole data sequence under two nuisance values are absolutely continuous. For Gaussian models on the
  product of the data spaces this is false whenever the two values differ (Kakutani's theorem), so those statements said
  nothing for a wrong nuisance. They were restated with contiguity of the laws of the data at each sample size, which is
  derived, not assumed. Two other hypotheses were found unsatisfiable (a grid hypothesis required for every spacing `h > 0`,
  restricted to `0 < h <= 1` as in the paper; a domination bound required at the origin, where it cannot hold) and were
  restated.
- **Statements that assumed more than the paper.** Some versions with a nuisance required Assumptions A-B on an open set
  of nuisance values larger than the set `H` of the paper; they were restated with the assumptions only on `H`.
- **A statement that did not match the paper.** An early form of the likelihood theorem with an unknown mean centred the
  expansion at the score of the data rather than of the residuals, which is false for a non-zero mean; it was replaced by
  the paper's form.

## How to rebuild and check

From `lean/` (see `../REPRODUCIBILITY.md` for installation):

```
lake exe cache get
lake build
lake env lean AxiomsCheck.lean
python3 scripts/verify_table.py
```

The last command reads `verification_map.csv`, prints the axioms of every Lean theorem cited for a result, fails if a
theorem of an F row does not exist or if any cited theorem uses `sorry` or a non-standard axiom, and regenerates
`VERIFICATION_TABLE.md`. The GitHub Actions workflow `.github/workflows/lean.yml` runs these steps on every push. An
independent kernel re-check of the compiled proofs with `leanchecker` is described in `../REPRODUCIBILITY.md`.

## Contents of this folder

- `GaussianLean/`, `AsymptoticStats/`: general libraries (Gaussian measures and fields, traces, tapers, lattice sums,
  Fourier analysis; weak convergence, Le Cam theory, central limit theorems for quadratic forms).
- `papers/mlejets/MLEJets/`: the formalisation of the statements of this paper; `papers/mlejets/source/` is a copy of the
  supplement sections that the Lean comments cite by line.
- `papers/microergodic/Microergodic/`: the modules of the formalisation of the companion paper (arXiv:2612.10006) that this
  formalisation imports.
- `README.md`: a module-by-module description of the libraries. It describes the full library, of which this repository
  contains the part used by this paper; it mentions some files that are not included here (`ROADMAP.md`, `DEPRECATED.md`,
  old module names kept for compatibility, and the rest of the companion formalisation).
- `COVERAGE_mlejets.md`, `INPUTS_mlejets.md`: the detailed record. They were written as working documents and refer to
  the stages of the work by number.

The library was developed in a separate repository; this copy corresponds to its commit
`31898f2ba2b66b73a870a536157dd0cceb22e3a9`. Lean toolchain `leanprover/lean4:v4.37.0`, Mathlib commit
`a9579791846fd8b9cadd516216c2092eeda99397`.
