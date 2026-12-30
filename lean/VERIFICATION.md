# Formal verification of the paper in Lean

This document explains, for readers who may not use Lean, what has been verified and how. The list of every result with its
Lean theorem is `VERIFICATION_TABLE.md`.

## In one paragraph

The paper and its complete supplement contain 141 theorems, propositions, corollaries and lemmas (Theorem 2 of the main text is
listed in three lines). **Every one of them is stated and proved in Lean from the assumptions of the paper**, on top of Mathlib,
the standard library of formalised mathematics. No intermediate result is assumed.

## What Lean certifies

Lean is a proof assistant: a program that checks every step of a proof down to the axioms of mathematics, using Mathlib for
standard results (measure theory, Fourier analysis, linear algebra, probability). If a file compiles, every theorem in it is
proved, unless it uses `sorry` (an admitted gap) or an added axiom. `AxiomsCheck.lean` lists the axioms used by every
declaration of the formalisation and fails if any of them depends on anything other than the three standard axioms of Lean's
logic (`propext`, `Classical.choice`, `Quot.sound`).

## What Lean does not certify

- **That the Lean statement says what the paper says.** This is a matter of reading both. Each Lean statement was compared with
  the paper's statement and assumptions, clause by clause, by a reviewer other than its writer. Writing and review were both done
  with an AI system (Claude), so the comparison is not a check by an independent person. `VERIFICATION_TABLE.md` puts the number
  and label of each result next to its Lean theorem so that readers can compare them.
- **The wording of the written proofs.** Lean checks the statements by its own proofs. These mostly follow the supplement, but some
  take a different route (for example, the mixing lemma for the second chaos uses an exact factorisation instead of the
  fourth-moment theorem).
- **That the assumptions hold in a given model.** For many results the library contains an example that satisfies all the hypotheses
  together, but not for all of them.
- **The remarks, the simulations, the numerical checks and the data application.**

## Reading the Lean statements

- A result may correspond to more than one Lean theorem (for example one for each part, or for known and unknown smoothness);
  the table lists them all. Some Lean theorems are conjunctions that only collect others: `#check` shows the parts.
- Lean statements are sometimes slightly more general than the paper's (for example, an evenness or periodicity condition that is
  not needed is not assumed), and make explicit what the text leaves implicit (for example that a function is measurable).
- "Converges in distribution" is stated for estimators that are measurable, which the paper takes for granted; expansions and
  probabilities are stated without this condition, for maximisers with outer probability.
- Intermediate files contain lemmas that take further results as hypotheses; their comments say so. The theorems listed in the
  table do not.
- Suffixes such as `_58a` in the names of files and theorems are version tags without mathematical meaning.

## How to rebuild and check

From `lean/` (see `../REPRODUCIBILITY.md` for installation):

```
lake exe cache get
lake build
lake env lean AxiomsCheck.lean
lake env lean EmptyStructCheck.lean
python3 scripts/verify_table.py
```

The last command reads `verification_map.csv`, prints the axioms of every Lean theorem cited for a result, fails if one does not
exist or uses `sorry` or a non-standard axiom, and regenerates `VERIFICATION_TABLE.md`. `EmptyStructCheck.lean` lists the
types with a constructor without fields, to rule out hypotheses that are empty by mistake.

## Contents of this folder

- `GaussianLean/`, `AsymptoticStats/`: general results (Gaussian measures and fields, traces, tapers, lattice sums, Fourier analysis;
  weak convergence, Le Cam theory, central limit theorems for quadratic forms).
- `papers/mlejets/MLEJets/`: the formalisation of this paper.
- `papers/microergodic/Microergodic/`: the modules of the formalisation of the companion paper (arXiv:2612.10006) that are used here.

Only the modules needed for the results in the table are included. Lean toolchain and Mathlib version: `lean-toolchain`,
`lake-manifest.json`.
