# MLE-jets: inventory of the remaining named inputs (round 22a)

Purpose: the plan for moving the 99 class-C rows of `COVERAGE_mlejets.md` to class F. For every C row, the Lean theorem(s) it
cites were read (signatures of the `_paper`/`_global`/`_uniform`/`_near` versions where they exist, otherwise the skeleton
theorem) together with the row's own list of named inputs; every hypothesis that is neither an assumption of the paper's
statement nor a proved result is listed below once, deduplicated across rows.

Conventions.
* **Categories**: (a) *link*: identification of a skeleton object with a concrete one, or wiring of results already proved, no
  analysis; (b) *Mathlib gap*: a standard result missing from Mathlib; (c) *elementary*: provable from the library and Mathlib with
  modest effort; (d) *deep*: a real analytic argument of the paper.
* **Effort**: S (a few hours of one agent round, ≈ 1), M (one round, ≈ 2), L (two or more rounds, ≈ 4). The numbers are used
  only to order the work.
* Besides the 53 named inputs, two row-specific items are counted: **W** (wiring: the row's hypotheses are conclusions of other
  rows, already proved or proved once their own inputs are; 21 rows, S each) and **G** (a part of the statement not formalized
  at all, e.g. `thm:gdlan`(a), `thm:indep`(c), `thm:grid`(f), `prop:density`(d), `lem:pc-symb`(b); 18 rows, M each). A row
  becomes F when all its inputs, its W and its G are done.
* "F alone" = number of rows whose only remaining item is this input. Row sets are a reading of the cited signatures and of the
  coverage text; the first step of each round re-reads the theorem it targets (identifiers below are grep-checked).
* Paper sources: `paper/sections`, `paper/supp` of the paper repository (`supp/part1.tex`, `part2.tex`, `part3.tex`,
  `tool_*.tex`, `semipar.tex`).

## Status after round 29 (parallel a-d + merge)

- **E4 discharged for the concrete model** (29c): `p3PcSymbDiff_ofFold`, `p3PcUnifDiff_of_assAB`, `p3PcSymbOn_ofFold_assAB`
  (`MLEJets/Bridge/Part3SymbDiff.lean`) from `P3AssABEuclid` + `P3AssBDiff`, via `GaussianLean.hasFDerivAt_foldSum_param`
  (`GaussianLean/Lattice/TsumDerivSymb.lean`). Remaining premises are geometric (`θ₀+Δₙu ∈ Θ'`, `h n > 0`).
- **D7 lower half done** (29a): `p3PcInfoLower_of_grid`; D7 fully proved in `P3_thm_info_folded`; `lem:pc-info` F.
- **`P3FoldCov` from Assumptions A–B** (29b): `P3FoldModelAB.toFoldCov` (`lip`, `deriv`, `pd` proved). Composed at the
  merge: `P3_thm_info_AB` (`MLEJets/Bridge/P3InfoAB.lean`). Left for `thm:info`/`thm:infoS`: `GridHyp F_h` (lem:fold(1),
  for every `h > 0`), `|s_a| ≤ Km_{γ_a}` and `∇s_a` (lem:fold(3), quotient rule), `0 ≤ G.A`, identifications of `G`.
- **FinRep fix (`P3FoldSample`, 21 rows): option (A), `L²(C_h)` representation chosen** (29d). Library
  `GaussianLean/Matrices/L2Compression.lean` and `MLEJets/Bridge/L2Rep.lean` done. The paper's argument (supp/part3.tex 225–235, proof of `lem:pc-local`) applies `thm:lk-verify` (bounded case) with
`μ = Π(ω,ω)dω` on `L²(C_h)`; there is no discretisation and no sampling inequality anywhere. Option (B) would need a
*discretised* covariance, which is not the paper's `Σₙ(u)` (`∫_{C_h} f_{u,h}e^{iω(s-t)}dω`; no fixed nodes give
exact quadrature for the whole family, round 28c). So (B) either changes the model or needs an extra
approximation argument the paper does not have. (A) matches the paper, and with it the Christoffel bound
`Π(ω,ω) ≤ C₀` holds pointwise (`chrW_le_of_unit` plus the existing `christoffel_grid_weight`), so
**`P3FoldSample` is no longer needed at all**.

### Plan (from 29d)

**Step 0 — concrete `L2Rep` for Part 3** (new file `MLEJets/Bridge/P3L2RepFold.lean`). Take
`X = (Fin d → ℝ) × Fin 2` and `νₙ = (volume.restrict (gridCube (h n) 0)).prod count`, scaled by the constant in
`Σₙ` (`(h/2π)^d`-type, as in `D.Sig`). With `W = V n` (any square root of `Σₙ(0)`) and `b = W⁻ᵀeᵢ`:
`φᵢ(ω,0) = f_{0,h}(ω)^{1/2}∑ₛbₛcos(ω·s)`, `φᵢ(ω,1) = f_{0,h}(ω)^{1/2}∑ₛbₛsin(ω·s)`, symbol
`r_u(ω,ε) = f_{u,h}(ω)/f_{0,h}(ω) − 1` (independent of `ε`). Prove:
  - `L2Ortho` from `W Wᵀ = Σₙ(0)` and `Σₙ(0)_{st} = c∫_{C_h}f_{0,h}cos(ω·(s−t))` (needs `f` even; `cos(a−b) =
    cos a cos b + sin a sin b`);
  - `WhitensCov`: `W⁻¹Σₙ(u)W⁻ᵀ = 1 + Eη n u` by the same expansion with `f_{u,h}`;
  - Christoffel: for `∑cᵢ² ≤ 1`, `lin φ c (ω,0)² + lin φ c (ω,1)² = F_h(ω)‖trigPoly Tg a ω‖²` with `a = W⁻ᵀc`
    and `gridNorm F h (trigPoly Tg a) = ∑cᵢ² ≤ 1`; so `L2Rep.chrW_le` + `christoffel_grid_weight` (with `μ = chrW`,
    `lam = 1`) give `chrW (φ n) x ≤ C₀` for all `x`. This replaces `mu_le`/`P3FoldSample`.

**Step 1 — `lk_verify_bounded` for `L2Rep`** (new file `MLEJets/Bridge/L2LkVerify.lean`). Define the `L²` forms of
`HF2`, `HF3`, `HF4`, `Ept`/`HE`, `LocalM`, `HF5` (sums `∑ⱼ g_j μ_j` ↦ `∫ g·chrW dν`, filters `ρ ≤ A` ↦ set
integrals over `{ρ ≤ A}`, `lam` ↦ `ν` itself, so `lam_ball`/`lam_int` become integral facts already in
`GridEnvSys`/`lamBall_cells`-type lemmas with exact volumes). Prove `L2Rep.lk_verify_bounded` from the library
lemmas here (`norm_l2Mat_le` for (F2), `trace_l2Mat`/`trace_sq_l2Mat_le` for (F3), `eigen_l2Mat_of_range` for (F1)).
Differentiation under the integral for (E)→`HasDerivAt` of `Eη` in `u`: dominated by `M_a`, `M_aM_b` (bounded on
`C_h`, `ν` finite) — use `hasFDerivAt_integral_of_dominated_of_fderiv_le`.

**Step 2 — matrix conclusions** (new file `MLEJets/Bridge/L2ConditionsA.lean`): `L2Rep.conditions_a_of_hyps`
with the same statement as `FinRep.conditions_a_of_hyps` (H1, H2, S1_trace, tendsto_norm_D). The FinRep proofs
use only `‖E‖ ≤ sig`, `tr(E²) ≤ ∑r²μ`, `taylor_two_le` pointwise and `trace_gRem_le`; replace the sums by
integrals (Taylor bound pointwise in `x`, then integrate against `chrW`). Then `L2Rep.conditions_c_of_hyps` (for
`HypCM`) likewise.

**Step 3 — restate the consumers** (new files, `…L2` suffix; old statements kept):
  1. `P3PaperHyp0` → `P3PaperHyp0L2` (`rep` with `1 + L.Eη n u L.η₀`, `loc : L.LocalM`), and `P3PaperHypNuis.repB`
     / `hypC` with `L2Rep` (`ComposeP3.lean`).
  2. `P3GridRep` → `P3GridRepL2` (drop `mu_le`, `lam_*`; keep `M_eq`, `one_le_Cs`), `gridV13` → `gridV13L2`
     (`ComposePart3Local.lean`).
  3. `localM_of_rep_foldE`, `p3PaperHyp0_of_grid_foldE`, `hypPcLocal_of_link_grid` (`P3ChristDesignGrid.lean`);
     `gridRep_ofFold`, `gridLocalLink_finAtoms`, `P3FinHyps` (`ConcreteP3Atoms.lean`); `localM_ofFold_cells`,
     `p3PaperHyp0_ofFold_cells`, `hypPcLocal_ofFold_cells` (`P3GridRepFold.lean`, superseded: no cells needed).
  4. Row theorems taking `h0 : P3PaperHyp0`: `P3_thm_lan_paper_{local,global,env}`, `P3_thm_nuislan_paper_{local,global,env}`,
     `P3_thm_mle_paper{,_local,_global,_env}`, `P3_thm_grid_b_paper{,_local,_global,_env}`,
     `P3_thm_grid_d_paper{,_local,_global,_env,_uniform}`, `P3_prop_uniform_paper`, `hypUniformWhittle_of_paperHyps`
     (`ComposePart3Uniform.lean`), `p3LkTailHS_of_paperHyps` (`DeriveP23Tail.lean`), `p3InfoUnif_of_paperHyps`
     (`DeriveP23Info.lean`).
  5. FinRep-indexed helpers used by those proofs: `DeriveSup.repBu`, `repBd` and `ScoreSeqHyp` inputs in
     `DeriveScoreHS.lean` (these only need the matrices `Eη`, `∂ₐEη`, `∂ₐ∂_bEη`, so restate them over an abstract
     matrix family; `L2Rep` supplies them as `l2Mat` of `Dr`, `D2r`).
  Cheapest route for item 4: the row theorems use `h0` only through `F.conditions_a_of_hyps`/`conditions_c_of_hyps`
  and the `rep` equation. So in step 2 state a matrix-only record `RepMatConcl E D Eη B₁ B₂` (the conclusions),
  prove it from both `FinRep.LocalM` and `L2Rep.LocalM`, and restate only the entry lemma of each row file to take
  `RepMatConcl` (one restatement per file rather than per theorem).

## Status after round 28 (parallel a-d + merge)

> **MODELLING FINDING (round 28c) — read first.** `P3GridRep.mu_le` (the Christoffel bound read through the leverages
> `specW Φ` of the finite representation, L6) **cannot be proved in the current model**: a finite `FinRep` with fixed
> nodes cannot exactly whiten the paper's continuous-spectrum `Σₙ(u)` for all `u` (there is no exact quadrature for the
> whole family `f_{u,h}e^{iωk}`), and with `P3CovData.Sig` abstract, `Φ` is any isometry that whitens `Σ`, so its
> leverages say nothing about the Christoffel function of the design unless `Φ` is tied to the nodes. Round 28c reduced
> the gap to **`P3FoldSample`** (`MLEJets/Bridge/P3GridRepFold.lean`): row `j` of `Φ` is at most `√λ_jF_h(ω_j)^{1/2}`
> times the value at `ω_j` of the trigonometric polynomial of the whitened vector, whose `‖p‖²_{F,h}` is at most 1 — a
> **Marcinkiewicz–Zygmund-type sampling comparison** between the discrete quadrature on cells and the continuous norm.
> This is a gap of the finite-representation modelling decision of round 25, not an analytic step of the paper (the
> paper works with `μ = Π(ω,ω)dω` on `L²(C_h)`). **Fix options:** (A) an `L²(C_h)` (infinite-dimensional) version of
> `FinRep` and `lk_verify_bounded`, matching the paper; or (B) a concrete discretised covariance plus an MZ inequality
> proving `P3FoldSample`. **Rows that depend on it** (through `P3GridRep` → `LocalM`/`P3PaperHyp0`/`HypPcLocal`, the L5/L6
> column of the rows table): `lem:pc-local`, `thm:lan`, `thm:lanS`, `thm:nuislan`, `thm:mle`, `thm:grid`, `thm:onestep`,
> `thm:indep`, `cor:adaptive`, `lem:pc-nuis`, `thm:jointmle`, `thm:globalmle`, `thm:jointbeta`, `lem:pc-near`,
> `prop:uniform`, `cor:onestepmatern`, `cor:onestepdle3`, `cor:boundsS` (via `thm:lanS`), and in the main text
> `cor:verify`(c), `cor:closedform`, `cor:matern`. Not affected: `thm:info`/`thm:infoS`/`lem:pc-info` (D7), `lem:pc-K`,
> `lem:pc-norm`, `lem:pc-symb`.

One row moved to F after the merge check against `supp/part3.tex` l.184 (F 58, C 78): **`lem:pc-lower`**
(`pc_lower_construction1`, 28a). Merge-check decisions: (i) `Σ` is the complex `Σ[F_h]` of Construction 1 (`V = ℂ^{G_h}`)
with `Re tr` (the paper's `tr(SΠSΠ) = tr(Σ⁻¹Σ[g]Σ⁻¹Σ[g'])`, `lem:trace`; for even `F_h`, `sF_h` it is the real trace,
`re_trace_gridCovC_eq_specCov`); (ii) the error `3η⁻¹a^d#K C_M²‖s‖²_∞h^{2M}`
implies the paper's `C_Mη⁻¹h^{2M-d}‖s‖²_∞` by `#K ≤ (2π/(ah)+1)^d ≤ Ch^{-d}`; (iii) `ε_h` depending on `η` (fixed in the
lemma before `h → 0`; the paper's proof also multiplies its (a) term by `η⁻¹`) and `ρ₀` on `η'` (the `1+o(1)`) are the
paper's quantifiers; (iv) **fixed at the merge**: the `δ`-coefficient `C` was quantified after `δ`, which would not let
`pc-info` make `Cδ` small; `pc_lower`, `pc_lower_cells`, `pc_lower_cells_grad`, `pc_lower_construction1` now state
`∃ C, ∀ δ ∈ (0,¼], ...` (witness `C₂²q(∑|C_{e4}|)²(2π)^dd`). Inputs:
* **E6/D7 `lem:pc-lower`**: closed (28a: `GaussianLean/Tapers/GridCovariance.lean`, `MLEJets/GridTaper/TraceLower.lean`,
  `PcLowerConstruction.lean`; refactor to the abstract principle `TraceLowerBound`). D7 lower half item (1) (Construction 1
  realization) done.
* **D7 lower half item (2)**, taper with `eff(χ) ≥ 1-ε`, `tsupport χ ⊆ D°`: done (28b, `exists_isTaper_eff_ge`,
  `GaussianLean/Tapers/PlateauEfficiency.lean`). Remaining: `τ'_{R,A} → 0`, `E_ρ → 0`, `‖s_v‖_∞ → 0`, `(1+η'/g₀)⁻¹ → 1`,
  `ν⁻¹g₀⁻¹ = c_χ` and the `ε`-bookkeeping from `pc_lower_construction1` into `P3PcInfoLower`.
* **D7 item (3), hSig/hdSig**: done for the folded concrete model (28b, `P3FoldCov.toCovData`, `toCovData_hSig`,
  `toCovData_hdSig`, `hasDerivAt_Sig`, `P3_thm_info_folded_upper`; library `Traces/SpecCovDeriv`). **Reconciliation at the
  merge**: the two covariance constructions agree: `specCov (hm_·)(1_{C_h}w) = Re Σ[w]` entrywise for any integrable `w`
  (`re_gridCovC_apply`, `specCov_grid_eq_re`; `Im = 0` for even `w` is not needed for the real part), and the field `pd`
  of `P3FoldCov` follows on a grid design (`xⱼ = hmⱼ`, injective `m`, `F > 0` integrable on `C_h`) from
  `gridCovC_posDef` (`specCov_grid_posDef`, `GaussianLean/Tapers/GridCovarianceReal.lean`; `P3FoldCov.pd_of_grid`).
  Remaining fields of `P3FoldCov`: `lip`, `deriv` (derivative of the folded lattice sum in `u`, `hasDerivAt_tsum` with
  (B1) as majorant). Also at the merge: for even `w`, `Σ[w]` is real (`im_gridCovC_eq_zero`), and for even `w, w'`
  `Re tr(Σ[w]⁻¹Σ[w']Σ[w]⁻¹Σ[w']) = tr(Σ⁻¹Σ'Σ⁻¹Σ')` with the real `specCov` (`re_trace_gridCovC_eq_specCov`), so the
  conclusion of `pc_lower_construction1` holds verbatim for `P3FoldCov.Sig`, `dSig` on a grid design (even `F_h`,
  `s_vF_h`).
* **L6 `P3GridRep`** for the folded representation (28c): `lam_ball`, `lam_int` (cell volumes), `lam_nonneg`, `1 ≤ Cs`
  proved; `mu_le` reduced to `P3FoldSample` (see the finding above). Other inputs of `P3PaperHyp0`: `P3FinHyps`,
  `GridEnvSys`, `P3PcLocalSymb` (E4), `γ_a ≥ 0`.
* **E2** wired into all 14 `*_paper_local/global/uniform` + `hypGlobalVerif_*` theorems (28d, `_grid` versions,
  `MLEJets/Bridge/ComposePart3Grid.lean`) and into `prop:secondorder` (`P2_prop_secondorder_grid`); **E1** for `F_h = f_h`
  in `P2SecondOrderInputs` (`P2_prop_secondorder_foldE`). Not wired: E1 in the `GridHyp` constants of `far_sparse_unif`
  (`lem:far-sparse`, also needs E16). Coverage sweep (28d): no further C row closes by wiring; nearest: `cor:boundsS`
  (needs `thm:lanS`, Hájek convolution, external estimator), `prop:secondorder` (D4), `prop:secondlimit` (D3, D4).
* Library consolidation: `cell_sum_le_vol` (variable volumes, `Lattice/CellSums`) is the one general copy; `cell_sum_le`
  and 28c's `sum_cell_le_setIntegral` are corollaries. `tv_gridsum_c`, `tv_gridsum_c_complex` moved to
  `GaussianLean/Traces/TestVectorTrace.lean`.

## Status after round 27 (parallel a-d + merge)

Six rows moved to F after the merge check against `supp/tool_trace.tex`, `supp/tool_far.tex` and `supp/part3.tex`
(F 57, C 79): `gd-lem:christ`, `lem:christoffel`, `lem:pc-facts` (27a), `lem:nlmass`, `lem:far-contrast` (27d),
`thm:gammaS` (27c). Merge-check decisions: the Euclidean hypotheses of `christoffel_fold_unif` are exactly Assumption A
and (B2) with uniform constants (same reading as E1 in round 26d); the integral consequences of `lem:pc-facts`(ii) were
not stated and were added at the merge (`pc_facts_ii_integrals`, `gridChrist`); `lem:nlmass` needs neither the lower
density bound nor distinct locations; `lem:far-contrast` uses only the rank of `A` (`AᵀM = 0` not needed) and gives
`C = 5`; for `thm:gammaS` the formal `AssE`, `AssF`, `AssG` match Assumptions E–G, the mixed partial asked in both orders
and `f = exp ∘ log f` are harmless readings, G's envelopes are `1, m_2 = w_2, Λ̄_h = Λ_h` on `C_h`. Inputs:
* **E2 discharged** (27a, `GaussianLean/Fourier/ChristoffelPeriodic.lean`): `localMass_gridNorm` at radius `0` and at
  every `R < π/h` (`T ⊂ hℤ^d`, measurable `Λ_h^*`-periodic `F_h`, `0 < h ≤ 1`, `r = d+1`, `C_d = foldOneConst 1 r d`);
  instances `P3ChristDesign`, `P3ChristDesignR` (`p3ChristDesign(R)_of_periodic`, `p3ChristDesign(R)_foldE`). The
  `*_paper_local/global/uniform` theorems still carry `hdes : P3ChristDesign ...`, each dischargeable in one line.
  `P2SecondOrderInputs` ("periodic local masses for `R < π/h`") is dischargeable by `localMass_gridNorm` (not wired).
* **`lem:pc-lower`** (E6/D7): oscillation (mean-value step) and `ō` comparability discharged (27b,
  `pc_lower_cells_grad`). Only the grid realization of `Π, S, u_k` is left: `Πu_k = u_k`, Gram row sums,
  `⟨Su_k,u_k⟩ = sQ/N_k`. The complex test-vector version `tv_gridsum_c_complex` is proved. Proposed refactor (27b):
  `pc_lower_grid` should take the abstract lower-bound principle
  `∀ t : K → ℝ, c{(1-η)ν∑t² - η⁻¹ν∑(σ_k-t_k)²} ≤ T` in place of `(P, S, u)`, so that the real and complex realizations
  are one-line corollaries (preferred over realifying with doubled index `K × Fin 2`).
* **D7 lower half** (`P3PcInfoLower`) still open: (1) Construction 1 realization: `V = ℂ^N`, `Π = I`,
  `S_v = Σ^{-1/2}Σ'_vΣ^{-1/2}`, `u_k = Σ^{1/2}a^k/‖Σ^{1/2}a^k‖`, `a^k_j = gridVec h χ k m_j`: support of `gridVec` in the
  design, `a*Σ[g]a = ∫_{C_h}g|gridFT h χ k|²` (`specCov` of a folded density against a finite trigonometric sum), Gram
  row sums from `taper_three`; (2) the taper choice with `eff(χ) ≥ 1-ε` and support in the design region needs a smooth
  plateau bump (`ContDiffBump`, `eff_ge_of_plateau`/`eff_ge`), then `τ'_{R,A} → 0`, `E_ρ → 0`, `‖s_v‖_∞ → 0`,
  `(1+η'/g₀)⁻¹ → 1`, `ν⁻¹g₀⁻¹ = c_χ` and the `ε`-bookkeeping; (3) hSig/hdSig: `Σₙ = specCov xₙ(F_h1_{C_h})` needs a
  concrete covariance from the density (`P3CovData.Sig` is abstract; folding identity on `hℤ^d`).
* **`lem:pc-local`, `P3PaperHyp0` (L5)**: `P3ChristDesign` and (for `F_h = f_h`) `P3PcFactsHyp` removed
  (`hypPcLocal_of_link_grid`, `localM_of_rep_foldE`, `p3PaperHyp0_of_grid_foldE`). Remaining: the finite-`dω` fields of
  `P3GridRep` (`mu_le`, `lam_ball`, `lam_int`; L6) and `1 ≤ Cs`; for `P3PaperHyp0` also `P3FinHyps`, the envelope
  systems `GridEnvSys` and `P3PcLocalSymb`.
* **`lem:nlmass`** W item (repeated locations `k^ε_T ≤ k_{T'}`, trace identity with noise) and **E22** (contrast version of
  `prop_far_of_blocks`) done (27d).
* **`thm:gammaS`** remainder (check of Assumptions E–G for the Matérn jet) done (27c).

## Status after round 26 (parallel a-d + merge)

Two rows moved to F after the merge check against `supp/part3.tex` and `supp/part1.tex` (F 51, C 85): `lem:pc-env`
(26a: boundary order `γ_a = d/2`, logarithmic growth of `∫_{C_h}m_{d/2}²`, regime `2γ_a ≤ d`) and `prop:random` (26b:
`prop_random_F`; the hypotheses "points in `D` for every `ω`", "atomless law" and the model of (c), (d) judged harmless
versions of the paper's). `thm:gammaS` stays C: part (b) begins "Assumptions E–G hold for `(τ, a, β)`", which is part of
the statement and is not formalized; everything else in (a)–(b) is proved. Inputs discharged or changed:
* **D7** (`P3PcInfoInput`) split (26c, `MLEJets/Bridge/P3PcInfoUpper.lean`):
  - **upper half proved** (`p3PcInfoUpper_of_grid`): `tr(Σ⁻¹Σ'_vΣ⁻¹Σ'_v) ≤ (1+ε)c_DW + Cb²`, under the grid-realization
    hypotheses `Σₙ = specCov xₙ (F_h1_{C_h})`, `Σ'_{n,a} = specCov xₙ (s_aF_h1_{C_h})` at distinct points, `Σₙ ≻ 0`
    (the folded form of `lem:trace`; `P3CovData`'s matrices are abstract), `P3ChristDesignR` (local masses at every
    radius `R < π/h`, i.e. E2 at radius `R`) and `|s_a| ≤ Km_{γ_a}` everywhere (`P3PcSymbA` gives it off the dual
    lattice; an a.e. version is a small open item);
  - **lower half open** (`P3PcInfoLower`): essentially `lem:pc-lower` with `s = s_v` (`pc_lower`, `pc_lower_cells`)
    plus the choice of `χ` (`eff(χ) → 1`), `η, δ, R, ρ`, and the grid realization of `Π, S, u_k`.
  `thm:info`, `thm:infoS` become F once the lower half and the grid realization are proved.
* **E1** (`P3PcFactsHyp`) **discharged** for `F_h = f_h` (26d, `p3PcFactsHyp_foldE`, library
  `GaussianLean/Lattice/FoldingEuclid.lean`). Other E1 consumers (`P2SecondOrderInputs`, the `GridHyp` constants of
  `far_sparse_unif`) not yet wired (`gridFacts_foldE` plus `christoffel_grid_add_const` should suffice).
* **E3** (`P3DensU`, `P3PcUnifDens`) **discharged** from Assumptions A–B on `Θ'` in Euclidean norms (26d,
  `p3DensU_of_assAB`, `p3PcUnifDens_of_assAB`). At the merge `P3PcUnifDens` was restated "eventually in `n`" (bounds at
  `θ_u` for `n ≥ N(T)`; consumers `p3SymU_pert`, `p3WhittleCont_of_link` adapted), a weaker hypothesis that matches the
  paper's `θ₀ + Δₙu ∈ Θ'` for large `n`.
* **`hL2`** **discharged** (26d, `memL2_p3Sym_of_densB`).
* **D13** (`thm:gammaS`) **discharged** (26a, `gammaS_b_d4_final`: the `ex:matern` asymptotic `∫_{C_h}s_a² ∼
  2π²β₀²log(1/h)`). The row's remaining gap is the E–G verification sentence (above), not a D13 item.
* **L5 / `P3PaperHyp0`**: reduced to `LocalM` (26d, `p3PaperHyp0_of_finHyps`), which the grid route provides
  (`p3PaperHyp0_of_grid`) once E2 is done. So `P3PaperHyp0` is no longer independent: it is `lem:pc-local`/E2.
* **E2** (periodic local masses `LocalMass (F h) T (gridNorm F h) R r C_d`) **open**. Plan (about one round, M):
  (i) `trigPoly T a` is `(2π/h)ℤ^d`-periodic for `T ⊂ hℤ^d`; (ii) cover `ℝ^d` by `C_h + 2πq/h` (`exists_rep_cell`),
  `lintegral_iUnion_le`, translation invariance; (iii) `lintegral_tsum` and periodicity of `|p|²F_h` give
  `∫|p(ω-ζ)|²F(ω-ζ)(1+|ζ|)^{-r}dζ ≤ ∫_{C_h}|p|²F · sup_x∑_q(1+|x-2πq/h|)^{-r}`; (iv) the lattice sum is
  `≤ foldOneConst 1 r d` for `h ≤ 1`, `r > d`; (v) radius `0`: `closedBall 0 0` is null for `d ≥ 1`; the radius-`R` part
  (needed by `P3ChristDesignR`) is the same computation with `∫_{B(0,R)}`.
* **`lem:nlmass`**: not reached. For distinct locations it is a wiring (`gdhs_d_noise_paper` with `γ = 0` and
  `2γ = γ_a`, `nlmass_trace`, an `ε`-analogue of `abs_integral_mul_gramDens_le`); the only real gap is the
  repeated-locations reduction `k^ε_T ≤ k_{T'}` (`T'` the distinct set; coefficients at a repeated location add).
* Not reached: `hac`, B4, E16.

## Status after round 25 (parallel a-d + merge)

Two rows moved to F (F 49, C 87): `lem:tv-sum` (power-envelope clause with `K ≥ 2` and the orders of `ϑ_a`, 25b) and
`prop:gdconc` (concrete information as a function of the points, 25d). Checked against `supp/tool_test.tex` and
`supp/part1.tex` at the merge. Inputs discharged or changed:
* **L5** (partly): `P3RepMatches`, `P3AllMatches`, `P3RemlPath`, `hcond` **proved** for the atoms `finAtoms` built from a
  finite representation under the finite-form bundle `P3FinHyps` (`MLEJets/Bridge/ConcreteP3Atoms.lean`; `nuis1` =
  aggregated `HN1seg`, `nuis2` = membership in `𝒰₀ × H₀`). Open: `P3PaperHyp0`, `hac` (round-24 note).
* **L6** (partly): **proved** for the concrete grid/atoms: `P3GridLocalLink` (given `P3GridRep`), `P3GridGlobalLink`
  (all fields; at the merge its `nuis` field gained the premise "`calU × H` eventually inside `𝒰₀ × H₀`", supplied by its
  only use `hypGlobalVerif_of_link` with `𝒰₀ × H₀ = preU calU × H`; the paper-level theorems take the link at their own
  sets, a weaker requirement), `P3GridUnifLink` (given `s ∈ L²`), `P3GridNearLink` (`Δ ≥ 0`; scales and the `AssKiii`
  reading remain the link's content), `normJ` (`Δ = diag(J_h)^{-1/2}`), `P3PcSymbFoldLink`, `P3GridRep` for the folded
  representation except the finite-`dω` fields `mu_le`, `lam_ball`, `lam_int`. Open in L6: those three fields.
* **`lem:pc-env`** stays C after the merge check: the concrete `AssAB` reads the regime as `2γ_a < d`, but Assumption B
  allows `γ_a = d/2`. New small item: `∫_{C_h}m_{d/2}² → ∞` (logarithmic) in `tendsto_integral_mEnv_sq` and the regime
  field relaxed to `2γ_a ≤ d` (effort S).
* **E6** for `lem:pc-lower`: the cell geometry discharged (`pc_lower_cells`); E6 now open only in `cor:far`.
  `lem:pc-lower` keeps: grid realization, oscillation (mean value step), `ō` comparability on cells.
* **D13** (`thm:gammaS`): `scale`, `indep` **discharged** for the concrete `J_h` (`GammaSScale`, `GammaSIndep`);
  (b) for `d ≥ 5` has no named input; `d = 4` `GammaSDecouple` reduced to the `ex:matern` asymptotic
  `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)` (`GammaSD4`), the only open D13 item. Part (a) unchanged.
* **`prop:random`**: link items reduced to `hΦle` (`phiSet(T_n) ≤ C_Φn^α`, conversion of `phiFin` to the `lintegral` form)
  and `hrate` (variant of `gram_info_increment` with `Q₁ ⪯ 2Q₂ + κG`, `|c'| ≤ C(n-1)^{-γ_j/d}`).
* Not reached: `hac`, B4, E16, `lem:nlmass`.

## Status after round 24 (parallel a-d + merge)

No row moved (F 47, C 89). Inputs discharged or changed:
* **L7** (`KLComparable`): **discharged** for every Part 1 model with Gaussian atoms (`klComparable_of_gaussian`,
  `klComparable_of_allMatches`, `genmle_b_paper_kl`, `genmle_b_of_norming_paper_kl`, `MLEJets/Bridge/KLComparableLink.lean`).
  The 9 rows using it lose this input; the abstract-skeleton wrappers (`CorField`, `Partials19b.cor_verify_abc`,
  `ComposeFieldP1`, `ComposePart1Verify.allHyp_of_link`/`genmle_b_of_link`) still carry it until wired (one line each).
* **L2** (partly): `P1VerifyLink` fields `F1_of_range`, `sigDR_le` and (E) at a point, for a finite representation
  sampling the continuous symbol (`MLEJets/Bridge/P1SamplingLink.lean`). Open: `μ_eq`, `M_eq` (impossible for
  `FinRep.toRep`, which sets `μ = 0`, `M = 0`; needs a `Rep` with the continuous `μ_T` and `RepMatches.hf4`, i.e. E9).
* **L5** (partly): `P3IsCovAt`, `P3IsCovModel` **proved** for the concrete model `P3CovData.toModel`
  (`MLEJets/Bridge/ConcreteP3.lean`). Open: `P3RepMatches`, `P3AllMatches` (atom readings; build the atoms from a `FinRep`;
  `nuis1` must be an aggregated, `n`-independent statement to serve both `P3RepMatches.nuis` and `P3GridGlobalLink.nuis`;
  `specLo` as `inf'` needs `0 < Nₙ`; `kl₂` via `CovData.toReal_klDiv_eq_klM`), `P3RemlPath` (`rfl` once `Lreml` is the
  contrast log-likelihood). **New gap `hac`**: the hypothesis `∀ η ηs, HypC η → HypC ηs → QM η ≪ QM ηs` (one product space
  for all `n`) is false in general for the concrete model (`⊗ₙN(0,Σₙ(0,η)) ≪ ⊗ₙN(0,Σₙ(0,ηs))` needs Kakutani's condition).
  It is used only through `contig_const_of_absolutelyContinuous` in `expand_transfer` (`GaussianP3`, `GaussianP23Eigen`),
  and threaded through 11 files (`DeriveP23Paper`, `ComposeP3`, `ComposePart3Env/Local/Global/Uniform/Info`,
  `ComposeField`, ...). Restating it per `n` is not local, and `Pn n 0 η ≪ Pn n 0 ηs` per `n` alone does not give the
  contiguity used; the right replacement is `Contig (fun n => Pn n 0 ηs) (fun n => Pn n 0 η)` (the paper's per-`n`
  contiguity) with `expand_transfer` restated for functions of the `n`-th data vector. Effort M; not done in round 24.
* **L6** (partly): `P3GridEnvLink`, `P3GridInfoLink`, `P3GridKLink` **proved** for the concrete grid `P3GridData.toGrid`
  (`MLEJets/Bridge/ConcreteP3Grid.lean`). Open: `P3GridLocalLink`, `P3GridGlobalLink`, `P3PcSymbFoldLink`,
  `P3GridNearLink`, `P3GridUnifLink`, `P3GridRep` (need the atom construction above), `normJ` (choose `Δ = diag(J_h)^{-1/2}`).
* **E11** (`P3PcKSpec`): **discharged** (`p3PcKSpec_of_dens`); the model-side reading is the hypothesis `hSig`.
* **B1** (McDiarmid), **B2** (Efron-Stein), **B3** (Hewitt-Savage): **discharged** (library `AsymptoticStats/McDiarmid`,
  `EfronStein`, `HewittSavage`, `SymmetricIIDProved`; `EfronSteinSymm` now asks measurability of `u ↦ F(T_n(u))`).
  `prop:random`, `prop:gdconc` keep only link items (the design functionals and the bounded differences of the concrete
  information as functions of the points). B4-B7 not attempted.
* **D13** (partly): `meas`, `dom` of `GammaSInputs` discharged (`MLEJets/GammaSDom.lean`); open: `scale` (change of
  variables once `J_h` is concrete), `indep` (linear independence of `1,σ,Λ₀`; plan in the `thm:gammaS` row), `d = 4` items.
* **`lem:tv-sum`** power-envelope clause: the erratum is **fixed in the paper** (author's decision, paper commit 16ad784:
  "For power envelopes and `K ≥ 2`"). The Lean proof of the clause with `K ≥ 2` remains for the next round.
* Not reached: E3 `P3DensU`, E10 `P3EnvNear`/`P3RawNear`, E16, B4, L11, E22.

## Status after round 23b

Rows moved to F in round 23b: `cor:kl-int`, `prop:kl-ID`, `lem:far-lattice`, `lem:tv-close`, `lem:quclose`, `lem:gdhs`
(F 47, C 89). Inputs discharged or changed (details in `ROADMAP.md`, round 23b, and the coverage rows):
* **E6** (lattice cells / cover geometry): done for `lem:tv-sum`(b),(c) (`GaussianLean/Lattice/AnnulusCells.lean`:
  `annIdx`, cells inside `{ρ/2 ≤ |ω| ≤ 2K}`, cover up to `N`, count `ϖ#𝒦 ≤ (2K)^d|B_1|`) and `lem:far-lattice`
  (`GaussianLean/Lattice/BandHalfSpace.lean`: half-spaces, `∫_{B∩H} = ½∫_B`, boundary layer `≤ CsK^{d-1}`, counting).
  Still open in the E6 rows: `lem:pc-lower` (grid cells of `C_h^δ \ B(0,ρ)`, same technique), `cor:far` (other inputs).
* **L10** (`TvSumBC`): discharged by `tvSumBC_of_cells` (`MLEJets/KLIntPaper.lean`); `cor_kl_int_paper`,
  `kl_ID_c_paper`. The consumers `lem:gdkl`, `prop:nlkl` (`P2NlKLTestVec`), `prop:quident` still need their other links
  (concrete test vectors of Constructions 2–4, D5/D6).
* **E21** (`lem:tv-close`): done (`GaussianLean/Traces/ModelClosenessFk.lean`, `MLEJets/TvClosePaper.lean`).
* **E7'** (`lem:quclose`): done (uniform-in-`b` theorems in `QuClose.lean`, `QuCloseTV.lean`; (c) in
  `QuCloseCPaper.lean`; uniform model Gram bound `GaussianLean/Tapers/GramUniform.lean`).
* **E9** (`lem:gdhs` part): done: noisy design density `gramDensEps` with `eq:tr-noisyk` (`k^ε_Tf ≤ min{k_Tf, nf/σ²}`,
  `GaussianLean/Traces/NoisyDesign.lean`) and the radial orders (`GaussianLean/Lattice/RadialOrders.lean`). Remaining E9
  rows: `lem:nlmass` needs repeated locations (`k^ε_T ≤ k_{T'}` for the distinct set `T'`, via the extremal
  characterization) and `μ^ε(ℝ^d) = tr(Σ_fΣ₀⁻¹)`; the rest as before.
* **`lem:tv-sum`**: (a)–(d) on the concrete cells done; one clause left (the power-envelope order of `E_diag`), which is
  false as stated for `K` near 1 (counterexample in the coverage row); paper fix `K ≥ 2` (applied in the paper after round 24).
* **E22** (`lem:far-contrast`): not reached.

## Status after round 23a

Rows moved to F in round 23a: `gd-lem:taperc`, `gd-lem:close`, `gd-thm:bound`, `prop:infolimit` (F 41, C 95).
Inputs discharged or changed (details in `ROADMAP.md`, round 23a, and the coverage rows):
* **R**: `gd-lem:taperc` → F (uniform constants `qinner_rate_uniform`, `weighted_qnorm_le_uniform` with `C_W`,
  `symbol_qnorm_le_uniform`). `lem:tv-close` is *not* clear: new elementary item **E21** (the paper's `f(k)`-form
  hypotheses with `ε' ≠ ε`, the power-envelope clause, part (b) with weight `log²(2+|ω|)`), effort M.
* **E7**: the `gd-lem:close` part done (`gd_lem_close`, `close_eps_tendsto`, `GaussianLean/Tapers/CloseRates.lean`).
  `lem:quclose` keeps E7' : uniformity over `b ∈ [b_-, b_+]`, the (c) arithmetic and `L²(f₀)` memberships (M).
* **E5** (`RatesHyp`): discharged for even `f` on `ℝ^d` (`GaussianLean/Traces/GramChristoffel.lean`:
  `specCov_posDef`, `gramDens_le_christDens`; `MLEJets/RatesPaper.lean`: `RatesPaper.toRatesHyp`, threshold `ρ₀`).
  `gd-thm:bound` → F. `gd-cor:rates` stays C only for the clause of (a) that invokes the van Trees argument of
  `gd-cor:minimax` (E19). `gd-cor:intermediate` still needs the lower bound (D5).
* **L9**: `Microergodic.thm_fisher_paper` imported (`MLEJets.P3_prop_infolimit_paper`); `prop:infolimit` → F.
* **W** of `lem:nlmass`, `lem:far-contrast`, `lem:gdkl` and **L11** (`lem:semiaug`): rechecked, not wirings. `lem:nlmass`
  needs the concrete noisy design measure and eq:tr-noisyk (part of E9); `lem:far-contrast` a contrast version of
  `prop_far_of_blocks` (new item **E22**, M); `lem:gdkl` the concrete test-vector chain (E6, L10, D5 links); `lem:semiaug`
  Lean definitions of `ass:ellip`, `ass:scorebounds` for a parametric family (L11 re-rated M).
* **E6, L10**: not reached (lattice cells, cover, counting; plan in the `lem:tv-sum`, `lem:far-lattice` rows).
* **E9**: `lem:gdhs`(b),(c) for the design density now free of inputs for even `f`; noise part and the `γ = d/2` order open.

## Counts

| Category | Distinct inputs | Rows to F by one input alone |
|---|---|---|
| (a) link | 11 (L1-L7, L9-L11, P1V) | 3 (`prop:infolimit` L9, `lem:semiaug` L11, `lem:pc-env` L6) |
| (b) Mathlib gap | 7 (B1-B7) | 3 (`prop:gdconc` B1; `lem:tr-sigma`, `lem:far-brackets` B4) |
| (c) elementary | 18 (E1-E13, E15, E16, E19, E20, R) | 14 |
| (d) deep | 17 (D1-D16, D18) | 5 |
| W (row wiring) / G (unformalized parts) | 21 / 18 | 2 (W of `lem:nlmass`, `lem:far-contrast`) |

Only 27 of the 99 rows have a single remaining item. The large blocks are Part 3 (Part 3 skeleton links L5: 25 rows; grid
links L6: 27; fold transfer E1 and local masses E2: 22 each; E3, E4: 19 each; information input D7: 20) and Part 1 (links
L1, L2 and the verification wiring P1V: 12 rows each); the design-measure orders E9 enter 23 rows.

## Item 2 of the round (cheap (c) inputs)

None was discharged: every (c) input that looks short (E3 `P3DensU`, E10 `P3EnvNear`/`P3RawNear`, E11 `P3PcKSpec`, E12
`QuadleakDeltaRate`) is stated over skeleton objects (`Sig`, `Mh`, `fu`, `M.Δ`) that are only tied to concrete ones by the
links L5/L6, so it cannot be proved before them; E12 is free-standing but its row (`lem:quadleak`) also needs D15. No row moved
to F this round.

## Inputs

### (a) link

| Id | Input | Lean | Paper source | Note | Effort | Rows using it | F alone |
|---|---|---|---|---|---|---|---|
| L1 | Part 1 skeleton links | `IsCovExper`, `PaperHyp0`, `RepMatches`, `AllMatches`, `GammaLink` (Part 1 skeleton `Model`/`Exper`/`Rep`; `Skeleton/Part1.lean`, `Bridge/ComposeLikThm.lean`, `Bridge/ConditionsInputs.lean`) | sec:lk-setting; the Gaussian model of Part 1 | Restate on `C.toExper` / `FinRep.toRep` as done for `thm:lk-main`, `thm:semipar` in `Bridge/ConcreteLinks.lean` (round 21a) | M | 12: `cor:reml`, `cor:verify`, `prop:bvm`, `prop:qureml`, `prop:reml`, `thm:bvm`, `thm:far-U`, `thm:gdlan`, `thm:gdmle`, `thm:gdperiodic`, `thm:genlan`, `thm:genmle` | 0 |
| L2 | P1VerifyLink | `P1VerifyLink` (`Bridge/ComposePart1Verify.lean`) | pa-lem:verify (continuous representation `μ_T = D_n dω`) | link skeleton atoms to the continuous representation | M | 12: `cor:field`, `cor:reml`, `cor:verify`, `pa-lem:verify`, `prop:bvm`, `prop:reml`, `thm:bvm`, `thm:gdlan`, `thm:gdmle`, `thm:gdperiodic`, `thm:genlan`, `thm:genmle` | 0 |
| L3 | field-model links | `P1FieldLink` (`Bridge/IdentifyFieldP1.lean`), `P3IsFieldModel`, `P3FieldVersion`, `FieldDesignDense` (`Bridge/IdentifyField.lean`) | thm:lk-field, sec:field | the model carries the field on `D`; `Lc` is a version of the field LLR | M | 7: `thm:gdlan`, `thm:gdmle`, `thm:genlan`, `thm:genmle`, `thm:indep`, `thm:jointmle`, `thm:lk-field` | 0 |
| L4 | Part 2 skeleton links | `P2IsCovAt`/`P2IsCovModel`, `P2PaperHyp0`, `P2RepMatches`, `P2AllMatches`, `hcont` (`Bridge/IdentifyP2.lean`, `Bridge/ComposeP2.lean`, `Bridge/ConditionsInputsD1KL.lean`) | Part 2 Gaussian model | Part 2 analogue of `ConcreteLinks` | M | 5: `cor:matern`, `prop:nlbeta`, `thm:grid`, `thm:nugget`, `thm:part2` | 0 |
| L5 | Part 3 skeleton links | `P3IsCovAt`/`P3IsCovModel`, `P3PaperHyp0`, `P3RepMatches`, `P3AllMatches`, `hac`, `P3RemlPath` (`Bridge/IdentifyP3.lean`, `Bridge/ComposeP3.lean`, `Bridge/ConditionsInputsD1KL.lean`) | Part 3 Gaussian grid model | Part 3 analogue of `ConcreteLinks` | M | 25: `cor:adaptive`, `cor:closedform`, `cor:matern`, `cor:onestepdle3`, `cor:onestepmatern`, `cor:verify`, `lem:pc-K`, `lem:pc-info`, `lem:pc-local`, `lem:pc-near`, `lem:pc-norm`, `lem:pc-nuis`, `prop:uniform`, `thm:globalmle`, `thm:grid`, `thm:indep`, `thm:info`, `thm:infoS`, `thm:jointbeta`, `thm:jointmle`, `thm:lan`, `thm:lanS`, `thm:mle`, `thm:nuislan`, `thm:onestep` | 0 |
| L6 | Part 3 grid links | `P3GridEnvLink`, `P3GridInfoLink`, `P3GridKLink`, `P3GridLocalLink`, `P3GridGlobalLink`, `P3PcSymbFoldLink`, `P3GridNearLink`, `P3GridUnifLink`, `normJ`, `P3GridRep` (`Bridge/ComposePart3{Env,Info,Local,Global,Near,Uniform}.lean`) | sec:pc-verify (Whittle value `J_h`, folded symbols `s_a`, envelopes) | needs a concrete `P3Grid` built from the folded density `f_{θ,h}` | L | 27: `cor:adaptive`, `cor:closedform`, `cor:matern`, `cor:onestepdle3`, `cor:onestepmatern`, `cor:verify`, `lem:pc-K`, `lem:pc-env`, `lem:pc-facts`, `lem:pc-info`, `lem:pc-local`, `lem:pc-lower`, `lem:pc-near`, `lem:pc-norm`, `lem:pc-nuis`, `lem:pc-symb`, `prop:uniform`, `thm:globalmle`, `thm:grid`, `thm:info`, `thm:infoS`, `thm:jointbeta`, `thm:lan`, `thm:lanS`, `thm:mle`, `thm:nuislan`, `thm:onestep` | 1 |
| L7 | KLComparable | `KLComparable` (`Skeleton/Part1.lean`) | lem:kl-main(a), lem:tr-kl | on the concrete experiment: `CovData.toReal_klDiv_eq_klM` + library `KLComparison` | S | 9: `cor:field`, `cor:reml`, `cor:verify`, `prop:bvm`, `prop:reml`, `thm:bvm`, `thm:gdmle`, `thm:gdperiodic`, `thm:genmle` | 0 |
| L9 | infolimit identifications | named input of `P3_prop_infolimit_dichotomy`; `fisherInfo` vs the paper's `𝓘_∞` (`MLEJets/Part3Limits.lean`) | prop:infolimit, last sentence (Theorem 2 of Castruccio 2026) | import `Microergodic.thm_fisher_paper` (already proved there) | S | 1: `prop:infolimit` | 1 |
| L10 | TvSumBC link | `TvSumBC` (`MLEJets/KLMain.lean`), used by `cor_kl_int`, `kl_ID_c`, `P2NlKLTestVec` | lem:tv-sum(b),(c) | link to `tv_gridsum_a`, `cell_sum_ge'` (proved, abstract cells) | S | 5: `cor:kl-int`, `lem:gdkl`, `prop:kl-ID`, `prop:nlkl`, `prop:quident` | 0 |
| L11 | semiaug transfer | transfer of `lem_semiaug` (pointwise) to the skeleton's `Ellip`/`ScoreA` (`MLEJets/Partials19b.lean`) | lem:semiaug | plain link, no analysis | S | 1: `lem:semiaug` | 1 |
| P1V | P1VerifyInputs wiring | `P1VerifyInputs` (`Bridge/ComposePart1Verify.lean`) | pa-lem:verify (V1)-(V3), (N), (B) | wiring of `gd-lem:christ` (a), `lem:gdhs`(d), pa-eq:scores; analysis left is E9 | M | 12: `cor:field`, `cor:reml`, `cor:verify`, `pa-lem:verify`, `prop:bvm`, `prop:reml`, `thm:bvm`, `thm:gdlan`, `thm:gdmle`, `thm:gdperiodic`, `thm:genlan`, `thm:genmle` | 0 |

### (b) Mathlib gap

| Id | Input | Lean | Paper source | Note | Effort | Rows using it | F alone |
|---|---|---|---|---|---|---|---|
| B1 | McDiarmid | `McDiarmidTail` (`MLEJets/Part1Partials.lean`) | prop:gdconc | McDiarmid's bounded-differences inequality | M | 1: `prop:gdconc` | 1 |
| B2 | Efron-Stein | `EfronSteinSymm` (`AsymptoticStats/SymmetricIID.lean`) | prop:random(b) | Efron-Stein for symmetric functions of i.i.d. points | M | 1: `prop:random` | 0 |
| B3 | Hewitt-Savage | `HewittSavage` (`AsymptoticStats/SymmetricIID.lean`) | prop:random(d) | Hewitt-Savage 0-1 law | L | 1: `prop:random` | 0 |
| B4 | Wendland Thm 12.3 | `hWend` (`gdsigma`, `MLEJets/Christoffel.lean`), `HypMinEig` (`MLEJets/FarBrackets.lean`); `k_T ≤ Cn^{2β₀/d}` input of `quorders_mass_high` | lem:tr-sigma(d), lem:far-brackets(iii), prop:quorders | Wendland (2005) Thm 12.3: `λ_min(Σ_M) ≥ cϱ^{2β-d}` at separated points | L | 4: `cor:far`, `lem:far-brackets`, `lem:tr-sigma`, `prop:quorders` | 2 |
| B5 | Le Cam 1st lemma (lower tightness) | `P2HypLeCam1`, `P3HypLeCam1` (`Skeleton/Part2.lean`, `Part3.lean`) | thm:jointbeta, prop:nlbeta(c), thm:part2 | lower tightness of `Lₙ(0,η*)` under contiguity; library `AsymptoticStats/LeCamFirst.lean` has the other direction | M | 5: `cor:matern`, `prop:nlbeta`, `thm:grid`, `thm:jointbeta`, `thm:part2` | 0 |
| B6 | Le Cam 3rd lemma identification | third-lemma identification in `field_lk_iii_*` (`AsymptoticStats/FieldLikelihood.lean`) | thm:lk-field(iii) | library `AsymptoticStats/LeCamThird.lean` exists | M | 1: `thm:lk-field` | 0 |
| B7 | continuous version of field LLR | `FieldRegular` (`MLEJets/FieldArgmax.lean`) | thm:lk-field(iv) (version with continuous paths) | continuous modification of the field LLR in `η` | L | 5: `cor:field`, `thm:gdmle`, `thm:genmle`, `thm:jointmle`, `thm:lk-field` | 0 |

### (c) elementary

| Id | Input | Lean | Paper source | Note | Effort | Rows using it | F alone |
|---|---|---|---|---|---|---|---|
| E1 | fold transfer to EuclideanSpace | `P3PcFactsHyp` (`Bridge/ComposePart3Local.lean`), fold inputs of `christoffel_grid`, `P2SecondOrderInputs` (fold part), `GridHyp` constants for `g_h` in `far_sparse_unif` | lem:fold(1),(3) for `f_{θ,h}` | `lem:fold` is proved on `Fin d → ℝ` with the sup norm; transfer to `EuclideanSpace` | M | 22: `cor:adaptive`, `cor:closedform`, `cor:far`, `cor:matern`, `cor:onestepdle3`, `cor:onestepmatern`, `lem:christoffel`, `lem:far-sparse`, `lem:pc-facts`, `lem:pc-local`, `lem:pc-norm`, `prop:secondlimit`, `prop:secondorder`, `prop:uniform`, `thm:globalmle`, `thm:grid`, `thm:jointbeta`, `thm:lan`, `thm:lanS`, `thm:mle`, `thm:nuislan`, `thm:onestep` | 0 |
| E2 | periodic local masses | `LocalMass` (`GaussianLean/Fourier/Christoffel.lean`), `P3ChristDesign` (`Bridge/ComposePart3Local.lean`), local masses in `P2SecondOrderInputs` | gd-lem:christ case (b), lem:christoffel, lem:pc-facts(ii) | torus embedding of `B(ω,R)`, lattice sum bound | M | 22: `cor:adaptive`, `cor:closedform`, `cor:matern`, `cor:onestepdle3`, `cor:onestepmatern`, `gd-lem:christ`, `lem:christoffel`, `lem:pc-facts`, `lem:pc-local`, `lem:pc-norm`, `prop:qucommute`, `prop:secondlimit`, `prop:secondorder`, `prop:uniform`, `thm:globalmle`, `thm:grid`, `thm:jointbeta`, `thm:lan`, `thm:lanS`, `thm:mle`, `thm:nuislan`, `thm:onestep` | 1 |
| E3 | unfolded density bounds | `P3DensU` (`Bridge/ComposePart3Global.lean`), `P3PcUnifDens` (`Bridge/ComposePart3Uniform.lean`) | Assumptions A-B at `θ₀+Δ_hu` (lem:pc-symb, prop:uniform) | unfolded (B1)-(B2) along the local parametrization | S | 19: `cor:adaptive`, `cor:closedform`, `cor:matern`, `cor:onestepdle3`, `cor:onestepmatern`, `lem:pc-local`, `lem:pc-near`, `lem:pc-norm`, `lem:pc-nuis`, `lem:pc-symb`, `prop:uniform`, `thm:globalmle`, `thm:grid`, `thm:jointbeta`, `thm:lan`, `thm:lanS`, `thm:mle`, `thm:nuislan`, `thm:onestep` | 0 |
| E4 | differentiation under lattice sums | `P3PcSymbDiff` (`Bridge/ComposePart3Global.lean`), `P3PcUnifDiff` (`Bridge/ComposePart3Uniform.lean`) | proof of lem:pc-local / prop:uniform | differentiation under the lattice sum (`hasDerivAt_tsum`) | M | 19: `cor:adaptive`, `cor:closedform`, `cor:matern`, `cor:onestepdle3`, `cor:onestepmatern`, `lem:pc-local`, `lem:pc-near`, `lem:pc-norm`, `lem:pc-nuis`, `lem:pc-symb`, `prop:uniform`, `thm:globalmle`, `thm:grid`, `thm:jointbeta`, `thm:lan`, `thm:lanS`, `thm:mle`, `thm:nuislan`, `thm:onestep` | 0 |
| E5 | RatesHyp | `RatesHyp` (`MLEJets/Partials19c.lean`: `Σ` invertible, `RatesHyp.christ`: `gramDens ≤ christDens`) | gd-thm:bound(a),(c), gd-cor:rates; eq:christoffel lower half | linear independence of `e_t` in `L²(f)`; extremal property of the Christoffel function | M | 6: `gd-cor:intermediate`, `gd-cor:minimax`, `gd-cor:rates`, `gd-cor:universal`, `gd-thm:bound`, `thm:designs` | 2 |
| E6 | lattice cells / cover geometry | `HypLatticeCover` (`MLEJets/FarLattice.lean`); abstract lattice cells of `tv_gridsum_a`, `cell_sum_ge'`, `pc_lower_grid` | lem:far-lattice, lem:tv-sum(b),(c), lem:pc-lower | elementary geometry of cubes, bands, half-spaces | M | 9: `cor:far`, `cor:kl-int`, `lem:far-lattice`, `lem:gdkl`, `lem:pc-lower`, `lem:tv-sum`, `prop:kl-ID`, `prop:nlkl`, `prop:quident` | 2 |
| E7 | taper/closeness arithmetic residues | residues of `close_b_tv` (`|χ| ≤ 1`, explicit `C_G`, `ε² → 0` arithmetic) and `lem_quclose_c_dk_*` (arithmetic link to (a), `L²(f₀)` memberships, uniformity in `b`) | gd-lem:close, lem:quclose(c) | exponent arithmetic; `IsCTaper.decay` | S | 2: `gd-lem:close`, `lem:quclose` | 2 |
| E8 | separated subset T' | separation and fill-distance hypotheses of `GaussianLean.lpr`, `lpr_count` | gd-lem:lpr (choice of `T′ ⊂ T`) | maximal `h`-separated subset | M | 1: `gd-lem:lpr` | 1 |
| E9 | design-measure mass and integral orders | `μ_T(ℝ^d) ≤ n` for `christDens`, `eq:tr-noisyk` with noise, integral orders (`gdhs_d_*`); `P2NlNoiseInputs`; `I_{n,aa} ≤ C∫m_a²` in `HypNlOrdersInputs` | lem:gdhs(c),(d), lem:nlmass, prop:nlnoise, gd-lem:bessel(a),(c) | Bessel bound + radial integral orders | M | 23: `cor:field`, `cor:reml`, `cor:verify`, `lem:gdhs`, `pa-lem:verify`, `prop:bvm`, `prop:density`, `prop:densitycounter`, `prop:nlboundary`, `prop:nlkl`, `prop:nlnoise`, `prop:nlorders`, `prop:nlregular`, `prop:qucommute`, `prop:quorders`, `prop:reml`, `thm:bvm`, `thm:gdlan`, `thm:gdmle`, `thm:gdperiodic`, `thm:genlan`, `thm:genmle`, `thm:part2` | 2 |
| E10 | near-region envelopes | `P3EnvNear`, `P3RawNear`, `P3PcSymbNear` (`Bridge/ComposePart3Near.lean`) | lem:pc-near, app:unknown | bounded `Θ`, envelopes on bounded frequencies, pc-symb(b) as a derivative bound | S | 5: `cor:matern`, `lem:pc-near`, `thm:globalmle`, `thm:grid`, `thm:jointbeta` | 0 |
| E11 | P3PcKSpec | `P3PcKSpec` (`Bridge/ComposePart3Info.lean`) | lem:pc-K | `1+r_u ∈ [c,C]` ⇒ `cΣ₀ ≤ Σ_u ≤ CΣ₀` (library `covMat_posSemidef_of_foldSum_le`), after L6 | S | 7: `cor:matern`, `lem:pc-K`, `lem:pc-near`, `thm:globalmle`, `thm:grid`, `thm:jointbeta`, `thm:mle` | 0 |
| E12 | QuadleakDeltaRate | `QuadleakDeltaRate` (`MLEJets/Part1Partials.lean`) | lem:quadleak(II) | split the radial integral at `|ω| = 1/h` | S | 3: `cor:quad`, `lem:quadleak`, `prop:quad` | 0 |
| E13 | lk-verify truncated residues | tails/(N) in the truncated case of `FinRep.lk_verify_truncated(_cells)`, eigenvalue part of (F4) | thm:lk-verify (truncated case) | grid `m_γ` version of `trunc_weight_le` | M | 1: `thm:lk-verify` | 1 |
| E15 | far-U inputs | hypotheses of `far_U_a`…`far_U_d` (`Bridge/FarU.lean`): far bound for restricted/profile criteria, contiguity of contrast laws, growth of `κ/2 + log det Δ` (`hdadm` now derivable by `dAdm_Dpr_ev`) | thm:far-U, prop:qumle | contrast-law transport as in `DeriveP3Reml` | M | 3: `prop:qumle`, `prop:qureml`, `thm:far-U` | 0 |
| E16 | taper identification inputs | `LipAt` (`MLEJets/Partials19a.lean`), identification `E X_kX̄_l = Pkl` (eq:form, eq:far-real); design rate `h ≤ C n^{-1/d}𝓛^p`, (W4), `ε = hK` (`MLEJets/NlSparseRates.lean`) | lem:far-sparse, lem:nlsparse, cor:far | `lem:foldgen` on `∇g`; Gaussian covariance of tapered coefficients | M | 3: `cor:far`, `lem:far-sparse`, `lem:nlsparse` | 1 |
| E19 | SubmodelReg | `SubmodelReg` (`AsymptoticStats/VanTreesMinimax.lean`) | gd-cor:minimax | differentiation under the integral for the Gaussian submodel | M | 1: `gd-cor:minimax` | 0 |
| E20 | (d3) Lipschitz/expansion, field | `LkNuisLip`, `P3LkNuisLip`, `P3LkD3Exp` (`MLEJets/FieldArgmax.lean`) | thm:lk-main(d3), thm:lk-field(iv) | port of `lkNuisBdd_of_paperHyps` (Morrey within `H`) | M | 5: `cor:field`, `thm:gdmle`, `thm:genmle`, `thm:jointmle`, `thm:lk-field` | 0 |
| R | recheck: no open input named | none named in the row | gd-lem:taperc, lem:tv-close | row text lists no open input (tv-close: only the lemma's own hypotheses); recheck against the paper and reclassify | S | 2: `gd-lem:taperc`, `lem:tv-close` | 2 |

### (d) deep

| Id | Input | Lean | Paper source | Note | Effort | Rows using it | F alone |
|---|---|---|---|---|---|---|---|
| D1 | prop:density bundle | `hrep`, `hSchur`, `hlo`, `hhi`, `hv` of `P2_density_upper`; `hdisp` of `P2_density_lower`; cross entries of `P2_prop_density_c` (`MLEJets/Density.lean`) | prop:density(a),(b) incl. lem:pd-weights, lem:pd-gram, eq:pd-red, eq:pd-r, eq:pd-balls | the main Part 2 analysis | L | 1: `prop:density` | 0 |
| D2 | densitycounter inputs | named inputs of `P2_prop_densitycounter` (`MLEJets/Density.lean`) | prop:densitycounter | Bessel bound, eq:tr-noisyk on `D₁`, `J^ρ_{ττ} ≥ cN^d` | M | 1: `prop:densitycounter` | 0 |
| D3 | secondlimit Steps 1,2,4 | `P2SecondLimitSteps` (`MLEJets/Partials19c.lean`) | prop:secondlimit Steps 1, 2, 4 | `P_h → P_D` strongly, two-sided `|Π_h - c_D| ≤ C|ω|^{-1/4}`, `B_h → B_D` | L | 1: `prop:secondlimit` | 0 |
| D4 | secondorder kernels/inputs | `ScaledKernels` (`GaussianLean/Fourier/ChristoffelRate.lean`), `P2SecondOrderInputs` (`MLEJets/SecondOrder.lean`) | prop:secondorder | kernels for Lipschitz `D`; lem:trace, extremal property, `2J = c_D∫s²` | L | 2: `prop:secondlimit`, `prop:secondorder` | 0 |
| D5 | LowerStepInputs | `LowerStepInputs` (`MLEJets/Part1Lower.lean`) | gd-thm:lower Steps 1-3, prop:nlboundary | link `tv_sum_d`, `kappaU_ratio_ge`, `gram_op_asymp`, `close_b_tv` to the concrete construction | L | 4: `gd-cor:universal`, `gd-thm:lower`, `prop:nlboundary`, `thm:designs` | 1 |
| D6 | tv-sum(d) lower bounds (NlPb/QuPb/hpb) | `NlPbInputs`, `P2Design.HypNlOrdersInputs` (`MLEJets/NlOrders.lean`), `QuPbInputs` (`MLEJets/Part1Partials.lean`), `hpb` of `P2_prop_nlboundary_covAt` | eq:pb-lower (lem:tv-sum(d) for Constructions 2-4), prop:nlorders, prop:quorders | same link as D5 for other constructions | L | 10: `cor:verify`, `prop:nlbeta`, `prop:nlboundary`, `prop:nlorders`, `prop:nlregular`, `prop:quident`, `prop:qumle`, `prop:quorders`, `prop:qureml`, `thm:part2` | 0 |
| D7 | P3PcInfoInput | `P3PcInfoInput` (`Bridge/ComposePart3Info.lean`) | lem:pc-info (pc-facts upper bound, pc-lower lower bound, parameter choice) | needs the trace link `tr(Σ⁻¹Σ'Σ⁻¹Σ') = tr(ΠSΠS)` to the grid | L | 20: `cor:adaptive`, `cor:closedform`, `cor:matern`, `cor:onestepdle3`, `cor:onestepmatern`, `cor:verify`, `lem:pc-info`, `lem:pc-lower`, `lem:pc-norm`, `prop:uniform`, `thm:globalmle`, `thm:grid`, `thm:info`, `thm:infoS`, `thm:jointbeta`, `thm:lan`, `thm:lanS`, `thm:mle`, `thm:nuislan`, `thm:onestep` | 0 |
| D8 | P3PcKLower(From) | `P3PcKLower`, `P3PcKLowerFrom` (`Bridge/ComposePart3Info.lean`, `ComposePart3Near.lean`) | lem:pc-K (pc-lower for `s = r_u`) | reuse of `pc_lower_grid` once D7's link exists | M | 7: `cor:matern`, `lem:pc-K`, `lem:pc-near`, `thm:globalmle`, `thm:grid`, `thm:jointbeta`, `thm:mle` | 0 |
| D9 | Part 3 nuisance verification | `HypWhittleNuis`, `HypNuisVerif` (`Skeleton/Part3.lean`), `P3PcNuisBase` and finite (N) bounds (`Bridge/ComposePart3Global.lean`) | thm:nuislan(a), lem:pc-nuis, lem:pc-symb(c) | nuisance part of the Part 3 verification | L | 12: `cor:adaptive`, `cor:matern`, `cor:onestepdle3`, `cor:onestepmatern`, `lem:pc-norm`, `lem:pc-nuis`, `prop:uniform`, `thm:grid`, `thm:indep`, `thm:jointbeta`, `thm:nuislan`, `thm:onestep` | 0 |
| D10 | nugget verification | `HypNuggetInfo`, `HypNuggetLocal`, `HypNuggetVerif`, `HypNuggetGlobal` (`Skeleton/Part2.lean`) | sec:nuggetlan (thm:nugget, thm:part2(b)) | Part 3 verification with noise | L | 4: `cor:matern`, `thm:grid`, `thm:nugget`, `thm:part2` | 0 |
| D11 | measurement-error/grid far and near | `P2HypCorFarNoise`, `P2HypNlBetaNear`, `HypNlBetaInfo`, `HypNlBetaLocal` (`Skeleton/Part2.lean`), `P3HypCorFarGrid` (`Skeleton/Part3.lean`) | cor:far(a),(c), prop:nlbeta | far/near regions in `β` | L | 7: `cor:closedform`, `cor:matern`, `prop:nlbeta`, `thm:globalmle`, `thm:grid`, `thm:jointbeta`, `thm:part2` | 0 |
| D12 | nlkl inputs | `P2NlKLTestVec`, `P2NlKLSpec`, (ID2) orders (`MLEJets/NlKL.lean`) | prop:nlkl | test vectors of prop:nlorders, spectrum by ass:nlglobal | M | 2: `prop:nlkl`, `prop:nlregular` | 0 |
| D13 | gammaS inputs | `GammaSInputs`, `GammaSDecouple` (`MLEJets/Partials19b.lean`) | thm:gammaS(a),(b), ex:matern | change of variables, domination, linear independence | M | 2: `cor:boundsS`, `thm:gammaS` | 1 |
| D14 | gdpattern limits | named inputs of `prop_gdpattern` (`MLEJets/Part1Lower.lean`) | prop:gdpattern | rescaled limits of `G_h`, compression bound | M | 2: `prop:gdpattern`, `thm:gdperiodic` | 1 |
| D15 | quadrature (Thm 3, quadleak II, quadcoup) | `QuadleakIILower` (`MLEJets/Part1Partials.lean`), size bounds of `AsymptoticStats.quadcoup`, Theorem 3 of Castruccio (2026) continuous-path, quad-eq:DN | lem:quadleak(II), lem:quadcoup, prop:quad | the quadrature part | L | 4: `cor:quad`, `lem:quadcoup`, `lem:quadleak`, `prop:quad` | 1 |
| D16 | nuisbias inputs | `hChr` and the (c2) bounds of `P3_prop_nuisbias_b/_c` (`MLEJets/Part3Limits.lean`) | prop:nuisbias | Christoffel function near `c_D` off a small set | M | 1: `prop:nuisbias` | 1 |
| D18 | Feldman-Hajek HS condition | `hFH` (`M.Ellip → M.ScoreA → M.Equiv H`), `hequiv` (`AsymptoticStats.FieldEquiv`) | thm:lk-field (equivalence of field laws) | Hilbert-Schmidt condition for library `p3FieldEquiv_of_isHilbertSchmidt` (Feldman-Hajek is in `GaussianLean/FeldmanHajek`) | M | 8: `cor:field`, `thm:gdlan`, `thm:gdmle`, `thm:genlan`, `thm:genmle`, `thm:indep`, `thm:jointmle`, `thm:lk-field` | 0 |


## Rows and their inputs

| Row | Inputs (W = wiring of proved results into this row, G = part of the statement not formalized) |
|---|---|
| `thm:designs` | D5, E5, G, W |
| `thm:genlan` | D18, E9, L1, L2, L3, P1V |
| `thm:genmle` | B7, D18, E20, E9, L1, L2, L3, L7, P1V |
| `cor:reml` | E9, G, L1, L2, L7, P1V |
| `thm:bvm` | E9, G, L1, L2, L7, P1V |
| `cor:verify` | D6, D7, E9, G, L1, L2, L5, L6, L7, P1V, W |
| `thm:part2` | B5, D10, D11, D6, E9, G, L4 |
| `prop:density` | D1, E9, G |
| `prop:densitycounter` | D2, E9, G |
| `thm:grid` | B5, D10, D11, D7, D8, D9, E1, E10, E11, E2, E3, E4, G, L4, L5, L6 |
| `cor:quad` | D15, E12, G, W |
| `cor:closedform` | D11, D7, E1, E2, E3, E4, L5, L6, W |
| `cor:matern` | B5, D10, D11, D7, D8, D9, E1, E10, E11, E2, E3, E4, G, L4, L5, L6, W |
| `gd-lem:christ` | E2 |
| `lem:christoffel` | E1, E2 |
| `lem:nlmass` | W |
| `lem:gdhs` | E9 |
| `lem:tr-sigma` | B4 |
| `gd-lem:taperc` | R |
| `lem:tv-sum` | E6 |
| `gd-lem:lpr` | E8 |
| `gd-lem:close` | E7 |
| `lem:tv-close` | R |
| `lem:quclose` | E7 |
| `cor:kl-int` | E6, L10 |
| `prop:kl-ID` | E6, L10 |
| `thm:lk-field` | B6, B7, D18, E20, L3 |
| `thm:lk-verify` | E13 |
| `lem:far-lattice` | E6 |
| `lem:far-contrast` | W |
| `lem:far-brackets` | B4 |
| `lem:far-sparse` | E1, E16 |
| `lem:nlsparse` | E16 |
| `cor:far` | B4, E1, E16, E6, W |
| `thm:far-U` | E15, L1 |
| `gd-thm:bound` | E5 |
| `gd-cor:rates` | E5 |
| `gd-cor:minimax` | E19, E5, W |
| `gd-thm:lower` | D5 |
| `gd-cor:universal` | D5, E5, W |
| `gd-cor:intermediate` | E5, W |
| `pa-lem:verify` | E9, G, L2, P1V |
| `thm:gdlan` | D18, E9, G, L1, L2, L3, P1V |
| `thm:gdmle` | B7, D18, E20, E9, L1, L2, L3, L7, P1V |
| `lem:gdkl` | E6, L10, W |
| `thm:gdperiodic` | D14, E9, G, L1, L2, L7, P1V |
| `prop:gdpattern` | D14 |
| `prop:gdconc` | B1 |
| `prop:random` | B2, B3, G |
| `prop:quorders` | B4, D6, E9 |
| `lem:quadleak` | D15, E12 |
| `lem:quadcoup` | D15 |
| `prop:quad` | D15, E12, G |
| `prop:quident` | D6, E6, L10, W |
| `prop:qumle` | D6, E15, W |
| `prop:qureml` | D6, E15, L1, W |
| `prop:qucommute` | E2, E9, W |
| `cor:field` | B7, D18, E20, E9, L2, L7, P1V |
| `thm:nugget` | D10, L4 |
| `prop:nlnoise` | E9 |
| `prop:nlorders` | D6, E9 |
| `prop:nlboundary` | D5, D6, E9 |
| `prop:nlkl` | D12, E6, E9, L10 |
| `prop:nlregular` | D12, D6, E9, G |
| `prop:secondorder` | D4, E1, E2 |
| `prop:secondlimit` | D3, D4, E1, E2 |
| `prop:nlbeta` | B5, D11, D6, L4 |
| `prop:reml` | E9, L1, L2, L7, P1V |
| `prop:bvm` | E9, L1, L2, L7, P1V |
| `lem:semiaug` | L11 |
| `thm:info` | D7, L5, L6 |
| `thm:lan` | D7, E1, E2, E3, E4, L5, L6 |
| `thm:mle` | D7, D8, E1, E11, E2, E3, E4, L5, L6 |
| `lem:pc-env` | L6 |
| `lem:pc-facts` | E1, E2, L6 |
| `lem:pc-symb` | E3, E4, G, L6 |
| `lem:pc-lower` | D7, E6, L6 |
| `lem:pc-K` | D8, E11, L5, L6 |
| `lem:pc-local` | E1, E2, E3, E4, L5, L6 |
| `lem:pc-info` | D7, L5, L6 |
| `thm:infoS` | D7, L5, L6 |
| `thm:lanS` | D7, E1, E2, E3, E4, L5, L6 |
| `thm:gammaS` | D13 |
| `cor:boundsS` | D13, W |
| `prop:infolimit` | L9 |
| `thm:nuislan` | D7, D9, E1, E2, E3, E4, L5, L6 |
| `thm:indep` | D18, D9, G, L3, L5 |
| `cor:adaptive` | D7, D9, E1, E2, E3, E4, L5, L6, W |
| `prop:nuisbias` | D16 |
| `lem:pc-nuis` | D9, E3, E4, L5, L6 |
| `lem:pc-norm` | D7, D9, E1, E2, E3, E4, L5, L6, W |
| `thm:jointmle` | B7, D18, E20, L3, L5 |
| `thm:globalmle` | D11, D7, D8, E1, E10, E11, E2, E3, E4, L5, L6 |
| `thm:jointbeta` | B5, D11, D7, D8, D9, E1, E10, E11, E2, E3, E4, L5, L6 |
| `lem:pc-near` | D8, E10, E11, E3, E4, L5, L6 |
| `thm:onestep` | D7, D9, E1, E2, E3, E4, L5, L6 |
| `prop:uniform` | D7, D9, E1, E2, E3, E4, L5, L6 |
| `cor:onestepmatern` | D7, D9, E1, E2, E3, E4, L5, L6, W |
| `cor:onestepdle3` | D7, D9, E1, E2, E3, E4, L5, L6, W |


## Greedy order (rows to F per unit of effort)

Each step discharges the remaining inputs of the cheapest set that completes the most rows per unit of effort (S = 1, M = 2,
L = 4); "Rows to F" are the rows completed at that step.

| Step | Discharge | Cost | Rows to F | Cumulative cost / rows |
|---|---|---|---|---|
| 1 | R | 1 | 2: `gd-lem:taperc`, `lem:tv-close` | 1 / 2 |
| 2 | E7 | 1 | 2: `gd-lem:close`, `lem:quclose` | 2 / 4 |
| 3 | E6, L10 | 3 | 4: `cor:kl-int`, `lem:far-lattice`, `lem:tv-sum`, `prop:kl-ID` | 5 / 8 |
| 4 | W(lem:nlmass) | 1 | 1: `lem:nlmass` | 6 / 9 |
| 5 | W(lem:far-contrast) | 1 | 1: `lem:far-contrast` | 7 / 10 |
| 6 | W(lem:gdkl) | 1 | 1: `lem:gdkl` | 8 / 11 |
| 7 | L11 | 1 | 1: `lem:semiaug` | 9 / 12 |
| 8 | L9 | 1 | 1: `prop:infolimit` | 10 / 13 |
| 9 | E9 | 2 | 2: `lem:gdhs`, `prop:nlnoise` | 12 / 15 |
| 10 | E5 | 2 | 2: `gd-cor:rates`, `gd-thm:bound` | 14 / 17 |
| 11 | W(gd-cor:intermediate) | 1 | 1: `gd-cor:intermediate` | 15 / 18 |
| 12 | D7, D9, E1, E2, E3, E4, L5, L6, W(cor:adaptive) | 22 | 16: `cor:adaptive`, `gd-lem:christ`, `lem:christoffel`, `lem:pc-env`, `lem:pc-facts`, `lem:pc-info`, `lem:pc-local`, `lem:pc-lower`, `lem:pc-nuis`, `prop:uniform`, `thm:info`, `thm:infoS`, `thm:lan`, `thm:lanS`, `thm:nuislan`, `thm:onestep` | 37 / 34 |
| 13 | W(prop:qucommute) | 1 | 1: `prop:qucommute` | 38 / 35 |
| 14 | W(lem:pc-norm) | 1 | 1: `lem:pc-norm` | 39 / 36 |
| 15 | W(cor:onestepmatern) | 1 | 1: `cor:onestepmatern` | 40 / 37 |
| 16 | W(cor:onestepdle3) | 1 | 1: `cor:onestepdle3` | 41 / 38 |
| 17 | E16 | 2 | 2: `lem:far-sparse`, `lem:nlsparse` | 43 / 40 |
| 18 | D8, E10, E11 | 4 | 3: `lem:pc-K`, `lem:pc-near`, `thm:mle` | 47 / 43 |
| 19 | D13, W(cor:boundsS) | 3 | 2: `cor:boundsS`, `thm:gammaS` | 50 / 45 |
| 20 | B4, W(cor:far) | 5 | 3: `cor:far`, `lem:far-brackets`, `lem:tr-sigma` | 55 / 48 |
| 21 | D6, W(prop:quident) | 5 | 3: `prop:nlorders`, `prop:quident`, `prop:quorders` | 60 / 51 |
| 22 | D5, W(gd-cor:universal) | 5 | 3: `gd-cor:universal`, `gd-thm:lower`, `prop:nlboundary` | 65 / 54 |
| 23 | E8 | 2 | 1: `gd-lem:lpr` | 67 / 55 |
| 24 | E13 | 2 | 1: `thm:lk-verify` | 69 / 56 |
| 25 | D14 | 2 | 1: `prop:gdpattern` | 71 / 57 |
| 26 | B1 | 2 | 1: `prop:gdconc` | 73 / 58 |
| 27 | D12 | 2 | 1: `prop:nlkl` | 75 / 59 |
| 28 | G(prop:nlregular) | 2 | 1: `prop:nlregular` | 77 / 60 |
| 29 | G(lem:pc-symb) | 2 | 1: `lem:pc-symb` | 79 / 61 |
| 30 | D16 | 2 | 1: `prop:nuisbias` | 81 / 62 |
| 31 | D15, E12, G(prop:quad) | 7 | 3: `lem:quadcoup`, `lem:quadleak`, `prop:quad` | 88 / 65 |
| 32 | B7, D18, E20, L1, L2, L3, L7, P1V | 17 | 7: `cor:field`, `prop:bvm`, `prop:reml`, `thm:gdmle`, `thm:genlan`, `thm:genmle`, `thm:jointmle` | 105 / 72 |
| 33 | E15, W(prop:qumle) | 3 | 2: `prop:qumle`, `thm:far-U` | 108 / 74 |
| 34 | W(prop:qureml) | 1 | 1: `prop:qureml` | 109 / 75 |
| 35 | G(cor:reml) | 2 | 1: `cor:reml` | 111 / 76 |
| 36 | G(thm:bvm) | 2 | 1: `thm:bvm` | 113 / 77 |
| 37 | B6 | 2 | 1: `thm:lk-field` | 115 / 78 |
| 38 | G(pa-lem:verify) | 2 | 1: `pa-lem:verify` | 117 / 79 |
| 39 | G(thm:gdlan) | 2 | 1: `thm:gdlan` | 119 / 80 |
| 40 | G(thm:gdperiodic) | 2 | 1: `thm:gdperiodic` | 121 / 81 |
| 41 | G(thm:indep) | 2 | 1: `thm:indep` | 123 / 82 |
| 42 | D11, W(cor:closedform) | 5 | 2: `cor:closedform`, `thm:globalmle` | 128 / 84 |
| 43 | B5 | 2 | 1: `thm:jointbeta` | 130 / 85 |
| 44 | L4 | 2 | 1: `prop:nlbeta` | 132 / 86 |
| 45 | G(thm:designs), W(thm:designs) | 3 | 1: `thm:designs` | 135 / 87 |
| 46 | G(cor:verify), W(cor:verify) | 3 | 1: `cor:verify` | 138 / 88 |
| 47 | G(cor:quad), W(cor:quad) | 3 | 1: `cor:quad` | 141 / 89 |
| 48 | E19, W(gd-cor:minimax) | 3 | 1: `gd-cor:minimax` | 144 / 90 |
| 49 | D10, G(thm:part2) | 6 | 2: `thm:nugget`, `thm:part2` | 150 / 92 |
| 50 | G(thm:grid) | 2 | 1: `thm:grid` | 152 / 93 |
| 51 | G(cor:matern), W(cor:matern) | 3 | 1: `cor:matern` | 155 / 94 |
| 52 | D2, G(prop:densitycounter) | 4 | 1: `prop:densitycounter` | 159 / 95 |
| 53 | D4 | 4 | 1: `prop:secondorder` | 163 / 96 |
| 54 | D3 | 4 | 1: `prop:secondlimit` | 167 / 97 |
| 55 | D1, G(prop:density) | 6 | 1: `prop:density` | 173 / 98 |
| 56 | B2, B3, G(prop:random) | 8 | 1: `prop:random` | 181 / 99 |

## Proposed rounds (23 onward)

1. **23a, quick wins (cost ≈ 10, up to 13 rows).** Recheck `gd-lem:taperc`, `lem:tv-close` against the paper (no input named;
   reclassify F or name the gap); E7 (close/quclose arithmetic) → `gd-lem:close`, `lem:quclose`; E6 lattice geometry + L10
   (`TvSumBC` from `tv_gridsum_a`, `cell_sum_ge'`) → `lem:tv-sum`, `lem:far-lattice`, `cor:kl-int`, `prop:kl-ID`; wirings W of
   `lem:nlmass`, `lem:far-contrast`, `lem:gdkl`; L11 → `lem:semiaug`; L9 (import `Microergodic.thm_fisher_paper`) →
   `prop:infolimit`.
2. **23b (cost ≈ 5, 5 rows).** E9 (Bessel mass, integral orders) → `lem:gdhs`, `prop:nlnoise`; E5 (`RatesHyp`) →
   `gd-thm:bound`, `gd-cor:rates`, then W → `gd-cor:intermediate`.
3. **24-26, Part 3 block (cost ≈ 22, 16 rows; then 7 more).** 24a: L5 (Part 3 analogue of `ConcreteLinks`) and L6 (a concrete
   `P3Grid` from `f_{θ,h}`: `J_h`, `s_a`, folded symbols); 24b: E1 (fold transfer to `EuclideanSpace`), E2 (periodic local
   masses), E3, E4; 25: D7 (`P3PcInfoInput`: trace link + pc-facts upper / pc-lower lower bound); 26: D9 (nuisance
   verification). Completes `thm:info`, `thm:infoS`, `thm:lan`, `thm:lanS`, `thm:nuislan`, `thm:onestep`, `prop:uniform`,
   `cor:adaptive`, all `lem:pc-*` but `pc-K`, `pc-near`, `pc-symb`, and `gd-lem:christ`, `lem:christoffel`; then W for
   `lem:pc-norm`, `cor:onestepmatern`, `cor:onestepdle3`, and D8 + E10 + E11 → `lem:pc-K`, `lem:pc-near`, `thm:mle`.
4. **27 (cost ≈ 10, 7 rows).** E16 → `lem:far-sparse`, `lem:nlsparse`; D13 → `thm:gammaS`, `cor:boundsS`; B4 (Wendland) →
   `lem:tr-sigma`, `lem:far-brackets`, `cor:far`.
5. **28-29, tv-sum(d) lower bounds (cost ≈ 10, 6 rows).** D6 then D5: one link of `tv_sum_d`, `kappaU_ratio_ge`,
   `gram_op_asymp`, `close_b_tv` to the concrete constructions, reused for Constructions 1-4 → `prop:nlorders`, `prop:quorders`,
   `prop:quident`, `gd-thm:lower`, `prop:nlboundary`, `gd-cor:universal`.
6. **Singles (cost 2 each):** E8 `gd-lem:lpr`, E13 `thm:lk-verify`, D14 `prop:gdpattern`, B1 McDiarmid `prop:gdconc`, D12
   `prop:nlkl`, D16 `prop:nuisbias`.
7. **Part 1 block (cost ≈ 17, 7 rows):** L1, L2, P1V, L7, L3, D18, E20, B7 → `thm:genlan`, `thm:genmle`, `thm:gdmle`,
   `prop:reml`, `prop:bvm`, `cor:field`, `thm:jointmle`; then E15 → `thm:far-U`, `prop:qumle`, `prop:qureml`.
8. **Last:** the G items (unformalized parts), the measurement-error/grid far-near block D11 (with B5), the nugget block D10, the
   quadrature block D15, and the deep Part 2 analysis D1-D4 (`prop:density`, `prop:densitycounter`, `prop:secondorder`,
   `prop:secondlimit`), B2/B3 (`prop:random`).

Following this order, about 34 rows reach F at cost ≈ 37 (steps 1-12 of the greedy table) and 62 rows at cost ≈ 81.

## Status after round 30

- 30a: `GridHyp` (hypotheses (i), (iii), (iv) of `sec:taper`) now quantifies over `0 < h ≤ 1` (all consumers adapted; with `2β > d` the old all-`h` form was unsatisfiable). Discharged in `P3_thm_info_AB`: `GridHyp F_h` (`gridHyp_foldE`), `|s_a| ≤ Km_{γ_a}` and `∇s_a` (`foldSym_bounds`, quotient rule, from (B2) for `∂_af` at `θ₀`), the atom `AssAB`.
- Left for `thm:info`/`thm:infoS`: build the grid data `G` from `P3FoldModelAB` (so `G.h`, `G.f`, `G.g`, `G.γ`, `G.s`, `G.gω` are definitional), define `M.Δ` as `diag(J_h)^{-1/2}` (removes `hΔ`), `c_D = |D|/(2π)^d` (`hcD`), `0 ≤ G.A`.
- 30b: `thm:info`/`thm:infoS` closed as `P3_thm_info_AB_closed` (`MLEJets/Bridge/P3InfoABClosed.lean`, claimed F?): grid data built from the model (`P3FoldModelAB.gridData`), `Δ_h = diag(J_h)^{-1/2}` (`withJNorm`), `c_D = |D̄|/(2π)^d`; first part of Assumption C stated on the model.
- 30b, FinRep fix step 0 done: library `GaussianLean/Matrices/L2CosSin.lean` (cos/sin representation of `specCov`, no evenness needed) and `MLEJets/Bridge/P3L2RepFold.lean`: `P3FoldCov.l2Rep` / `P3FoldModelAB.l2Rep` (orthonormal), `l2Rep_whitens` (`WhitensCov` with `Sig n (toLp u) η`), `l2Rep_chrW_le` (Christoffel reduced to: `∫_{C_h}F₀|p_a|² ≤ 1 ⇒ F₀(ω)|p_a(ω)|² ≤ κ`). `W` is a parameter (any `WWᵀ = Σₙ(0)`, `IsUnit det`); `Dr`, `D2r`, `M`, `ρ` are parameters.
- Next (step 0 finish): apply `christoffel_grid_weight_periodic` (family `F h = foldE h f_{θ₀}`; `GridGrad`, ratio bound from `gridHyp_foldE`) to `l2Rep_chrW_le`: convert `∑ₛaₛe^{i⟨x_s,·⟩}` to `trigPoly T a'` (`T` = image of the injective design) and `∫_{C_h}F₀|p|²` to `gridNorm` (`ofReal_integral_eq_lintegral_ofReal`); existence of `W` from `C.pd` (`PosDef` square root). Then steps 1-3 of the round-29 plan.
- 30c: **step 0 closed**: `P3FoldModelAB.l2Rep_chrW_bounded` (`MLEJets/Bridge/P3L2RepChrist.lean`): one `C₀` with `Π_n(x,x) ≤ C₀` for all `n`, `x`, every factor `W` (`WWᵀ = Σₙ(0)`), from the model, a bounded design domain (`h m_s ∈ D`, `|D̄| > 0`) and (B) `ω`-gradient at `θ₀` (via `pc_facts_ii_foldE`); a factor exists (`sqrtW`, `exists_factor_of_posDef`), `l2RepStd` uses it. **Step 1 done** (`MLEJets/Bridge/L2LkVerify.lean`): `L2Rep.SpecOn`, `HF2`-`HF5`, `Ept`, `HE`, `LocalM` (`LocalM = HF2 ∧ HF4 ∧ HE`; (F3) is unconditional, `L2Rep.hF3`), `L2Rep.lk_verify_bounded` (extra side inputs: `r`, `dr` a.e.-measurable, `ρ` measurable, `(Δm)²Π` integrable; (V1) is `Π ≤ C₀` + `ν{ρ≤A} ≤ C_vA^d`).
- 30d: **step 2 done**. `MLEJets/Bridge/L2ConditionsA.lean`: `L2Rep.conditions_a_of_hyps` (same conclusion as the FinRep version) from `LocalM` and the new side conditions `L2Rep.Reg` (measurable `r_{u,η₀}`, `∂ₐr_{0,η₀}`; for large `n`, `Mₐ` bounded with `Mₐ²Π`, `Mₐ⁴Π` integrable); the `u`-derivative `L2Rep.hasFDerivAt_Eη_apply` (entrywise, derivative `∫φᵢφₗ ∂_u r dν`, from `Ept` on a neighbourhood, measurable `Dr`, bounded `Mₐ`). `MLEJets/Bridge/L2ConditionsC.lean`: `L2Rep.conditions_c_of_hyps` from `L2Rep.HypCM w C₀ d η = LocalM ∧ Reg ∧ RegC η ∧ HF5 ∧ HW w ∧ HSpec η ∧ HN1seg w η` (`HW`: `∫_{ρ>A} w(ρ)² dν ≤ τ(A) → 0`, reference measure `ν`; `RegC`: measurable `ρ`, `r_{0,η}`, `∂ₐr_{0,η}`). Library `GaussianLean/Matrices/L2CompressionLin.lean` (linearity of `l2Mat`, `Π ∈ L¹`, `|tr(A·l2Mat g)| ≤ ‖A‖∫|g|Π`, `hasFDerivAt_l2Mat_apply`).
- 30d: **step 3a done** (`MLEJets/Bridge/RepMatConcl.lean`): `RepMatConcl E D Eη B H` (symmetry, (H1)-(H3), `‖Dₐ‖ → 0`, and for `η ∈ H` the three (c) trace limits, spectrum of `I+E_{0,η}` in `[c,C]`, `tr(E_{0,η}²) ≤ C_E`), proved by `FinRep.repMatConcl` (`LocalM`, `HypCM` on `H`) and `L2Rep.repMatConcl` (`LocalM`, `Reg`, `HypCM` on `H`). Second-derivative matrices (`B₂`, for `DeriveScoreHS`) are not in the record.
- Left for step 3b: restate the entry lemma of each consumer file (round-29 plan, step 3, items 1-5) to take `RepMatConcl` plus the whitening equation (item 5 also needs `∂ₐ∂_bEη`: add an `L2Rep` second-derivative lemma, same pattern as `hasFDerivAt_Eη_apply` with `D2r`).
- Left for step 3c: instantiate with `l2RepStd`: `Dr`, `D2r` from `hasFDerivAt` of `F_u/F_0` in `u`, `M_a = C_*Δ_aa m_a`, `ρ(ω,ε) = |ω|`, `ν{|ω| ≤ A} ≤ 2(2A)^d`; discharge `Reg` (bounded `Mₐ` from `Δ_aa sup m_a → 0`; `Mₐ⁴Π` from `Π ≤ C₀` and `ν` finite), `RegC`, `HF5` (`hF5_of_chrW`), `HW` for `w' = (1+|ω|)^{-γ'}` on `C_h` (`2γ' > d`), `HN1seg` pointwise in `ω`, `HSpec`.
- 30e: **step 3c, `LocalM` part done** (`MLEJets/Bridge/P3L2RepLocal.lean`): `L2Rep.localM_of_bounds` ((V2) at `η₀`, (V3), measurability only at `η₀`); `P3FoldModelAB.l2RepEnv` (`l2RepStd` with `M_a = C_*Δ_aa m_{γ_a}(ω)`, `ρ = |ω|_∞`) and `l2RepEnv_localM`: `LocalM` from the Christoffel bound (`l2RepStd_chrW_bounded`) and `GridEnvSys` (e2), (e3b); input `L2PcLocalSymb` ((V2) pointwise on `C_h × Fin 2`: balls in `𝒰ₙ`, `C²` in `u` with the `C_bΔm` bounds, `∂ₐr` a.e.-measurable).
- Left for 3c: define `Dr`, `D2r` concretely and discharge `L2PcLocalSymb` pointwise (the proof of `pcSymbOn_of_fold`/`p3PcSymbDiff_ofFold` with `node n j` replaced by `ω`: `fold_ratio_bounds`, `fold_value_div_le`, `hasFDerivAt_foldSum_loc_f/_d`; needs `ptS n u η₀ = p3Loc θ₀ Δₙ u`); then `Reg` (`Mₐ ≤ C_*Δ_aa`, `Mₐ²Π`, `Mₐ⁴Π` integrable as in `l2RepEnv_localM`), `RegC`, `HF5` (`hF5_of_chrW`, `ν{|ω|_∞ ≤ A} ≤ 2(2A)^d`), `HW`, `HN1seg`, `HSpec`.
- Left for 3b (not started): consumers use `P3PaperHyp0` fields directly in ~15 files (`h0.loc`, `h0.rep`, `h0.whitens`, `h0.deriv`, `h0.η₀_eq`: `ComposeLikThm`, `ComposeP3`, `ComposeField`, `ComposePart3Uniform`, `ConcreteLinks`, `ConcreteMean`, `ConditionsInputs*`, `KLComparableLink`, `FarU`); a `P3PaperHyp0L2` must supply each of these, so restate `lanCond_of_rep`/`hcond_of_p3RepMatches` and the `conditions_*` call sites over `RepMatConcl` first.

## Status after round 31

- 31a: **step 3c, (V2) and side conditions** (`MLEJets/Bridge/P3L2RepSymb.lean`): concrete `DrC`, `D2rC` (`Δ_aa(∂_af)_h/(f_{θ₀})_h`, `Δ_aaΔ_bb(∂_a∂_bf)_h/(f_{θ₀})_h` at `ptS`); `l2PcLocalSymb_of_assB`: `L2PcLocalSymb` on `𝒰ₙ = {u : (ϑ₀+Δₙu,η₀) ∈ Θ'}` with `C_b = max(A·C₁/c') 0`, from Ass. A–B plus the `C²` clause `AssBC2` (`P3AssBDiff` in coordinates; a paper hypothesis of Ass. B, not a field of `P3FoldModelAB`); balls in `𝒰ₙ` from `Θ'` open and `Δₙ → 0` (read off (e3b) at `ω = 0`). `l2RepEnvC_localM` (`LocalM`, no symbol input), `l2RepEnvC_reg` (`Reg`), `l2RepEnvC_regC` (`RegC η`, any `η`), `l2RepEnvC_hF5` (`HF5` via `hF5_of_chrW`, `νₙ{|ω|_∞ ≤ A} ≤ 2(2A)^d`, `l2RepEnvC_vol`).
- Left for 3c: `HW` for `w' = (1+t)^{-γ'}` (`2γ' > d`; `τ(A) = 2∫_{|ω|_∞>A}(1+|ω|_∞)^{-2γ'}`, `integrable_one_add_norm` + dominated convergence); `HSpec η` and `HN1seg w' η` need the nuisance derivative of `f_{ϑ₀,η}` along `[η₀,η]` (not in `P3FoldModelAB`: add Assumption (N) as a model hypothesis, with `[η₀,η] × {ϑ₀} ⊆ Θ'` so `ptS n 0 η' = (ϑ₀,η')`), and `HSpec` from `fold_ratio_bounds` (`1 + r_{0,η} ∈ [c/C₁, C₁/c]`, `eigen_of_range`); then `L2Rep.repMatConcl` for `l2RepEnv DrC D2rC Δ γ C_s`.
- 31b: **step 3c finished, step 4 done** (`MLEJets/Bridge/P3L2RepNuis.lean`, library `GaussianLean/Elementary/TailOneAddNorm.lean`): representation `l2RepN C_s` = `l2RepEnv DrC D2rC Δ γ C_s` with radius `ρ = dist(ω,Λ_h^*)` (`= |ω|_∞` on `C_h`, so `w'(ρ) = m_{γ'}` everywhere, needed because `HN1seg` is pointwise in `x`; matrices unchanged). `l2RepN_hW` (`τ(A) = 2∫_{|ω|_∞>A}(1+|ω|_∞)^{-2γ'}`, `tendsto_integral_tail_one_add_norm`), `l2RepN_hSpec` (every `η`, `[c'/C₁, C₁/c']`), `l2RepN_hN1seg` from `P3AssN` (Assumption (H)(i) at `ϑ₀`, bounds multiplied out by `f`, Euclidean weights; open convex `H' ∋ η₀`, `{ϑ₀}×H' ⊆ Θ'`), `C_s ≥ C_NC₁/c'`; `l2RepN_localM` (only `sup_{ρ≤A}Mₐ → 0` re-proved), `l2RepN_hF5` (`ρ = |ω|_∞` a.e.).
- Step 4: `P3FoldModelAB.repMatConcl_of_paper`: `RepMatConcl` for the matrices of `l2RepEnv DrC D2rC Δ γ 1` on `H'` from Ass. A–B + `AssBC2`, grid design (`hgrid`, `hDd0`), (A3') (`hfω`, `hfω'`), `GridEnvSys` (`hES`) and `P3AssN`; no `FinRep`, no `P3FoldSample`.
- Remaining: **step 3b**, restating the consumers (`P3_thm_{lan,nuislan,mle,grid_b,grid_d}_paper_*`, which consume `P3PaperHyp0`/FinRep) on `RepMatConcl` via `repMatConcl_of_paper`; check that `GridEnvSys` is discharged where those theorems use it.
- 31c: **step 3b, entry lemmas** (`MLEJets/Bridge/RepMatEntry.lean`): `lanCond_of_rep_rm` / `nuisConds_of_rep_rm` give the conclusions of `lanCond_of_rep_gen` / `nuisConds_of_rep_gen` from `RepMatConcl` + the whitening equations (`V⁻¹Σ(u)V⁻ᵀ = I+E(u)`, `V⁻¹Σ(0,η)V⁻ᵀ = I+E_{0,η}`, eventually `V⁻¹Σ'V⁻ᵀ = D`, `= B(η)`); the `W`-invariant limit is re-proved from (c1), the spectrum and `tr E² ≤ C_E` (`tendsto_hs2_inv_mul_sub`). `P3PaperHyp0L2`, `P3PaperHypNuisL2` (FinRep-free), `p3GaussCond0_of_repMat`, `p3GaussianNearEigen_of_repMat`, `p3LkMain_c_of_repMat`, `P3_thm_lan_paper_L2`, `P3_thm_nuislan_paper_L2`.
- Left: (i) `P3GridLocalLink` (the reading of the skeleton atoms `bessel`, `envL2/L4/Sup`, `envE`, `lowFreq`, `baseB` behind `HypPcLocal`) is FinRep-based and carries `P3FoldSample` through `mu_le`: an `L2Rep` link is needed before any `*_local_grid` row is FinRep-free; (ii) the link `HypC η → P3PaperHypNuisL2 η` (L² analogue of `hcond_of_p3RepMatches`); (iii) concrete composition: `P3IsCovAt` for the model of `P3FoldModelAB` with `V = sqrtW`, `rep` from `l2Rep_whitens`, `repD`/`repB` (derivative consistency for `L2Rep`, from `hasFDerivAt_Eη_apply`); (iv) `GridEnvSys` is a named input of `repMatConcl_of_paper` and is proved nowhere in the library (only consumed).

## Status after round 32

- 32a: **left (i) discharged for `HypPcLocal`** (`MLEJets/Bridge/P3L2LocalAtoms.lean`, `MLEJets/Bridge/P3L2LocalPaper.lean`): `P3Atoms.withL2Local` reads the local atoms (`sigD` = `‖Π∂ₐRΠ‖`, `bessel`, `envL2/L4` = `∫M²Π dν`, `∫M⁴Π dν`, `envSup` = `sup_{ρ≤A}M⁺`, `lowFreq` = (F5) at `n`, `envE` = `Ept`, `baseB η` = an `L2Rep` at `(ϑ₀,η)` whitening `Σ(·,η)` with `LocalM`) on an `L2Rep`; `P3CovData.l2Local_of_localM`, `hypPcLocal_l2` (general); `P3FoldModelAB.pcLocal_paper`, `hypPcLocal_paper`: `HypPcLocal` for `M.toFoldCov.toCovData` with atoms on `M.l2RepN (max C_b 1)`, `W = sqrtW`, from Ass. A–B + `AssBC2`, grid design, (A3'), `M.noise = none`, and `GridEnvSys` (only named input). No `FinRep`, `P3FoldSample`, `P3GridLocalLink`.
- Left: `GridEnvSys` (proved nowhere); (P)/(F1) on `𝒰_h` of the paper's `lem:pc-local` are outside `HypPcLocal` (atoms `specLo/specHi/sigR` not re-read on `L2Rep`); restating the `*_local_grid` consumers on `withL2Local` atoms; (ii), (iii) of round 31 unchanged.
- 32b: **`GridEnvSys` discharged** for the folded model (`P3FoldModelAB.gridEnvSys_paper`, `MLEJets/Bridge/P3L2LocalEnv.lean`: `pc_env` + `tendsto_integral_mEnv_sq` from `d ≥ 1`, `hₙ → 0`, `2γ_a ≤ d`, the norming `Δ_h = diag(J_h)^{-1/2}` (`withJNorm`) and the first part of Ass. C). **(P), (F1) on `𝒰_h`** (`MLEJets/Bridge/P3L2LocalFull.lean`): `P3Atoms.withL2Spec` reads `specLo/specHi/sigR` on the `L2Rep` (eigenvalues of `I + ΠRΠ`, `‖ΠRΠ‖`), `hypF1_l2Spec` via `specOn_of_range` and `fold_ratio_bounds`; `hypP_balls` + `tendsto_Th` for `T_h = min{(max_aΔ_aa)^{-1/2}, log(1/h)}`, `U_h = {|u| ≤ T_h - √q}`.
- 32b: `P3FoldModelAB.P3_lem_pc_local_paper`: (P), (F1), (F2)–(F4), (E), (F5), (B) at `η₀` from Ass. A–C (first part of C), `AssBC2`, (A3') ((B2) at `θ₀`), grid design; kept as in the paper: `M.noise = none` (setting of known smoothness, Ass. A–C: no nugget) and `Γₙ → Γ ≻ 0` (explicit proviso of the lemma); standing: `q ≥ 1`, `Nₙ > 0`, `d ≥ 1`. Left: the "or Assumptions E–G in centred coordinates" branch (unknown smoothness) of `lem:pc-local`; restating the `*_local_grid` consumers on `withL2Spec`/`withL2Local` atoms.
- 32c: **(iii) of round 31 done at `η₀`** (`MLEJets/Bridge/P3L2LanPaper.lean`): derivative consistency `L2Rep.whiten_deriv_eq_D` / `repD_of_localM` (`W⁻¹Σ'ₐW⁻ᵀ = Dₙₐ` eventually, from `hasFDerivAt_Eη_apply`, (E) near `0` incl. second derivatives, `Reg`); `P3FoldModelAB.p3PaperHyp0L2_paper` (`P3PaperHyp0L2` for `V = sqrtW`, `H = ∅`, from Ass. A–B + `AssBC2`, design, (A3'), `GridEnvSys`); `P3_thm_lan_paper_AB`: `thm:lan` with no named input (Ass. A–C, known smoothness only in the paper) — claimed F?.
- Left: (ii) the nuisance link `HypC η → P3PaperHypNuisL2 η` (needs `RepMatConcl` on `H'` via `repMatConcl_of_paper` with `P3AssN`, `repη`/`repB` from `l2RepN_whitens` at `η` and the same derivative-consistency argument at `(0,η)`, and `lanη`: an `L2Rep` based at `(ϑ₀,η)`); restating `thm:nuislan`, `thm:mle`, `thm:grid` b/d, `thm:onestep`, `prop:uniform`, `thm:globalmle`, `lem:pc-nuis`, `lem:pc-near` on the `withL2Spec`/`withL2Local` atoms (`thm:mle` also needs (K)/Ass. D on the concrete model).

## Status after round 33

- 33a: the nuisance link `HypC η → P3PaperHypNuisL2 η` on the folded model (`P3FoldModelAB.p3PaperHypNuisL2_paper`, `MLEJets/Bridge/P3L2NuisLink.lean`); `P3_thm_nuislan_paper_AB`: `thm:nuislan` (a) second display, (b), (c) given (B) at `η`.
- 33b: **(B) at `η` discharged** (`MLEJets/Bridge/P3L2NuisBase.lean`): `P3FoldModelAB.rebase` (same family on `Θ'`, base `(ϑ₀,η)`; `ptS` now falls back to `(ϑ₀,ηs η)` so `Σ(·,η)` coincides, `rebase_SigU`), `baseB_paper` from `l2RepEnvC_localM` of the rebased model with (B2) at `(ϑ₀,η)` ((H)(ii)); `P3_thm_nuislan_paper_ABH` without named input.
- Left for `thm:nuislan`: the first display of (a), `Δ{J_h(η)-J_h(η₀)}Δ → 0` with `J_h(η) = (M.rebase η _).Jmat cD`: pointwise `|Δ_aΔ_b(s^η_as^η_b - s_as_b)| ≤ KΔ_aΔ_b m_am_bm_{γ'}` from `nuis_integrated` (`HN1seg`, `l2RepN_hN1seg`), the `DrC` bound and `fold_ratio_bounds`, then Cauchy–Schwarz with `Δ_b²∫m_b² ≤ C` (hC1) and `Δ_a²∫m_a²m_{γ'}² → 0` (split at `A`, plain integrals over `C_h`, not the `chrW`-weighted ones of `tendsto_trace_Beta_sub`). `thm:mle`, `thm:grid` b/d not started.
- 33c: **first display of `thm:nuislan`(a) discharged** (`MLEJets/Bridge/P3L2NuisJ.lean`): `nuis_sym_bound` (pointwise symbol bounds from `nuis_integrated`), `tendsto_cross_mEnv` (`Δ_aΔ_b∫_{C_h}m_am_bm_{γ'} → 0` from (e2), (e3b), split at `A`; no Cauchy–Schwarz needed), `tendsto_nuis_Jmat`; `P3_thm_nuislan_paper_full`: `thm:nuislan` (a)–(c) at every `η ∈ H ⊆ H'`, no named input (claimed F?).

## Status after round 34

- 34a: D7 and `lem:pc-info` with a **general envelope** (`MLEJets/Bridge/P3PcInfoEnv.lean`, `P3PcInfoLowerEnv.lean`, `P3InfoEnv.lean`, `P3InfoFoldedEnv.lean`): `P3_thm_info_folded_env` gives `Δ_h(I_h-J_h)Δ_h → 0` on any `P3FoldCov` from envelope systems `(Me_a, Δ_{aa})` and `|s_a| ≤ KMe_a`, `|∇s_a| ≤ KMe_am₁`; the bound `m_γ ≤ 1` is replaced by a per-`n` bound, so the log envelope `Λ̄_h` of `sec:unknown` fits.
- Left for `thm:infoS`: (1) `GridEnvSys (Λ̄_h, Δ_{ββ})` with growth exponent 1: (e1) `Λ̄(ω+ξ) ≤ (1+|ξ|)Λ̄(ω)` (`lem:symS`), (e2) Assumption G(1), (e3b) `Δ_{ββ}² ≤ Ch^d`, `Λ̄ ≤ Clog(1/h)` (`lamH_le_cell`), (e3a) `∫_{C_h}m₁² ≤ Ch^{1-d}`, (e4) `Λ̄ ≤ C` on `C_h \ C_h^δ`; (2) `lem:symS` via `foldS`; (3) the centred model `F n u = (F^c(·;ϑ^c₀+Δₙu))_h` as a `P3FoldCov` from `AssE`/`AssF` (fields `lip`, `deriv`, `pd`; `GridHyp`, `P3PcFactsHyp` from `gridHyp_foldE`, `p3PcFactsHyp_foldE_euclid` with `s = 2β₀`).
- Left for `thm:lanS` and the E–G case of `lem:pc-local`: the same envelope generalisation of `localM_of_rep` / `P3GridRep` (envelope systems for `mEnv` only) and of `lem:pc-K`, then (1)–(3) above.
- 34b: items (1)–(2) done: `gridEnvSys_LambdaBar_of_J` (`MLEJets/GridEnvLambda.lean`; (e1) `LambdaBar_add_le_one_add`, (e3) via `Δ² ≤ Ch^d`, `Λ̄ ≤ 1+log(1+π)+log(1/h)` and `R = h^{-1/2}` in `integral_split_m1`, (e4) `LambdaBar_le_shell`; continuity, per-`n` bound) and `symS_beta`, `symS_theta` (`GaussianLean/Lattice/SymSCentred.lean`, one `K` for all `0 < h ≤ 1`).
- Still left for `thm:infoS`: (3) the centred model as a `P3FoldCov`; note `p3Sym h f g` has `h`-free `g`, so `s_β` enters as `(∂_βf)_h/f_h + 2log(1/h)` (fold linearity) or `p3Sym` needs an `h`-dependent `g`; and the passage from Euclidean `AssF` to the sup-norm hypotheses of `symS_beta`/`symS_theta` (`log(1+|ω|₂²)` vs `2log(1+|ω|_∞)`, `w` Euclid vs sup).
- 34c: `p3Sym`'s `h`-free `g` no longer an obstruction: the `thm:info`-with-envelope chain (`P3InfoEnv`, `P3PcInfoEnv`, `P3PcInfoLowerEnv`, `P3InfoFoldedEnv`) is generalised in place to a stage-dependent symbol family `S n a` (`p3JmatS`, `p3SymSqS`), so `s_β = (κ_hf)_h/f_h` is admissible.
- 34c: `lem:symS` value bounds everywhere (`symS_value`, `symS_beta_value`, `symS_theta_value`, `GaussianLean/Lattice/SymSValue.lean`; `hsb` is required at every `ω`, including `Λ_h^*`) and the Euclidean-to-sup passage for `AssE`/`AssF(i)` (`assE_sup`, `assF_beta_sup`, `assF_theta_sup`, `MLEJets/AssFSup.lean`).
- Still left for `thm:infoS`: (a) the centred model as a `P3FoldCov` (needs the log-scale structure `L(τ,θ,β) = τ + L(0,θ,β)` of the paper's *Model* paragraph as a hypothesis, the bound `f_ϑ ≤ C(1+|ω|)^{-2β₀+Cε}` near `ϑ₀` by the mean value theorem on convex `U` from `AssF.first`, then `lip`/`deriv` via `hasDerivAt_foldSum_param`/`foldSum_param_lip`, `pd` via `pd_of_grid`); (b) `AssF(iii)` (`gradNorm`, `pdw`) to `HasFDerivAt` with sup-operator-norm bounds (for `p3PcFactsHyp_foldE_euclid`, `symS_beta`, `symS_theta`); (c) assembly with `gridEnvSys_LambdaBar_of_J` and `Info = A_hᵀI^{raw}A_h`.
- 34d: (a) in two halves: `P3FoldModelN.toFoldCov` (`MLEJets/Bridge/P3FoldCovN.lean`, a `P3FoldCov` from stage-dependent positive densities with per-`n` power bounds; `lip`/`deriv`/`pd` proved) and `logL_mvt` (`MLEJets/AssFMVT.lean`, the mean value bound from `AssF(i)` and `L(τ,θ,β) = τ + L(0,θ,β)`).
- Still left for `thm:infoS`: the `P3FoldModelN` instance for `F^c` (fields `pos`, `hi`, `dhi`, `hdiff` from `logL_mvt`, `AssE.bounds`, `AssF.first`, on `Θ' n = A_h^{-1}(U ∩ small ball)`, indexing `Fin (p+2)` ↔ `Jet p`); (b) and (c) unchanged.
- 34e: (a) done: `centModel` (`MLEJets/Bridge/P3CentModel.lean`), the `P3FoldModelN (p+2)` instance for `F^c(·;ϑ^c) = f_{A_hϑ^c}` from `AssE`, `AssF(i)`, the log-scale structure, convex open `U` (`expL_le_near`, `abs_pd_le_of_comp`; `Θ' n = A_h^{-1}(U ∩ B(ϑ₀,1)) ∩ {|β-β₀| < ε₀/2}`, `s_n = 2β₀-2ε₀`, `ε₀ = (2β₀-d)/4`); `centModel_F_zero`, `centModel_dF`, `pd_centLin_tau/_theta/_beta` (scores `1`, `∂_{θ_j}L`, `κ_h`).
- Still left for `thm:infoS`: (b) `AssF.grad` (`gradNorm`/`pdw`) to `HasFDerivAt` with sup-operator bounds for `p3PcFactsHyp_foldE_euclid`, `GridHyp` of `f_{ϑ₀}` and the gradient halves of `symS_beta`/`symS_theta`; (c) assembly: `P3_thm_info_folded_env` on `(centModel …).toFoldCov` with `Fh h = (e^{L(ϑ₀)})_h`, `S n a = (e^L∂_{A_he_a}L)_h/f_h` (`hdF` from `centModel_dF`), envelopes `1, m_{γ_j}, Λ̄_h` (`gridEnvSys_LambdaBar_of_J`), and `Info = A_hᵀI^{raw}A_h`.
- 34f: (b) done: `AssF.grad` to `HasFDerivAt` with sup-operator bounds (`assF_grad_fderiv`, `hasFDerivAt_f0`, `MLEJets/AssFGrad.lean`), giving `GridHyp`/`P3PcFactsHyp` of `(f_{ϑ₀})_h` (`assEF_gridHyp`, `assEF_p3PcFactsHyp`) and the gradient halves `assEF_symS_theta`/`assEF_symS_beta`; symbol side of (c): `centSym`, `centEnv`, `centSym_bounds` (`MLEJets/Bridge/P3CentSym.lean`).
- Still left for `thm:infoS`: the final call of `P3_thm_info_folded_env` on `(centModel …).toFoldCov` with `S = centSym`, `Me = centEnv`: `hdF` (`centModel_dF` + `foldSum_pos_of_pos`), `hFe`/`hper`/`hFint`/`hsm`/`hse` for `foldE`/`centSym`, `hsd`/`hsdb` (compose `centSym_bounds` with `ofLpCLM`, `‖ofLp y‖ ≤ π/h` on `C_h`), `henv` (`pc_env` for `m_{γ_j}`, a `GridEnvSys` for `1`, `gridEnvSys_LambdaBar_of_J`, raised to a common exponent), `hΔ` (`J_{aa} > 0` from G(1)); then `Info = A_hᵀI^{raw}A_h` as a chain-rule identity.
- 34g: `thm:infoS` assembled (F?): `P3_thm_infoS`, `P3_thm_infoS'` (`MLEJets/Bridge/P3InfoS.lean`; all hypotheses of `P3_thm_info_folded_env` discharged for `centModel`, `centSym`, `centEnv`; `GridEnvSys.mono` for the common exponent `max 1 (d/2)`; `J_{h,aa} > 0` from G(1), `centJ_pos`) and the chain rule `I_h = A_hᵀI_h^{raw}A_h` (`centModel_Info_eq`, `P3_thm_infoS_raw`, `MLEJets/Bridge/P3InfoSChain.lean`; library `specCov_finsetSum`, `trace_info_finsetSum`, `GaussianLean/Traces/SpecCovLinear.lean`).
- Still left in `sec:unknown`: `thm:lanS` (envelope generalisation of `localM_of_rep`/`P3GridRep`, `lem:pc-K`, on the same `centModel`), `thm:gammaS`.

## Status after round 35

- 35a: envelope generalisation of the `L²` local route: `P3FoldCov.l2Rep_localM_env` (`MLEJets/Bridge/P3L2LocalGenEnv.lean`; `LocalM` for the `L²(C_h)` representation of any `P3FoldCov` with `M_a = C_sΔ_aa Me_a`, `Me` measurable, `≥ 0`, bounded per `n`, any `GridEnvSys` exponent, from `Π ≤ C₀` and (V2) `L2PcLocalSymbEnv`), and for `P3FoldModelN` (`centModel`): `l2Rep` (standard factor `sqrtW`), `l2Rep_chrW_bounded` (single density `f` at `ϑ₀` for all `n`), `l2Rep_localM_env`, `DrN`, `l2Rep_reg_env` (`MLEJets/Bridge/P3L2RepFoldN.lean`).
- Still left for `thm:lanS` / E–G `lem:pc-local`: (i) (V2) for `centModel`: `P3FoldModelN` carries no second `ϑ`-derivative, so add `d2θ` (from `AssF(ii)`, centred: `∂²` of `e^{L∘cent}`) and `D2rN`, then `|∂_ar| ≤ C_bΔ_aa centEnv_a`, `|∂_a∂_br| ≤ ...` on `𝒰_h` (foldS-type ratio bounds, as `lem:pc-symb`(b) with `κ_h`); (ii) `GridEnvSys (centEnv · a, Δ_aa) (max 1 (d/2))` extracted from inside `P3_thm_infoS` as a lemma (hMm/hM0/hMB: `continuous_centEnv`, `centEnv_nonneg`, `centEnv_bdd`); (iii) derivative consistency (`repD_of_localM` applies as is), `P3Atoms`, `p3PaperHyp0L2` and the LAN assembly as in `P3_thm_lan_paper_AB`, with `Γₙ → Γ` from `P3_thm_infoS_raw`.
- 35b: (ii) done: `centEnv_gridEnvSys`, `centEnv_gridEnvSys_of_assF` (`MLEJets/Bridge/P3CentEnvSys.lean`). (i) started: `C²` layer `centD2`, `hasFDerivAt_centF` (partials = `dθ` of `centModel`), `hasFDerivAt_centD` (partials = `centD2`), Fréchet in `t ∈ ℝ^{p+2}` at every `t` with `cent t ∈ U` (`MLEJets/Bridge/P3CentModelC2.lean`).
- Still left for (i): `|centD2| ≤ B_n(1+|ω|)^{-s}` on `Θ'_n` (needs a `pd2` bilinear expansion, the `τ`-terms vanishing by the log-scale structure, `log²` absorbed by `ε₀`), then `hasFDerivAt_foldSum_loc` for `∂_ur = DrN`, `∂_u DrN = D2rN`; the ratio bounds `|∂_ar| ≤ C_bΔ_aa centEnv_a`, `|∂_a∂_br| ≤ …` need `𝒰_n` shrunk to `|Δ_β u_β| log(1/h) ≤ 1` (the factor `(h(1+|ω|))^{-2(β-β₀)}` of `f_u/f_0` is bounded only there); (iii) unchanged.
- 35c: `|centD2| ≤ K(1+2|log(1/h)|)²(1+|ω|)^{-s}` on `Θ'` (`abs_centD2_le`, via `abs_pd2_le_of_comp`: `∂²L` bilinear, `τ`-terms vanish, F(ii) bounded, `log²` of `(∂_βL)²` absorbed by `(1+|ω|)^{ε₀}`; `MLEJets/Bridge/P3CentD2Bound.lean`); (V2) `HasFDerivAt` clauses `centModel_r_hasFDerivAt` (`∂_ur = DrN`), `centModel_DrN_hasFDerivAt` (`∂_u DrN = D2rN centD2N`) at every `u` with `ϑ₀+Δₙu ∈ Θ'ₙ` (`MLEJets/Bridge/P3CentModelV2.lean`).
- 35c, paper check for the ratio bounds: in the E–G case `lem:pc-local` takes `𝒰_h = {|u| ≤ T_h}`, `T_h ≤ (max_aΔ_aa)^{-1/2}`, so `|Δ_ββu_β|log(1/h) ≤ Δ_ββ^{1/2}log(1/h) ≤ Ch^{d/4}log(1/h) → 0` (`Δ_ββ² ≤ Ch^d` from G); the paper's set satisfies the shrinking condition for small `h`, no paper issue. In Lean take `𝒰_n = {u : ϑ₀+Δₙu ∈ Θ'ₙ, |Δ_βu_β|log(1/h) ≤ 1}` (contains every closed ball eventually since `Δ_ββ log(1/h) → 0`).
- Still left: the ratio bounds `|DrN·e_a| ≤ C_bΔ_aa centEnv_a`, `|D2rN·e_b| ≤ C_bΔ_aaΔ_bb centEnv_a centEnv_b` on that `𝒰_n` (fold-ratio bounds as `lem:pc-symb`(b): `|∂_af^c_u|/f_0 ≤ C M_a (h(1+|ω|))^{-2(β-β₀)}`-type pointwise bound, then folding), then `L2PcLocalSymbEnv` from the four clauses, `P3Atoms` and the assembly as `P3_thm_lan_paper_AB`.
- 35d: (V2) `L2PcLocalSymbEnv` for `centModel` done: `centModel_l2PcLocalSymbEnv` (`MLEJets/Bridge/P3CentRatio.lean`) on `𝒰ₙ = {u : ϑ₀+Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}`, from `centModel_ratio_bounds` (`lem:pc-symb`(b) off the truth via the general `foldRatio_bound`, `GaussianLean/Lattice/FoldRatio.lean`: `foldS` with `|log(F/f)| ≤ C₀+eΛ_h`, `e = 2|β-β₀|`, `e log(1/h) ≤ 2`), measurability (`measurable_pd_of_mem`) and the ball clause (`centModel_ball_sub`, inputs `Δₙ → 0`, `Δ_ββlog(1/h) → 0`).
- Still left for `thm:lanS`: `LocalM` for `centModel` (`P3FoldModelN.l2Rep_localM_env` with `hf0 = exp∘L(ϑ₀)`, Christoffel inputs `hlo/hhi/hfω/hfω'` from E, F(iii), `hES = centEnv_gridEnvSys`); `Δₙ → 0`, `Δ_ββlog(1/h) → 0` from G (`Δ_ββ² ≤ Ch^d`) and `h → 0`; `P3Atoms`, `p3PaperHyp0L2` and the LAN assembly as `P3_thm_lan_paper_AB`, `Γₙ → Γ` from `P3_thm_infoS_raw`.
- 35e: `thm:lanS` done (F?): `P3_thm_lanS` (`MLEJets/Bridge/P3LanS.lean`) from E, F, G (both parts), log-scale structure and the setting; `LocalM` for `centModel` (`centModel_localM_paper`, `MLEJets/Bridge/P3CentLocalM.lean`) with `Δₙ → 0`, `Δ_ββlog(1/h) → 0` read off `GridEnvSys` (e3b) at `ω = 0` (`M^h_a(0) ≥ 1`, `Λ̄_h(0) = 1 + log(1/h)`); `P3PaperHyp0L2` for any `P3FoldModelN` from `LocalM` (`p3PaperHyp0L2_of_localM`).
- Still left for the E–G branch of `lem:pc-local` (not needed for `thm:lanS`): (F1) on `𝒰_h = {|u| ≤ T_h}` (two-sided folded ratio bounds, from `abs_log_centRatio_le` with `|Δ_ββu_β|log(1/h) ≤ T_hΔ_ββlog(1/h) → 0`), (F5) (`HF5` for `l2Rep` with radius `l2RhoD h` and its volume bound), (P) via `hypP_balls`, and the atoms assembly as `P3_lem_pc_local_paper`.

## Status after round 36

- 36a: E–G branch of `lem:pc-local` closed: `P3_lem_pc_local_S` (`MLEJets/Bridge/P3PcLocalS.lean`): (P), (F1) on `{|u| ≤ T_h}`, and under `Γₙ → Γ ≻ 0` (F2)–(F4), (E), (F5), (B) at `η₀` for `centModel` with paper norming, from E, F, G (first part), log-scale structure and the setting; with `P3_lem_pc_local_paper` both branches are covered (row claimed F?).
- (F1) via the new general two-sided folded ratio `foldRatio_two_sided` (`GaussianLean/Lattice/FoldRatioTwoSided.lean`) and `abs_log_centRatio_le`; the needed `|Δ_ββu_β|log(1/h) ≤ 1` on `{|u| ≤ T_h}` from `Δ_ββ ≤ Ch^{d/2}` (`centDelta_beta_le_rpow`, envelope clause e4), i.e. the paper's `Δ_ββ² ≤ Ch^d`.
- (F5) with radius `ρ = |ω|_∞` (`l2Rep_vol_norm`, `hF5_of_chrW`); `C_1 = max(C_b,1)` is existential (the paper's "suitable `C_1`"). Nothing left for this lemma.

## Status after round 37

- 37a: the round-36 review gap of `lem:pc-local` closed: (E) now holds on the paper's growing balls `𝒰_h = {|u| ≤ T_h}` (not only on fixed balls via `Local`), both branches: `P3_lem_pc_local_paper_E`, `P3_lem_pc_local_S_E` (`MLEJets/Bridge/P3PcLocalE.lean`).
- Mechanism: the (V2) bounds hold at every `u` whose parameter stays in `Θ'` (resp. `Θ'_h` with `|Δ_ββu_β|log(1/h) ≤ 1`); on `𝒰_h`, `|Δ_aau_a| ≤ (max_bΔ_bb)^{1/2} → 0` (from `T_h ≤ (max Δ)^{-1/2}`) and `|Δ_ββu_β|log(1/h) ≤ Δ_ββlog²(1/h) → 0`. Row claimed F?; nothing left for this lemma.

- 37b: `lem:pc-K` closed in grid form (claimed F?): `P3_lem_pc_K_grid` (`MLEJets/Bridge/P3PcKGrid.lean`) gives the model's `HypK U` from the lemma's own hypotheses; the FinRep-era inputs `P3PcKLower` (now `p3PcKLower_grid`, `lem:pc-lower` with `s = r_u`, `MLEJets/Bridge/P3PcKLowerGrid.lean`) and `P3PcKSpec` (now `specCov_bracket_of_ratio`) are discharged.
- 37b, map of `P3_thm_mle_paper_global`'s inputs to the L² route: `P3PaperHyp0` → `p3PaperHyp0L2_paper` (done); `HypPcK`, `P3PcKLower`, `P3PcKSpec` → `P3_lem_pc_K_grid` (done, hypotheses still to be checked on `Δ_h⁻¹(Θ-θ₀)`); `AssABunif`, `G.AssD U` → paper assumptions A–B, D; `HypGlobalVerif`, `HypP` → (F1), (F2), (E) on `Δ_h⁻¹(Θ'-θ₀)` and (P) for the box, not yet on the L² route; `P3RepMatches`, `P3AllMatches`, `P3RemlPath` → FinRep-only, no L² counterpart.
- Left for `thm:mle`, largest first: (1) L² versions of `lkSupMatWithin_fin`, `lkTailHS_fin`, `p3LkKLMat_of_fin` (the (d1) assembly) and of `p3Reml_inputs`; (2) (F1), (F2), (E) on `𝒰ₙ = Δ_h⁻¹(Θ'-θ₀)` and (P) for `Uₙ = Δ_h⁻¹(Θ-θ₀)`; (3) the `r_θ` hypotheses of `P3_lem_pc_K_grid` on `Uₙ` (needs `Θ'` convex and (B2) on all of `Θ'`, a new field of `P3FoldModelAB`, then folding of `∇_ω` as in `foldSym_bounds`).
- 37c: Step 1 of (d) on the L² route: `klM_lower_of_l2`, `p3LkKLMat_of_l2` (`P3LkKLMat` from `R.WhitensCov C.Sig V` and `P3AllMatchesL2`; `P3AllMatchesL2.of_l2Spec` discharges its spectral fields for `withL2Spec` atoms; `MLEJets/Bridge/L2KLLower.lean`). Analytic inputs of `der_small` in L² form: `L2Rep.hBdd_l2Mat_of_env`, `hSmall_l2Mat_of_env`, `tendsto_trace_mul_l2Mat_of_wenv` (`L2ResSymb.lean`, side conditions `L2Rep.RegEnv`), `L2Rep.symbol_bounds` with `L2Rep.HN1on`/`HNmixOn` (`L2ResPoint.lean`, reusing the FinRep mean-value lemmas through the one-frequency `L2Rep.atPt x`).
- Left of item (1): (1a) L² `ident_u`/`ident_p` (identify `MatDerivWithin` of `Σₙ` with `V·ΠDrΠ·Vᵀ`; for `ident_p` this needs a `HasFDerivWithinAt` under the integral on the convex `H'`, not in Mathlib, which only has the open-set version), L² `sigC1Within_of_fin` (continuity of `∫φᵢφₗ D(u,p) dν` by dominated convergence, with an L² `HC2on`), then `der_small`/`lkSupMatWithin` in L² form by the FinRep proof with the 37c lemmas; (1b) `lkTailHS_fin` in L² form (same ingredients plus `int_wsq_le`); (1c) the REML path. (1d, new) `P3AllMatchesL2.kl₂`/`.nuis` for the concrete model (`RegEnv`, `BddOn`, `HN1on` for `l2RepN` on `𝒰ₙ`): overlaps item (2).
- 37d: (1a) done in L² form: `lkSupMatWithin_l2` (`MLEJets/Bridge/L2SupMat.lean`), from `sigC1Within_of_l2` (`L2SupReg.lean`; entries of `Σₙ = V(I+ΠR_{u,ψp}Π)Vᵀ` differentiated within `K_T` under the integral by the new general `GaussianLean.hasFDerivWithinAt_integral_of_dominated_of_fderiv_le_convex` (`GaussianLean/Elementary/ParamIntegralWithin.lean`) and `hasFDerivWithinAt_l2Mat_apply_convex`, `continuousOn_l2MatDer` (`GaussianLean/Matrices/L2CompressionWithin.lean`)) and `der_small_l2` (`L2ResUnif.lean`: `ident_u_gen`, `ident_p_gen`, `derivConsistent_l2`, the 37c estimates with eventual measurability). (1b) done: `lkTailHS_l2` (`L2TailHS.lean`, `TailHSBody C U H₁` with `int_wsq_le`, `int_sumM_sq_le`).
- 37d side conditions (vacuous for `FinRep`, to be checked for `l2RepN` together with item (2)): `L2Rep.HC1on` (joint `C¹` of `(u,η) ↦ r_{u,η}(x)` on `𝒰ₙ × H` with a bounded, measurable derivative field), `L2Rep.BddOn`, `L2Rep.RegEnv`, `L2Rep.RegDer` (measurable `∂_u r`, `∂_η r`); `der_small_l2`/`lkSupMatWithin_l2` also take `C.IsDeriv` and (F2) at `η₀`.
- Left of item (1): an L² counterpart of `P3AllMatches.reg` (reading (F5), (E), (N), joint `C¹` of the skeleton for `R`) and the wrappers `p3LkSupMatWithin_of_l2`, `p3LkTailHS_of_l2` (as `p3LkSupMatWithin_of_paperHyps`, `p3LkTailHS_of_paperHyps`); (1c) the REML path; (1d) as before.
- 37e: item (1) assembly done in L² form: `P3RegMatchesL2` (the L² `P3AllMatches.reg`: under the skeleton's (F5), (E), (N), `R` has (F5), `HW`, `RegEnv`, `BddOn`, `HN1on`, `HE`, `HC1on`, `HNmixOn`, `RegDer` on `𝒰ₙ × H`), `P3RepMatchesL2` (whitening, `C.IsDeriv`, `‖Π∂_{u_a}RΠ‖ ≤ σ_a` so (F2) at `η₀` comes from the skeleton's (F2), (F4)), and `p3LkSupMatWithin_of_l2`, `p3LkTailHS_of_l2`, `p3Lk_d_of_l2` (`MLEJets/Bridge/L2PaperWrap.lean`).
- 37e, (1d) partial: for `l2RepN`, `BddOn` on any `𝒰 × H` (`l2RepN_abs_r_le`, Assumption A at every `η`) and `RegEnv (wN γ')` (`MLEJets/Bridge/P3L2RepNSide.lean`).
- Left for (1d): `HC1on`, `HE`, `HN1on`, `HNmixOn`, `RegDer` for `l2RepN` on `𝒰ₙ × H` (joint differentiability of `(u,η) ↦ f_{ϑ₀+Δu,η,h}/f_{0,h}` on `Δ⁻¹(Θ'-θ₀) × H`; `P3AssN` gives `η`-derivatives only on the slice `{ϑ₀} × H'`, so a joint (B)+(H) field on `Θ'` is needed: same new field as item (3)); then `P3RepMatchesL2.sigD_le`/`hf4` for the concrete atoms, and the REML path (1c).
- 37f: `P3AssNJ` (`MLEJets/Bridge/P3AssNJ.lean`) transcribes `ass:H` (part3.tex l. 465) on `U × H'`: `f > 0` and `C²` in `(ϑ,η)`, `η`-derivatives `dηfJ`, `dηdJ` of `f`, `∂_af` with the multiplied-out bounds, `dθ = ∂_af` there, and (ii) as `U × H ⊆ Θ'`; reviewer to check the transcription (the earlier `P3AssN.slice` already asks A–B on `{ϑ₀} × H'`).
- 37f discharged for `l2RepN`: `HN1on w'` (`l2RepN_HN1on_J`; local growth `f_{θ,t} ≤ e^{C_N}f_{θ,e}` on `H' ∩ B(e,1)` by the new `GaussianLean.le_mul_exp_of_norm_fderiv_le_mul`), `HE` (`l2RepN_HE_J`), both on `𝒰ₙ × H₀` inside `NRegion` (`ϑ₀+Δₙu ∈ U`, `η ∈ H'`, point in `Θ'`); `P3AllMatchesL2.nuis` for the model with atoms `nuisAtoms U H' (A.withL2Local (l2RepN C_s) d Sig)` (`l2RepN_nuis_J`).
- Left for (1d): `HC1on` (joint derivative field continuous on `𝒰ₙ × H`, needs the `C2` field and continuity of the folded tsum), `HNmixOn` (u-derivative of the folded `∂_ηf`, needs symmetry of the mixed derivative from `C2` and `bd_dJ`), `RegDer` (measurability of `x ↦ ∂_ηr`); then `P3RegMatchesL2`, `P3RepMatchesL2.sigD_le` (atoms `withL2Local` already read `sigD` on `R`, so `le_rfl` up to `ofLp`) and `hf4`; the REML path (1c); item (3).
- 37g: `P3RepMatchesL2` for `l2RepN` with atoms `nuisAtoms`/`nuisAtomsH` over `withL2Local` (`l2RepN_repMatchesL2`, `l2RepN_repMatchesL2H`): `sigD_le` is `le_rfl`, `hf4` is `R.LocalM`'s (F4) (`LocalM` itself from `l2RepN_localM`/`l2RepEnvC_localM`).
- 37g fidelity: `P3AssN.slice` (A–B on `{ϑ₀} × H'`) is stronger than `ass:H`(ii) (A–B for `η ∈ H` only). New `P3AssNJH` (`MLEJets/Bridge/P3AssNJH.lean`) is the paper's form (no slice; `P3AssNJ.toH`); `l2RepN_HN1on_JH`, `l2RepN_HE_JH`, `l2RepN_nuis_JH` reprove (N), (E), `P3AllMatchesL2.nuis` from it with the region `NRegionH = NRegion ∧ (ϑ₀,η) ∈ Θ'` (implied on `U × H` by (ii): `nRegionH_of_mem`). Route the L² `thm:mle` through `P3AssNJH`/`nuisAtomsH`; the `P3AssNJ` theorems stay for the record.
- Left for (1d), now from `P3AssNJH`: `HC1on` (joint derivative of the folded ratio on `𝒰ₙ × H`: termwise differentiation of the lattice sum jointly in `(u,η)` on an open nbhd inside `U × H'` ∩ `Θ'`-preimage, continuity of the derivative tsum by `continuousOn_tsum` with the (B)/(H)(i) bounds, measurability, a bound), `HNmixOn` (u-derivative of `Z⁻¹∑ ∂_ηf`, needs `∂_θ∂_η f = ∂_η∂_θ f` from `C2` and `bd_dJ`), `RegDer` (the `Dr` part is unconditional, `DrC` measurable since `ptS ∈ Θ'`; the `Lη` part needs `ω ↦ ∂_ηf_{θ,η}(ω)` measurable, as a limit of difference quotients using `fθ_meas` on the open `Θ'`, with an explicit CLM-valued `Lη` field shared with `HNmixOn`); then `P3RegMatchesL2`; the REML path (1c); item (3).
- 37h: `P3RegMatchesL2` for `l2RepN` from `P3AssNJH` (`l2RepN_regMatchesL2H`, `MLEJets/Bridge/P3RegL2NJH.lean`; needs `C_s ≥ max(C_b,1)` and `C_s ≥ KN C_N = C_NC₁/c'`): `HC1on` (`l2RepN_HC1on_JH`: `DjN = Z⁻¹∑_q Df(chart)∘chartL`, `Df` the `C2` derivative, `‖Df‖ ≤ (qA+C_N)f` on `(U×H')∩Θ'`), `HNmixOn` (`l2RepN_HNmixOn_JH`, `Lη = LηN = Z⁻¹∑_q Df∘inr`, `∂_{ϑ_a}∂_ηf = dηdJ` by `second_derivative_symmetric_of_eventually`), `RegDer` (`l2RepN_RegDer_JH`, measurability of `ξ ↦ Df(ξ)v` as a limit of difference quotients). Generic: `GaussianLean/Lattice/FoldSumV.lean`.
- 37h: `l2RepN_lk_d_JH`: `P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS` for `l2RepN` with atoms `nuisAtomsH` given `LocalM`, `AssBC2` and `P3AllMatchesL2`. Left for the L² `thm:mle`: `P3AllMatchesL2` (spectral atoms read on `R`, KL identity) for these atoms, the REML path (1c), item (3).
- 37i: `P3AllMatchesL2` for `l2RepN` (`l2RepN_allMatchesL2H`, `MLEJets/Bridge/P3AllMatchesL2N.lean`): atoms `l2AtomsH = nuisAtomsH ∘ withL2Local ∘ withL2Spec`, spectral fields by `of_l2Spec` (`rfl`), KL identity by `P3CovData.kl_law`, (N) by `l2RepN_nuis_JH`; `l2RepN_lk_d_JH_full`: (d) from `P3AssNJH`, `AssBC2`, `LocalM` only.
- 37i, item (3) done: `P3_lem_pc_K_box` (`MLEJets/Bridge/P3PcKBox.lean`): (K) on `Uₙ = {u : ϑ₀+Δₙu ∈ Θ}`, `Θ = ∏[lo_b,hi_b]`, `Θ × {η₀} ⊆ Θ'`, from A (even on `Θ'`), B with (B2) on `Θ'` (`P3AssB2On`), `Δ = diag(J)^{-1/2}`, C (first part), design, D. `r_θ = ∑_k (g_k)_h/(f_{θ₀})_h` along the coordinate path (`rsym_bounds`, `P3PcKSymbAB.lean`); the gradient bound needs no mixed-derivative symmetry (`GaussianLean/Elementary/FDerivParamSub.lean`).
- Left for the L² `thm:mle`, ML part (plumbing plus one geometric lemma): `HypP` for `calU = Δₙ⁻¹(U'-θ₀)` (`U'` the open convex set of `P3AssNJH`, so `HypN` is `nRegionH_of_mem`) and the box preimage `Uₙ` (needs `lo < ϑ₀ < hi` and the margin `Θ + Δₙ[-√q,√q]^q ⊆ U'`, compact in open); (F1) by `hypF1_l2Spec`, (E) by `l2RepN_ept` on `calU`, `Local`/(F5)/(B) by `P3_lem_pc_local_paper` with `Γₙ → Γ` from `thm:info`; then `P3_expand_of_cov_HS`. REML (1c) remains; `thm:mle` (part3.tex l. 81) states the REML claim, so it cannot be F without (1c).
- 37j: ML part of `thm:mle` (known smoothness) assembled on the L² route: `P3_thm_mle_ML_paper` (`MLEJets/Bridge/P3MleL2Paper.lean`, `r = 0`) from Assumptions A–D only (plus `Θ'` open convex, `Θ = ∏[lo,hi] ⊆ Θ'`, `lo < θ₀ < hi`, the design, standing `q,d ≥ 1`, `Nₙ > 0`, no noise): every exact maximiser over `Uₙ = Δₙ⁻¹(Θ-θ₀)` has `uh = Γₙ⁻¹Zₙ + o_P(1)` and `uh ⇒ N(0,Γ⁻¹)` if measurable. Evenness of `∂_af_θ` is derived (`dθ_even`), `|D| ≠ 0` from `|D̄| > 0`, `|∂D| = 0`.
- 37j pieces: (P) `hypP_box` (`MLEJets/Bridge/P3MleSets.lean`; `calUΘ`, `boxU`, margin `Θ + Δₙ[-1,1]^q ⊆ U'` by `GaussianLean.eventually_add_mem_of_compact`, `GaussianLean/Elementary/CompactMargin.lean`); `P3AssNJH_noNuis` (`C²` from the partial-derivative fields, `GaussianLean.contDiffOn_two_of_partials`, `GaussianLean/Elementary/ContDiffTwoPartials.lean`); general `r` with `H = {η₀}`: `P3_thm_mle_ML_of_NJH` (extra: `P3AssNJH` on `U' × H'`, `K_NC_N ≤ max(C_b,1)`).
- Left for `thm:mle`: only the REML sentence (1c) (an L² counterpart of `p3Reml_inputs`/`P3RemlPath` for the contrasts `A_hᵀY`); then the row can be claimed F.
- 37k: REML part of `thm:mle` assembled on the L² route: `P3_thm_mle_REML_paper` and both parts `P3_thm_mle_paper_L2` (`MLEJets/Bridge/P3RemlL2Paper.lean`), from the ML hypotheses plus `r₀` linearly independent regressors `X_h` and contrasts `A_h` (`k_h + r₀ = N_h`, `range A_h = ker X_hᵀ`); full rank of `A_h` derived; no condition on the regressors beyond the paper's. Row `thm:mle` claimed F?.
- 37k transfer (`MLEJets/Bridge/L2RemlContr.lean`): the contrast data are whitened by `(AᵀΣ₀A)^{1/2}` with the compressed family `Qφ` (`L2Rep.contr`, `GaussianLean/Matrices/L2Coisometry.lean`); (F1), (F2), (F4), (F5), (K), `RemlOpCond` transfer; side conditions `L2RemlSide` (integrable `r_{u,η}φₐφ_b`: `integrable_symb_csBasis`; bounded `Π_φ`; `Reg`; measurable envelopes and `∂_ur` at `η₀`; `LocalM`) discharged for `l2RepN` (`l2RepN_remlSide`).
- Remaining for `thm:mle`: reviewer decision on "every maximiser" (Lean: expansion for every maximiser in outer probability; limit in law for a.e.-measurable maximisers). With nuisance (`r > 0`, `H = {η₀}`) the REML result holds given `P3AssNJH` (`P3_thm_mle_REML_of_NJH`).

## Status after round 38

- 38a: `thm:jointmle`(a), expansion part, on the L² route: `P3FoldModelAB.P3_thm_jointmle_ML_of_NJH` (`MLEJets/Bridge/P3JointMleL2.lean`), every maximiser over `Θ × H₁` (`H₁ ⊆ H` closed nonempty) has `Δ_h⁻¹(θ̂-θ₀) = Γₙ⁻¹Z_h(η₀) + o_P(1) ⇒ N(0,Γ⁻¹)` from Assumptions A–D and `P3AssNJH` on `U' × H'`, `H` convex compact. All of `sec:lk-hyp` on `𝒰ₙ × H` derived (not only at `η₀`); contiguity `P_{ϑ₀,η} ◁▷ P₀` for `η ∈ H` (`contig_l2AtomsH_H`) from Step 2 of (d) (`L2Rep.trace_sq_sub_le` at `u = 0`) and (F1).
- 38a: the condition `K_NC_N ≤ max(C_b,1)` of `P3_thm_mle_ML_of_NJH` is not paper-stated and is removable: the representation constant `C_s` only enters the atoms, so `C_s = max(C_b,1,K_NC_N)` is used internally (`P3CovData.l2Local_of_localM`, `l2RepN_hF5` at general `C_s`).
- Left for `thm:jointmle` (row stays C): independence of the limit from the field on `D` and part (b) (`thm:lk-field`(iv) on the L² route: field-model links `P3IsFieldModel`/`P3FieldVersion` for the folded model, `FieldRegular`, `P3LkNuisLip`, Feldman–Hájek equivalence D18). `thm:onestep` not started this round (needs `prop:uniform` on the L² route and the unknown-smoothness branch).
- 38b: field links discharged for the folded model: `fieldModel` (`MLEJets/Bridge/P3FoldField.lean`) realizes the data by the stationary field with density `f_{ϑ₀,η}` (folding identity `GaussianLean.integral_cos_mul_eq_foldSum`, marginals `map_eval_gaussianField`); `P3IsFieldModel` (`isFieldModel`, via `trimLR_comap_ae_eq`), `FieldDesignDense` (`fieldDesignDense_grid`, from `D ⊆ closure(int D)`, stated in the paper after `lem:proj`). `thm:jointmle` (a) independence and (b): `P3_thm_jointmle_field` (`MLEJets/Bridge/P3JointMleField.lean`), conditional on E20, B7, D18 at the given `H`. Also `P3_thm_mle_ML_of_NJH_noLink` (no `K_NC_N ≤ max(C_b,1)`).
- Left for `thm:jointmle` (row C): E20 `LipInProb (η ↦ Lₙ(0,η))` on `H` (needs `sup_H|∂_ηLₙ(0,η)| = O_P(1)`: Morrey on the `η`-derivative chaos, i.e. HS bounds on `∂_η` and `∂²_η` of the whitened matrices; check whether `P3AssNJH` carries the second `η`-derivative of `J`(ii)); B7 existence of a continuous version of `L` (general net/subsequence lemma once E20 and continuity of `η ↦ Lₙ(0,η)` are available); D18 `FieldEquiv` from `∫(f_η/f₀-1)² < ∞` and ellipticity (Skorokhod–Yadrenko; HS of `covOp - 1` via the bound `f₀(ω)∑ᵢ|eᵢ(ω)|² ≤ C` on `H(D)` for bounded `D`, from a `C_c^∞` cutoff and Peetre).
- 38c (paper check for E20): no paper issue. `ass:H`(i) bounds only `∂_η` and `∂_η∂_ϑ` of `log f`, but `thm:jointmle` is stated under `ass:J`, whose (ii) adds `|∂²_η log f| ≤ C w_{γ'}` (part3.tex l.663); `lem:pc-nuis`(iii) uses it for the full (N) (`|∂²_η r| ≤ Cw'`, tool_lik.tex l.66), and the proof of (d3) (tool_lik.tex l.317-322: `lem:lk-sup` applied to `∇𝒱`) needs it. The Lean `P3AssNJH` does **not** carry this second-derivative bound of `ass:J`(ii); a Lipschitz (E20 as stated) discharge must add it (paper-stated, not a weakening).
- 38c: E20 is used in `thm:lk-field`(iv) only through asymptotic equicontinuity, which needs **first** `η`-derivatives only (Morrey, Hölder form). New `AsymptoticStats/MorreyHolder.lean`: `enorm_sub_rpow_le_holder_within` (`|g(x)-g(y)|^s ≤ C|x-y|^{s-k}∫_K‖g'‖^s` on a convex body), `asymEquicontInProb_of_morrey_tight` (`∫_H‖∂_ηXₙ‖^s = O_P(1)` ⇒ `AsymEquicontInProb`), `lipInProb_of_fderiv_tight` (`sup_H‖∂_ηXₙ‖ = O_P(1)` ⇒ `LipInProb`), `unifConv_and_argmax_of_expansion_equicont` (the (iv) argument with equicontinuity in place of `LipInProb`).
- Left for E20 (row C): (1) equicont variants of `p3LkField_iv_of_inputs` / `P3_thm_jointmle_field` (copy, replacing `hlip` by `AsymEquicontInProb`, ~170 lines); (2) paper-specific: `H` with nonempty interior (stated in `ass:J`), `η ↦ Lₙ(0,η)(ω)` `C¹` within `H` with derivative `½(xᵀ∂N x - tr ∂N) - ∂𝒦` (`N = chaosMat`, `𝒦 = -½(log det(I-N) + tr N)`, `∂𝒦 = ½tr((I-N)⁻¹N∂N)` via `GaussianLean.hasDerivAt_log_det_of_hasDerivAt`), and `E∫_H‖∂_ηLₙ‖^s ≤ C` from `‖∂_ηN‖_HS ≤ C` (the `η`-columns of `Np'` in `TailHSBody`; but `TailHSBody` hides the injectivity of its affine parametrization `L`, so either restate it with `L` injective or derive `∂_ηN` directly on `H`). B7 and D18 unchanged.
- 38d: E20 discharged. `P3FoldModelAB.P3_thm_jointmle_field_E` (`MLEJets/Bridge/P3JointMleFieldE.lean`): `thm:jointmle` (a), (b) on the field realization from the 38b hypotheses plus `int H ≠ ∅` (`ass:J`, part3.tex l.658-659); no `LipInProb` input. Route: (iv) needs only `AsymEquicontInProb` (`p3LkField_iv_of_inputs_equicont`, `P3_thm_jointmle_field_equicont`); `η ↦ Nₙ(0,η)`, `𝒦ₙ(0,η)` are `C¹` within `H` with `∂_vN = S⁻¹Q(Π∂_vrΠ)QᵀS⁻¹`, `∂_v𝒦 = ½tr(∂_vN·E)` (Jacobi), `tr(∂_vN)² ≤ c₁⁻⁴2C_N²C_w‖v‖²`, `|∂_v𝒦| ≤ C‖v‖` (`etaC1_l2`, first `η`-derivatives only; the second-derivative bound of `ass:J`(ii) is not needed); then `AsymptoticStats.asymEquicontInProb_whitenedQuad` (Morrey with `s = r+2`, Markov, hypercontractivity).
- Left for `thm:jointmle` (row C): B7 (a version `L` of the field log-likelihood with measurable marginals and continuous paths on `H`: from the pointwise convergence `Lₙ(0,η) → L(η)` (`thm:lk-field`(i), needs D18) and the now-derived equicontinuity, by a general countable-dense-set extension lemma, to be placed in `AsymptoticStats/`), and D18 (`FieldEquiv`, unchanged).
- 38d, B7 started (`AsymptoticStats/EquicontVersion.lean`): from pointwise convergence in probability `Xₙ(η) → L(η)` on `H` and `AsymEquicontInProb X H`, `L` is equicontinuous in probability on every countable `D ⊆ H` (`AsymEquicontInProb.limit_countable`) and a.e. path is uniformly continuous on `D` (`ae_uniformContinuousOn_limit`). Remaining for B7: countable dense `D` (`IsSeparable.exists_countable_dense_subset`), extension `extendFrom D` on the good set (`continuousOn_extendFrom`, limits from uniform continuity and completeness of `ℝ`), identification `L̃(η) = L(η)` a.s. (`L(dⱼ) → L(η)` in probability by `limit_finset`, a.s. along a subsequence), measurability of `L̃(η)` (pointwise limit), then the paper instance with `X = Lₙ(0,·)`, `L = fieldLogLik` (pointwise convergence from `thm:lk-field`(i), which needs D18).
- 38e: D18 discharged. `GaussianLean/KarhunenLoeve/SpectralEquiv.lean` (general, Skorokhod–Yadrenko comparable case): `fieldLaw_trim_equiv_of_relL2` / `_of_powerLaw` (power-law `f`, comparable `f'`, `∫(f'/f-1)² < ∞`, `U` bounded ⇒ equivalence on `σ_U`), reusing `hsNormSq_compOp_sub_one_le` (reproducing window, Peetre), `hsNormSq_gaussOp_sub_one`, `eq_covOp_of_inner`, `fieldLaw_trim_equiv_of_isHilbertSchmidt`. Paper instance `P3FoldModelAB.fieldEquiv_of_NJH` (`MLEJets/Bridge/P3FieldEquivD18.lean`, from `P3AssNJH`, `H` convex, `D` bounded) and `P3_thm_jointmle_field_ED` (`thm:jointmle` (a), (b) with E20 and D18 discharged).
- 38e: B7 discharged. `AsymptoticStats/ContinuousVersion.lean` (general): `AsymEquicontInProb.exists_continuous_version` (pointwise limit in probability of an asymptotically equicontinuous field on `H` ⊆ separable metric space, measurable marginals ⇒ version with measurable marginals and every path continuous on `H`; countable dense `D`, `extendFrom` on a measurable full-measure set, identification via a.s. uniform continuity on `insert η D`), `UniformContinuousOn.exists_tendsto_nhdsWithin`. Paper: `p3_fieldModel_asymEquicont` (E20 step exposed), `P3_thm_jointmle_field_full` (`MLEJets/Bridge/P3JointMleFieldB7.lean`): `thm:jointmle` (a), (b) with `∃ Lc` continuous version, no named input.
- Left for `thm:jointmle` (row C): only statement items not yet in Lean: `L(η̂) ≥ sup_{H₁}L - o_P(1)` (needs (d3) at `û`, i.e. `sup_H|Lₙ(û,·)-Lₙ(0,·)| = o_P(1)`, available inside `p3LkField_iv_of_inputs_equicont`), `M` nonempty compact (continuity of `Lc` on compact `H₁`), unique maximiser ⇒ `η̂ → η̂_∞` (from `dist(η̂,M)→0`).
- 38f: `thm:jointmle` complete (row F?). `AsymptoticStats/ArgmaxNearMax.lean` (general): `unifConv_nearMax_argmax_of_expansion_equicont` (near-max of the limit at `η̂` exported, from (d3) at `û`), `nearMaxSup_of_nearMax` (sup form), `argmaxSet_nonempty`, `isCompact_argmaxSet`, `tendstoInMeasure_of_argmaxSet_eq_singleton`. Paper: `p3LkField_iv_of_inputs_equicont_sup`, `P3FoldModelAB.P3_thm_jointmle_field_equicont_sup`, `P3FoldModelAB.P3_thm_jointmle_paper` (`MLEJets/Bridge/P3JointMlePaper.lean`): (a) and all of (b) with the hypotheses of `P3_thm_jointmle_field_full`.
- `D ⊆ closure(int D)` is a standing assumption (`supp/notation.tex` line 21), so it is context, not a new hypothesis. Nothing left for `thm:jointmle`.
- 38g (`thm:onestep`, `prop:uniform`, started on the L² route): the analysis of `thm:lk-main`(b) at the base point `η*` of an `L²` representation is done in general: score `L2Rep.scoreUnifHS` (`ScoreUnifHS`, hence `ScoreCubeWithin` via `p3ScoreCubeWithin_of_exper`) from `L2Rep.WhitensAt` at `η*`, `LocalM`, `Reg`, the `C²` of (E) (continuity of `u ↦ ∂_u∂_ar_u(x)` on balls), `C.IsDeriv`, `NuisCondEigen C η*`, (c1); information `L2Rep.infoField_unif` from the same without the `C²`/`NuisCondEigen`. The FinRep proof (`seq_bounds`) now runs on the matrix interface `ScoreMatRep` (`MLEJets/DeriveScoreHSGen.lean`); measurability of `∂_ur`, `∂²_ur` is derived from that of `r` (`GaussianLean.aestronglyMeasurable_apply_of_hasFDerivAt`), no new side condition.
- Left for `thm:onestep` (known smoothness), in order: (1) instance at `η* = η₀` on the folded model (`l2RepN`, `l2RepN_whitens`, `l2RepN_localM`, `l2RepN_reg`): the `C²` continuity of `D2r` for `l2RepN` (from `AssBC2.cont2` through the fold), `NuisCondEigen` at `η₀` (trivial: `W = I`), the identification `p3CovD = Dw` on the L² route (L² analogue of `p3CovD_eq_Dw`, from `P3CovData.hasDeriv`), then `p3LkMain_b_onestep_of_gaussian_within` with `hc = isCovModel_toModel`, `P3IsCovModel.infoMatches`, pilot/`IsOneStep`, and `AdmissibleI` for `Î = J_h` (Whittle part of `prop:uniform`, `hypUniformWhittle_of_paperHyps` logic on the folded model); this closes the no-nuisance branch (`r = 0`). (2) `η* ≠ η₀`: an `L²` representation at `η*` (`l2RepN` of `M.rebase η*`) whitening `hc.cov` at `η*`, `NuisCondEigen hc.cov η*` from the L² (c)-conditions (`nuisConds_of_rep_rm` outputs, link `p3W = hc.cov.W`), (c1) and transfer (c5) from `p3LkMain_c_of_repMat`. (3) unknown smoothness: the same for `centModel` (`thm:lanS` atoms).
- 38h (reviewer, round 38: A–B required on an open `Θ'`, hence at `η ∉ H`): `thm:jointmle` restated with the paper's assumptions, `P3FoldModelABH.P3_thm_jointmle_paper_H` (`MLEJets/Bridge/P3JointMlePaperH.lean`): Assumptions A–B, (B2), `C²` in `ϑ`, evenness only on `U × H`; `ass:H`(i) on `U × H'` (`P3AssHi`). Row back to F?.
- 38h audit: the chain used A–B outside `H` only through the openness of `Θ'` (structural: the statements read the model at `η ∈ H` only; realized by `P3FoldModelABH.toAB`) and in the joint `(u,η)` termwise differentiation on an open set (`HC1on`, `HNmixOn`), where `|∂_af| ≤ Af` and the sup bounds at `t` with `dist(t,H) < 1` now follow from `ass:H`(i) and A–B at a nearby `e ∈ H` (mean value inequality, `P3RegL2NJHg.lean`). No step needs A–B outside `H`.
- Left: `thm:nuislan` still uses `P3AssN` (A–B on the slice `{ϑ₀} × H'`, `η`-derivatives of the model itself on the open `H'`); the same rework (`g` on `H'`, `toAB` on `H`, plus bounds along `[η₀,η]` from `ass:H`(i)) applies to `tendsto_nuis_Jmat` and `P3_thm_nuislan_paper_AB`; not done in 38h.
- 38i (`thm:onestep`, `prop:uniform`, known smoothness, no nuisance, step 1 done): `P3FoldModelAB.P3_thm_onestep_noNuis_paper`, `P3_prop_uniform_noNuis_paper` (`MLEJets/Bridge/P3OneStepL2Paper.lean`) from the hypotheses of `thm:lan` on the L² route plus `Θ'` convex (standing). Ingredients: `C²` of (E) for `l2RepN` (`l2RepN_D2r_contOn`, dominated lattice sum from `AssBC2.cont2`), `NuisCondEigen` at `η₀` (`nuisCondEigen_base`, `W = I`, LAN conditions from `P3GaussCond0`), `p3CovD = Dw` for the concrete model (`P3CovData.p3CovD_eq_Dw_toModel`, no representation needed); Whittle `Î = J_h(θ̃)` (`JwU`) admissible via `whittleCont` (`p3WhittleCont_of_link` on an auxiliary grid record, (B1)–(B2) and differentiation from A–B).
- Left for `thm:onestep`/`prop:uniform` (rows C): (2) nuisance: `L²` representation at `η*` (`l2RepN` of a rebased model), `NuisCondEigen hc.cov η*` from the L² (c)-conditions, (c1) and transfer (c5) to `η ∈ H` (`p3LkMain_c_of_repMat`), with A–B only on `Θ' × H` (as 38h, `P3FoldModelABH`); (3) unknown smoothness (`centModel`).
- 38j (`thm:nuislan` with the paper's assumptions, row F?): `P3FoldModelABH.P3_thm_nuislan_paper_H` (`MLEJets/Bridge/P3NuisLanPaperH.lean`): (a)–(c) at every `η ∈ H` from Assumptions A–B, `AssBC2H`, (B2) only on `Θ' × H`, Assumption C at `η₀`, `ass:H`(i) on `Θ' × H'` (`P3AssHi`); `H` compact, not convex. No `P3AssN`.
- 38j: `HN1seg` (derivatives of the model's own representation along `[η₀,η]`) is used downstream only through `nuis_integrated`; its conclusion is now the hypothesis `L2Rep.HN1end` (`L2ConditionsCEnd.lean`: `_end` copies of items 2, 4, 5, `conditions_c_of_hypsE`, `repMatConclE`). `l2RepN_hN1end_G` gets it from `P3AssNJHg` by the pointwise mean value inequality for `g`, `∂_ag` on `[η₀,η] ⊆ H'` (no termwise differentiation of the folding, no A–B off `H`), with `C_s ≥ C_NC₁/c'·e^{C_N sup_H|η-η₀|}`.
- Nothing left for `thm:nuislan`. The same `HN1end` route applies wherever `P3AssN` is still used (e.g. `thm:indep`, `cor:adaptive` if they are restated on `P3FoldModelABH`).
- 38k (`thm:onestep`, `prop:uniform`, unknown smoothness, no nuisance, Assumptions E–G): `P3_thm_onestepS_paper`, `P3_prop_uniformS_paper` (`MLEJets/Bridge/P3CentOneStepPaper.lean`) on `centModel` from the hypotheses of `thm:lanS` with `r = 0`, any atoms (assembly by `P3Model.p3_expand_oneStep_of_unif`, so no `Local`/`HypC` atoms needed); both `Î ∈ {I_h(ũ), J_h(ũ)}`, guard `A_h(ϑ̃^c) ∉ U` (`centCalU`). Ingredients: `C²` of (E) `centModel_D2r_contOn` (`P3CentC2Cont.lean`, from `C²` of `L` on `U` and `abs_centD2_le`), `NuisCondEigen` at `η₀` and score/information uniformity (`centOneStep_ingredients`, `P3CentOneStep.lean`), Whittle continuity with the logarithmic envelope from `LocalM` (`P3FoldModelN.whittleS_cont`, `L2Rep.ratio_pert`, `P3FoldNWhittle.lean`; the A–B route `p3WhittleCont_of_link` needs `mEnv` envelopes and does not apply to `Λ̄_h`).
- Convention kept from `thm:lanS`: the centred model's likelihood, `I_h`, `J_h` at `θ_u` are read in `Θ'ₙ ⊂ A_h^{-1}(U)`; this affects only `{ũ ∈ 𝒰ₙ, θ_ũ ∉ Θ'ₙ}`, of probability tending to zero, and is the same reading as in `P3_thm_lanS`.
- Left for `thm:onestep`/`prop:uniform` (rows C): the nuisance case `η* ≠ η₀` and the transfer to `η ∈ H` (both smoothness cases), now on top of 38j's `P3FoldModelABH`/`HN1end` route for `thm:nuislan`; for unknown smoothness this also needs a nuisance version of `centModel` (no `r > 0` instance of Assumptions E–G with `ass:H` yet).
- 38l (`thm:onestep`, `prop:uniform`, known smoothness with nuisance, paper's assumptions on `P3FoldModelABH`): `P3_thm_onestep_nuis_paper`, `P3_prop_uniform_nuis_paper` (`MLEJets/Bridge/P3OneStepNuisPaperH.lean`). Step 2 done: `L²` representation at `η*` (`l2RepN` of `toAB.withJNorm` rebased at `η*`, whitening via `rebase_SigU`, `LocalM` from (B2) at `(ϑ₀,η*)`), `NuisCondEigen hc.cov η*` (`nuisCondEigen_of_repMat`, from `p3PaperHyp0L2_paperG` and `p3PaperHypNuisL2_paper` with `W = hc.cov.W η*`), (c1) at `η*`, Whittle at `(θ_u,η*)` (`rebase_JwU`, `whittleCont`, `tendsto_nuis_Jmat_G`).
- 38l: transfer to `η ∈ H` (c5) is **not** via `hac`/`expand_transfer`: the sequence laws `⊗ₙN(0,Σₙ(0,η))` at `η ≠ η₀` are in general mutually singular (Kakutani), so `QM η ≪ QM η₀` fails for the concrete model. Used instead: contiguity of the `n`-th marginals (`mutContig_of_eigen`) for events of the stage-`n` data (`P3CovData.tendsto_stage_transfer`, `expand_transfer_stat`; outer-measure identity `GaussianLean.infinitePi_preimage_eval`, `GaussianLean/Probability/InfinitePiEvalOuter.lean`). This needs the pilot to be a statistic of the grid data (`IsStageStat`), which is what an estimator is in the paper. The same remark applies to every `_paper` statement still carrying `hac` (e.g. `cor:adaptive`).
- 38l: statements use the common norming `Δ_h(η₀)` (as `thm:nuislan`); the paper states `thm:onestep` with `Δ_h(η*)`, `Γ(η*)` and identifies them by `lem:pc-norm` (not restated here). Left for the rows: unknown smoothness with nuisance (no `r > 0` instance of Assumptions E–G with `ass:H`).
- 38m (`thm:onestep`, `prop:uniform`, unknown smoothness with nuisance, ingredients): centred model with nuisance `centNuisCov` (`MLEJets/Bridge/P3CentNuisModel.lean`): `AssHS` is `ass:H` for the unknown-smoothness model on the log-density (`C²` on `U × H'`, `|∂_ηlog f| ≤ C_Nw_{γ'}`, `|∂_η∂_alog f| ≤ C_Nw_{γ'}w_a`, E–F at every `η ∈ H` with common `U`, `γ_j`, log-scale structure on `H`); no uniformity of the E–F constants in `η` is used. The model at `η` is definitionally `centSlice η` (`centModel` of `L (cnH η)`), so the 38k slice results apply at each `η`.
- 38m: (c)-conditions at every `η ∈ H` (`centNuis_conds`, `P3CentNuisCond.lean`): `NuisCondEigen`, (c1), contiguity of grid-data laws, `Zₙ(η)-Zₙ(η₀) → 0`, LAN at `η`; from the representation `cnRep` at `η₀` (`P3CentNuisRep.lean`; `LocalM`/`Reg` by `L2Rep.SameBase` with the slice at `η₀`), `cnRep_hN1end` (mean value inequality along `[η₀,η] ⊆ H'` for `log f` and the centred scores, the `2log(1/h)` of `∂_{β^c}` cancelling by `∂_τlog f = 1`, then `foldRatio_bound` at `f_{η₀}`) and `cnRep_hSpec` (`P3CentNuisEnd.lean`). `thm:lk-main`(b) at `η* ∈ H` under `P₀` (`centNuis_unif_paper`, `P3CentNuisOneStep.lean`). Generic: `CovData.nuisCondEigen_of_repMat` (`P3NuisCondEigenRep.lean`), `L2Std_hF5`, `l2Std_hW` (any representation on `L²(C_h)` with radius `dist(ω,Λ_h^*)`).
- Left for `thm:onestep`/`prop:uniform` with nuisance, unknown smoothness (rows C): (1) `Γₙ(η₀) → Γ` for `centNuisCov` (it is `Γₙ(η₀)` of the slice at `η₀`, where `P3_thm_lanS` applies after transporting along `cnH η₀ = η₀`; the equality of `P3CovData.infoU` across the two `P3CovData` needs a rewrite under the integral over `ℝ^{Nₙ}` with definitionally but not syntactically equal dimensions: `simp` refuses, `rw` works outside binders; `centNuis_Sig_eta0` is the matrix identity); (2) the assembly as `P3_thm_onestep_nuis_paper` (38l): `p3_expand_oneStep_of_unif` at `η*`, `expand_transfer_stat` with the contiguity of `centNuis_conds`, stage-statistic pilot; (3) the Whittle choice `Î = J_h(ũ,η*)`: `whittleS_cont` for `centSlice η*` gives continuity in `u`, but `Δ(J_h(0,η*) - I_h(0,η*))Δ → 0` with the norming `Δ_h(η₀)` needs either `thm:nuislan`(a) first display for the centred model (`|s^η_a - s_a| ≤ KM^h_am_{γ'}` from the `HN1end` bounds, then the envelope system) or `thm:infoS` at `η*` (G at `η*`, assumed in `thm:onestep`) with a bounded ratio `Δ_{h,aa}(η₀)/Δ_{h,aa}(η*)` (from G-growth at `η₀` and `|s^{η*}_a| ≤ CM^h_a`).
- 38n (`thm:onestep`, `prop:uniform`, rows F?): unknown smoothness with nuisance `P3_thm_onestepS_nuis_paper`, `P3_prop_uniformS_nuis_paper` (`MLEJets/Bridge/P3CentNuisPaper.lean`) with the paper's norming `Δ_h(η*)`, `Γ(η*)` (G at `η*`); the (c)-conditions of `centNuis_conds` hold for any norming with an envelope system, so the nuisance model is normed at `η*` from the start and no `lem:pc-norm` is used. (1) `Γₙ(η*) → Γ`: `P3_thm_lanS` for the centred model of `L η*`, transported by `centNuis_Γn_eq` (`P3CentNuisGamma.lean`: `rawInfo` = `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)` at `u = 0` depends only on the log-density and the grid; the equality `L(cnH η*) = L η*` is substituted in a lemma over free `L₁ L₂`, and `Σₙ(0,η)`, `Σ'(η)` are rewritten to explicit `specCov` terms; nothing is rewritten under the integral); then `Γₙ(η₀) → Γ` by (c1). (2) Assembly as 38l. (3) Whittle: `whittleS_cont` at `η*` plus `P3_thm_infoS'` at `η*` (`centNuis_Info_zero_eq`), no ratio bound needed.
- 38n: known smoothness with nuisance in the paper's form `P3FoldModelABH.P3_thm_onestep_nuis_paper_star`, `P3_prop_uniform_nuis_paper_star` (`P3OneStepNuisStarPaper.lean`): 38l applied to `rebaseH η*` (A–C at `η*`, `Δ_h(η*)`, `Γ(η*)`), the pilot condition under `P₀` moved to `P_{ϑ₀,η*}` by `P3CovData.op_stage_transfer` (`P3StageOPTransfer.lean`: `O_P(1)` of a stage statistic transfers under contiguity of the grid-data marginals, by a subsequence argument).
- 38n: `P3_thm_onestep_paper_all`, `P3_prop_uniform_paper_all` (`P3OneStepAllPaper.lean`): conjunction of the four cases (known/unknown smoothness, `r = 0`/nuisance). Assumption C/G at `η₀` (part of `ass:H`(ii)) is not used in the nuisance cases (fewer hypotheses than the paper). Nothing left for these rows.

## Status after round 39

- 39a, paper audit of H1 (D5 + D6: `gd-thm:lower` Steps 1-3, `supp/part1.tex` l.115-176; `eq:pb-lower`, `supp/part2.tex` l.138-190; Constructions 2-4, `supp/tool_test.tex`). **No paper error found.** Order of limits as written and checked: `gd-thm:lower`: `n → ∞` (with `ρ_n → ∞`, `log ρ_n = o(log n)`, `ρ_n = o(K)`, `R` fixed, `ρ_n ≥ 2R` eventually), then `R → ∞` (`τ_R → 0`; `R` is chosen after `η` with `η⁻¹Cτ_R² < c₁(1-η)/2`, `c₁` from the Gram condition, independent of `R, η, m`), then `η → 0`, then `m → ∞` (`a = 2d/(m+1+d) → 0`), then `χ ↑ 1_D` (this last step needs `K₁ ↑ D` too; `K₁` is fixed at the start, so read it as: the bound holds for every `K₁`, take the sup; wording only). `prop:nlboundary`: `n → ∞`, `R → ∞` (with `ρ = max{2R, 2r_L, 1}`, so the `o(1)` of `κ_Uϖ⁻¹` is `o_ρ(1)`, not `o_n(1)`; consistent with "then `R → ∞` (with `ρ`)"), `η → 0`, `M → ∞`, `χ ↑ 1_D`; `m` fixed with `a < 1 - d/(2β)`. Uniformity claims checked by hand: `E_diag`, `E_lat`, band `1 ≤ |ω| ≤ ρ` and the cross terms `ε_j` are `o(·)` uniformly over `v_J = 1` (all bounds are `∑_a v_a² × per-coordinate quantity`, and the minimisation over `x` only needs the `|x|²` coefficient `(1-η)c₁ - η⁻¹Cτ_R² - o(1) ≥ 0`); `|v|² = o(B(v))` in `eq:pb-lower`; side conditions `ε ≤ 1/4` (`lem:tv-close`), `λ ≥ 2`, `Ω = λK ≤ 1/h`, `K' ≥ 1`, `K ≥ 2` (power clause), `h ≤ ε ≤ 1/2` (`lem:quclose`, incl. the monotonicity of `x^{2b}log²(e/x)` on `(0, e^{-1}]` for `b > 1/2`), `K' ≤ h^{-1+a}` (from `a < 1 - d/(2β)`) and `K' ≤ r_n^{-1+a}` (Construction 4) all hold eventually. Cosmetic: `gd-lem:lpr` says "every `m ≥ 0`" but `c_m = 1/(4C'_m)` needs `C'_m > 0` (take `C'_m ≥ 1`; only `m ≥ d ≥ 1` is used).
- 39a, Lean: Steps 2-3 of `gd-thm:lower` for power envelopes, uniformly in the direction: `lower_step3_power` (`MLEJets/LowerStep3Power.lean`) gives, for the concrete `E_lat = ElatC`, `E_diag = EdiagC` of `lem:tv-sum`(b),(c) with `m = powM C₀ |v| γ`, `o = powO C₀ |v| γ` (`γ_J = d/2`, `γ_a < d/2`), one `o_n → 0` with `E_lat ≤ o(L + |x|²)` and `E_diag ≤ q{C'R²Θ + (T+o)L + (T+o)|x|²}` for all `v` with `v_J = 1` (the two error conjuncts of `LowerStepInputs`), from `K → ∞`, `L → ∞`, `b_J(K)² ≤ C_JL`, `b̃_a² ≥ c_b b_a²`, `ε' → 0`. New orders `integral_wpow_half_crit_bdd`, `tendsto_integral_wpow_half_ratio` (`GaussianLean/Lattice/PowerShellsDelta.lean`).
- Remaining for D5: the boundary shells `∫_N w_{2γ_a} = o(b_a(K)²)`, `∫_N w_d = o(L)` (named in `lower_step3_power`; a thin-shell volume bound), `b_J(K)² ≤ C_J log K`, the band and Gram conjuncts on the concrete `L²({1 ≤ |ω| ≤ K})`, and the trace link `vᵀI_{T'}v = ½tr(ΠS_vΠS_v)` with `tv_sum_d`, `kappaU_cell_asymp`, `close_b_tv` on Construction 2 weights (`IsLPRWeights` on `T'`). No row moves.
- 39b, paper audit of H4 (D10, `thm:nugget` proof `supp/part2.tex` l.22-44, `sec:nuggetlan` l.60-90, main-text `thm:gridnoise`/`thm:part2` constants). **No paper error found.** Derivations: on `C_h`, `f_h ≍ |ω|^{-2β}` (aliases `≤ Ch^{2β} ≤ C|ω|^{-2β}`), so `f_h/g_h ≍ φ_h` with `N_h ≍ h^{-d/(2β)}`, `N_hh = h^{1-d/(2β)} → 0` iff `2β > d`. (e4): on `C_h \ C_h^δ`, `|ω| ≥ π/(2h)` (constant independent of `δ`), `m_aφ_h ≤ Ch^{γ_a}(N_hh)^{2β}`, and with `Δ_aa ≤ CN_h^{γ_a-d/2}` the chain is the exact identity `h^{γ}(Nh)^{2β}N^{γ-d/2} = h^{d/2}(Nh)^{γ+2β-d/2}`, so (e4) holds for all `γ_a ∈ [0, d/2]` (boundary order: `J_aa ≍ log N_h ≥ c`) and only uses `Nh ≤ 1`; noise coordinate `Δ_εε ≍ h^{d/2}`. (e1) `A = max γ_a + 2β` (Peetre); `τ'_{R,A}` finite for smooth `χ`. (V3)/(a): `∫_{>N}r^{d-1-2γ}(N/r)^{2β} = N^{d-2γ}/(2β+2γ-d)` (needs `2β+2γ > d`, true), squared `φ_h` needs `4β+2γ > d`; boundary tail `1/(2β)`; general designs `n = N_n^{2β}` gives the same tail. (b): below `N`, `h^d∫_1^N r^{d-1-γ+2β} ≤ KN^{d-γ}/(d+2β-γ)`; above, `N^{d-γ}/(2β+γ-d)`; ratio to `(J_εεJ_aa)^{1/2}` is exactly `(Nh)^{d/2}` (`/√log` at `γ = d/2`). `J_εε ~ n/(2σ⁴)` from `|D|(2π/h)^d/(2(2π)^dσ⁴)`. Constants: Matérn `d = 4` `|D|β²log N/(16π²)` (`a = α²`, `∫s² ≈ 2π²β²log`), variance `32π²/(|D|β log n)` = `β/2` × noise-free `64π²/(|D|β²log n)`; OU `n^{1/4}(φ̂-φ)` variance `2^{5/2}σ_εφ^{3/2}` (from `∫(1+kω²)^{-2} = π/(2√k)`, `k = σ_ε²h/(2φ)`); rates `n^{-1/4}` (OU), `n^{-1/3}` (Matérn `ν = 1/2`, `d = 2`). Wording only: the proof says (e4) holds "since `2β > d` and `N_h^dh^d → 0`"; the precise reason is `N_hh ≤ 1` and `γ_a + 2β ≥ d/2`.
- 39b, Lean: `MLEJets/Bridge/P2NuggetExponents.lean` (17 declarations): `e4_identity`, `e4_le`, `e4_chain` (full (e4) chain with explicit `C = c^{-1/2}c₀^{-(γ+2β)}`, hypotheses `0 ≤ γ ≤ d/2`, `d < 2β`, `Nh ≤ 1`), `e4_noise`, `noiseFreq_mul_h_tendsto`, `noiseFreq_balance`, `tail_int`, `tail_envelope_sq`, `tail_decouple`, `general_design_tail`, `tail_boundary`, `decouple_low`, `decouple_ratio_identity`, `decouple_ratio_le`, `matern_d4_const`, `matern_d4_noise_ratio`, `ou_noise_constant`. Remaining for D10: a noisy folded model (`P3FoldModelAB` with `F = g_h`, `σ_ε²` as a jet coordinate) to instantiate `lem:pc-info`/`lem:pc-local` on it; the radial lemmas above then discharge (e2)-(e4) and (V3) once the envelopes are pulled back from `C_h` to radial integrals. No row moves.
- 39c, paper audit of H3 (`thm:gdlan`(a), `supp/part1.tex` l.376-385; `lem:gdkl`, l.387-401). **No paper error found.**
  `thm:gdlan`(a), checked by hand. (1) `2vᵀIₙv = nv_τ² + 2v_τ∫s_θdμ_T + tr{(Πs_θΠ)²}` (`ΠcΠ = cΠ`, `trΠ = n`, `tr(ΠgΠ) = ∫g dμ_T`). Middle term: `|∫s_θdμ_T| ≤ C|v_θ|(1+n^{1/2})`; with `v = Δₙu` `2|v_τ||∫s_θdμ_T| ≤ 2√2C|u_τ||u_θ|(κ_min log n)^{-1/2}(1+n^{-1/2}) = O((log n)^{-1/2})|u|²`, so `Γ_τθ = 0`. (2) `s_θ² = σ_v²|ω|^{-d} + o(|ω|^{-d})|v_θ|²` uniformly on `|v_θ| = 1` (`|σ_v| ≤ C|v_θ|`). Upper bound: `gd-thm:bound`(c) applies to `s_v` with `v = (0,v_θ)`; `Φ_v(V) ≤` the bathtub value of the majorant `(σ_v² + η|v_θ|²)|ω|^{-d}` (the paper's "+η" is "+η|v_θ|²" by homogeneity); superlevel sets are star-shaped, volume `(dλ)^{-1}∫(σ_v²+η)`, so `log R_λ = (1/d)log n + O_η(1)` uniformly (as `σ_v²+η ∈ [η, C]`), `Φ(V_n) = (1/d)∫(σ_v²+η) log n + O_η(1)`. Lower bound: `pa-eq:single` with `g = s_θ`, `B = C|v_θ|` (envelope `w_{d/2}`, gradient `w_{d/2}w_1` by (ii)) and `∫_{ρ≤|ω|≤K}s_θ² = (∫σ_v²)log(K/ρ) + o(|v_θ|²log K)`, `log ρ = o(log K)`, `log K ≥ (1-a)(1/d - o(1))log n`; every error is `|v_θ|²×`(a quantity of `n, R, η, m, χ` only), so `liminf_n inf_{|v_θ|=1}` and then the limits of 39a (`R → ∞`, `η → 0`, `m → ∞`, `χ ↑ 1_D`) give the SAME constant `c_D = |D|/{d(2π)^d}` as the upper bound (needed: (a) is a two-sided statement; the lower constant reaches `c_D` only in the limit `a → 0`, `∫χ²/supχ² → |D|`). (3) Normalisation: `½c_D vᵀ𝒜v log n` with `v_j = u_j(κ_j log n)^{-1/2}`, `κ_j = c_D𝒜_jj/2`, equals `Σu_ju_k𝒜_jk/(𝒜_jj𝒜_kk)^{1/2}`: the paper's `Γ_𝒜`; `n/2·v_τ² = u_τ²`. Off-diagonal entries: by polarisation from the quadratic forms (symmetric matrices). Boundary/intermediate mixing: does not arise in (a) (all `θ_j` have order `d/2` under `ass:L`; `τ` is separated exactly by `s_τ = 1`). Uniformity over designs: not needed ((a) is for one sequence `Tₙ` satisfying `ass:design`; `h ≥ cn^{-1/d}` always, so `log K ≤ (1/d)log n + C`). Lean: `gdlan_a_assembly` (steps (1)-(3) and polarisation, inputs named).
  `lem:gdkl`, checked by hand. Every threshold in `n` is uniform in `θ ∈ Θ`: `ε → 0`, `κ_Uϖ^{-1} ≥ κ₀` (test vectors independent of `θ`), `log ρ ≤ δ log K`, and the choice of `R` depend on `n` and constants only, and all `θ`-dependence enters as `|θ-θ₀|²×`(n-quantity) or through `|θ-θ₀|² ≤ D₀`. The AM-GM step of `lem:kl-main`(e): `2|c_τ||∫g dμ_T| ≤ ½nc_τ² + 2C²|θ-θ₀|²(1+n^{1/2})²/n ≤ ½nc_τ² + 8C²D₀`. Constants in the proof (`η = ½`, `4CB²τ_R² ≤ c₁/4`) are consistent with `prop:kl-ID`(a)/(c). **Wording:** `ass:L`(iv) says "for `θ` in the projection of `Θ` and all large `K`"; the proof needs the threshold `K₀` independent of `θ`. This is implied by the rest: away from `θ₀`, `‖(g_θ-g_{θ₁})/g_{θ₀}‖_{L²(ρ₀≤|ω|≤K)} ≤ C|θ-θ₁|(log K)^{1/2}` by (ii) gives a uniform threshold on a neighbourhood of each `θ₁ ≠ θ₀`, then compactness; near `θ₀`, `g_θ/g_{θ₀} - 1 = (θ-θ₀)·s + O(|θ-θ₀|²w_d)` and (iii) with `𝒜 ≻ 0`. Suggested fix: "for all `K ≥ K₀`, with `K₀` not depending on `θ`" (or "uniformly in `θ`"). The Matérn verification (`ex:gdmatern`) gives it for all `K ≥ ρ₀`. Lean: `gdkl_band_uniform` (conclusion `∀ᶠ n, ∀ θ`, from (iv) with uniform `K₀`, `pa-eq:single` for every `R` with `κ ≥ κ₀`, `tr ≥ 0`), `gdkl_constant_part` (feeds `gdkl_combine`). Remaining for F of both rows: `pa-eq:single` itself (D5 remainder of 39a), the upper bound via `gd-thm:bound`(c) for the concrete majorant, `lem:gdhs`(d) link to `μ_T`. No row moves.
- 39d, paper audit of H2 (D11: `cor:far` `supp/tool_far.tex` l.1-262 incl. `prop:far`, `lem:nlaffinity`, `lem:far-brackets`(iii), `lem:nlsparse`(a); `prop:nlbeta` `supp/part2.tex` l.541-629; `thm:far-U`). **No paper error found.** Checked by hand: Markov/affinity step of `prop:far` (density `≤ e^{nδ/2}q⁺`, `e^{t/2+nδ/4}`); `lem:nlaffinity` constants (`K₋`: `{(1+ε̄)e^{-1}+ε̄}/(1-ε̄) ≤ 0.46 < e^{-1/2}` at `ε̄ = 1/20`; `c_A = ½min{½c_ζ, ζ(½)}`); brackets with noise (`f⁺/f⁻ ≤ e^{δ/2}` on `|ω| ≤ n^{C₂}`, tail `≤ n^{-C₃}`, `s₊² ≤ e^{δ/2}s₋²` since `ρ ≤ σ_Q²/2`); `cor:far`(c) budget (`nδ/(mL^{-2}) = L^{(κ₁+2)d+3-κ₃}`, `δ' = Cρ log n = o(L^{-2})` as `N_n^d/n → 0`, `ε̄² ≤ C(L^{-2κ₂}+L^{-4β₀κ₁})`, `log N' ≤ C log n`); (FR3) via the band at `K = N_nL^{-κ₁}` (`log K ≥ L/2`, so `C₀ ≥ 2` suffices); noise cut-off `n^{-1}K^{2β₀} = M^{-2β₀}` (with `h^d ≤ Cn^{-1}`, resp. `κ = C/n`). Uniformity in `β`: all bracket/sparse constants are uniform over the classes `𝒢`, `𝒢_h` (smoothness in `[(β₋+d/2)/2, β₊+1]`, which contain `f_p` and the upper brackets of smoothness `β_Q - C₄ρ/2`); the band condition is assumed uniform. Near region of `prop:nlbeta`: spectral ratio bounded on `|ω| ≤ n^{C_A}` (`|β-β₀|log(1+|ω|²) ≤ 2C₀(log 2+4β₀C_A)`), `f_p/f₀ ≤ C(1+|ω|)^{4C₀/L}`; (V3) `N_n^{-d}(log n)^4`, `N_n^{-d/2}log n → 0`; truncation tail `→ 0` iff `C_A(2β₀-d) > 1`; `Δ_{ββ}L → 0`. Noise/`β` decoupling: normalised cross-information `≍ (N_n^d/n)^{1/2} → 0`. Matérn remarks for (ii)-(iv) (`d = 4`: correlations `O((log K)^{-1/2})`; `d ≥ 5`: `|ξ|^{-2}`) and the exact identity `ℓ = (τᶜ-τᶜ₀)+(β-β₀)L_a-β₀(a-a₀)B̄` verified. Grid nuisance remark: `c min{(β-β₀)²,1} - 2Ch^{γ'}|B| ≥ (c/2)min{…}` for `|β-β₀| ≥ 1/log(1/h)`, `h` small.
- 39d, wording only (no fix needed): (1) the condition `(m+1)(1/d-1/(2β₀)) > d/(2β₀)` of `lem:nlsparse`(a) is exactly necessary and sufficient for the low-frequency term `(hΩ)^{2m+2}λ^dK'^{2d}` to be a negative power of `n` (`lowfreq_exponent_iff`); `ass:nlregular`'s `2d/(m+1+d) < 1-d/(2β)` is equivalent to `(m+1)(1/d-1/(2β)) > 1+d/(2β)` (`nlregular_m_condition`), so implies it; with unknown smoothness `ass:nlregular`'s `β` should be read as `β₀`. (2) `lem:nlsparse`(a) writes the low-frequency ratio as `C(hΩ)^{2m+2}Ω^{2d}`; `gd-lem:close` gives `C(hΩ)^{2m+2}λ^dK^{2d}`, smaller by `λ^d`: harmless (an upper bound).
- 39d, Lean: general `GaussianLean/Elementary/BandTransfer.lean` (`integral_minSq_ge_sub`, `iInf_integral_minSq_ge_sub`, `band_transfer`); `MLEJets/Bridge/P2NlBetaExponents.lean` (15 theorems listed in the rows `cor:far`, `prop:nlbeta`). Remaining for D11: the named hypotheses `P2HypCorFarNoise`, `P2HypNlBetaNear`, `HypNlBetaInfo/Local`, `P3HypCorFarGrid` still need the concrete-model links (M4/M1: `P2IsCovModel`, the L² representation) and the sparse-statistic Gram bounds of `lem:nlsparse` on the concrete design; the analytic rates themselves are now all checked.
- 39e, paper audit of H5 (quadrature: `lem:quadleak`, `lem:quadcoup`, `prop:quad`, main-text `cor:quad`; `supp/part1.tex` l.728-873). **No paper error found.** Companion-paper dependence, checked against the companion paper (arXiv:2612.10006 numbering: Theorems 1 `thm:dichotomy`, 2 `thm:fisher`, 3 `thm:clt`, 4 `thm:unknownbeta`, 5 `thm:grid`; Lemmas S1 `lem:peetre`, S2 `lem:loc`, S6 `lem:G`): "Theorem 3" is the continuous-path CLT `D_N^{1/2}(μ̂_N-μ) ⇒ N(0, μ₀²κ_χG^{-1})`, proved in its Supplement S1 (Steps 1-3, Lemmas S1-S8), with `D_{N,jj}` exactly as `quad-eq:DN`; "Lemma S6" gives `H̃_N → G ≻ 0`, hence `‖H̃_N⁻¹‖ = O(1)`; "Assumption A" there is `c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}`, which gives both `∫_{|ω|≥1/h}f ≥ ch^{2β-d}` and the `δ_Y` bound. So no citation gap: the earlier note "only the grid version is proved" referred to the Lean formalisation of the companion paper (`Microergodic`), not to the paper.
  Hand derivations. `lem:quadleak`(I): `Σ_kc_k X̄_kE_k = n⁻¹Σ_i{G(t_i)-∫pG}`, `E|·|² ≤ n⁻¹∫χ²/p·E(Y²|S|²) ≤ 3σ_Y²‖Γ‖n⁻¹∫χ²/p Σ|c_k|²v_k` (`EX²Z² = EX²EZ² + 2(EXZ)² ≤ 3EX²EZ²` on real and imaginary parts). (II): upper `E|g(x)-g(y)|² ≤ C{h² + min(1,h²|k|²)} + Cδ_Y(h)`, `h^{2d}·#cubes = O(h^d)`; `δ_Y(r) ≤ C r^{min(2β-d,2)}{1+log(1/r)}^{1{2β-d=2}}` (now in Lean); lower: `|ae^{iθ}-be^{iφ}|² ≥ 2ab(1-cos(θ-φ))` for all real `a, b` (`(a-b)² ≥ 0`), cube average `1-∏sinc²(hξ_i/2) ≥ c min(1,h²|ξ|²)`, `|ξ| ≥ |k|/2` for `|ω| ≤ 1 ≤ |k|/2`, `|ξ| ≥ |ω|/2 ≥ 1/(2h)` for `|ω| ≥ 1/h ≥ 2|k|`. `lem:quadcoup`: `|X^T|²-|X|² = |E|² + 2Re(X̄E)`, `|c_k|²v_k ≤ C|k|^{-2γ_i+4β-2β}/D_ii`. `prop:quad`(a): (I) (i) `≤ CN^{-(d/2-γ_i)}N^{2β-γ_i+d}/n = CN^{2β+d/2}/n`, (ii) `≤ CN^{2β}/n`, with `N = n^{a/d}`: `→ 0` iff `a < d/(2β+d/2)`; boundary `γ_i = d/2` is better by `(log N)^{-1/2}`. (II) (i) `≤ C{h^{d+2}N^{2β+2+d/2} + h^{d+s}ℓ_hN^{2β+d/2}}`, (ii) `≤ C{h^{d+2}N^{2β+2} + h^{d+s}ℓ_hN^{2β}}` (all lattice exponents `≥ 2β-d > 0`), `→ 0` iff `a < a_strat`. Both thresholds `< 1` iff `2β > d/2` resp. `s < 2β-d/2`; `a_strat > a_iid` (`(d+2)(2β+d/2) - d(2β+2+d/2) = 4β-d > 0`). (d) sharp: (I) `e_k² ≥ c/n` as `v_k → 0`; (II) the lower bound gives `h^{d+2}N^{2β+2+d/2} + h^{2β}N^{2β+d/2}`, and `h^{2β} = h^{d+s}` when `2β-d < 2`, so the two thresholds are attained (for `2β-d > 2` the `h^{d+s}` upper term is not matched, but then `a_strat` is the first threshold, which is). `V_j`, (b) constants (`‖ẽ₀‖² = d|B₁|`, `κ_χ = L^d/(|D|eff)`, `κ₁ log n·V₁ → 1/(a eff)`), `n/N^d` for both designs, and the Matérn `d = 4` thresholds (`1/a_iid = (ν+3)/2`, `1/a_strat = (ν+4)/3` iff `ν²+3ν ≥ 1`, else `(ν+3)/(ν+2)`; table values and `checks/irregular/out/matern_d4_thresholds.txt`) recomputed: all agree. Design (I) fill distance `(C₁log n/n)^{1/d}` is `n^{-1/d+o(1)}`, which is what `ass:design` asks (not `O(n^{-1/d})`).
- 39e, Lean: `QuadleakDeltaRate` discharged. Library `GaussianLean/Quadrature/DeltaRate.lean` (11 declarations): `deltaRate` (`∫min(4,r²|ω|²)f ≤ Kr^{min(p-d,2)}{1+log(1/r)}^{1{p-d=2}}`, `0 < r ≤ 1`, `f ≤ C(1+|ω|)^{-p}`, `p > d`, Haar measure, spectral measure `withDensity f`), via `deltaRate_lt` (scaling `ω = u/r`, `integrable_deltaProfile`), `deltaRate_gt`, `deltaRate_eq` (critical ball `lintegral_ball_inv_dim_le`, tail `lintegral_tail_rpow_le`); paper `MLEJets/QuadDeltaRate.lean`: `quadleak_delta_rate` (the named input with `s = min(2β-d,2)`, `ℓ_h = {1+log(1/h)}^{1{2β-d=2}}`, `ρ ≥ 1`, `0 < h ≤ 1/ρ`, one `C_δ` for all `h`). Remaining for H5: `QuadleakIILower` (spectral representation + cube averaging; the sinc inequality is already proved), the size bounds `quad-eq:sizes`, Theorem 3 of Castruccio (2026) and `quad-eq:DN` (companion-paper results, Lean-only gap), `thm:gdlan`(a). Rows stay C. Build: 12686 declarations, axioms clean.
- 39f, paper audit of H8 (D3 + D4: `prop:secondorder`, `prop:secondlimit` = `conj:secondorder`, `supp/part2.tex` l.459-527, with `lem:trace`, `gd-lem:christ`, `lem:christoffel`, `lem:fold` in `supp/tool_trace.tex`). **No mathematical error found.** The main text (`sections/*.tex`) does not cite either proposition; the supplement cites them in `complements.tex` l.216-218 and `appendix_numerics.tex` l.209.
  Hand derivations. Upper bound: `gd-lem:christ` (b) gives `Π ≤ (2π)^{-d}{‖ψ‖₂κ_R^{1/2} + C₁τ_R(ψ)}²` with `C₁` independent of `ψ, T, h`; `ψ_w = 1_{D_w}*φ_w` is `1` on `D̄`, `‖ψ_w‖² ≤ |D_{2w}| ≤ |D| + Cw` (Lipschitz), `|ψ̌_w| ≤ |D_w||φ̂(w·)|`; `ζ = ξ/w` gives `τ_R² ≤ C_Kw^{-(2β+2d+1)}(wR)^{2β+2d+1-2K}`, `O(|ω|^{-1})` for `wR = |ω|^{1/4}`; `R = |ω|^{1/2} < π/h` on `C_h` (the Voronoi cell of `(2π/h)ℤ^d` is the cube, so `dist(ω,Λ*) = |ω|` and `κ_R ≤ e^{2CR/|ω|}` by `lem:fold`(3)). Lower bound: Poisson `p(ω+ζ) = Σ_qψ̂(ζ+2πq/h)` (supp ψ ⊂ D so the grid sum is over `G_h`), aliases `≤ C(h/w)^K ≤ C(1+w|ζ|)^{-K}` on the centred cell; `∫_{C_h}F|p|² ≤ F(ω)(2π)^dh^dΣψ²(1 + C|ω|^{-1/2})` (near part `|ζ| ≤ R` by `κ_R`, far part `C F(ω)|ω|^{(2β+d-m)/4}`, `m ≥ 2β+d+2`); `(Σψ)²/Σψ² ≥ Σψ` as `ψ² ≤ ψ`; `h^dΣψ ≥ |D^{-3w}| - C(h/w)^K ≥ |D| - Cw`. So the two-sided bound `|Π_h - c_D| ≤ C|ω|^{-1/4}` is uniform in `h ≤ h₀` (needs `w = |ω|^{-1/4} ≥ h`, true as `|ω| ≤ √dπ/h`). The exponent `1/4` is justified (a valid, not sharp, rate; any exponent `α > 0` would do: Step 3 needs `|ω|^{-d-α}` integrable, Step 4(i) gives `|ω|^{-d-2}·|ω|^{2-α}`). `eq:sl-loc`: `⟨û,k̂⟩² = |u(ω)|²/(‖u‖²Π) ≥ (c_D - a)/(c_D + a) ≥ 1 - 2a/c_D`, `‖k̂ - û‖² ≤ 2(1 - ⟨û,k̂⟩²)`, tail of `û` `≤ C_Kw^{-2β-d}(1+wt)^{-m}`; `∫₀^{|ω|/2}2tν dt ≤ C|ω|^{7/4} + Cw^{-4}` (`x₀ = w^{-(2β+d)/m} ≤ w^{-1}`), `ν(|ω|/3) ≤ C|ω|^{-1/4}`. Step 4 is decomposed in the paper ((i) `δ ≤ |ω|/2` by the gradient bound on the segment, dist to `Λ*` `≥ |ω|/2`; (ii) `|η| ≤ dist(η,Λ*) ≤ δ + |ω| < 3δ`, then `|η| > M` by `ν_η(|η|/3)` and `|η| ≤ M` by the `L²` convergence of Step 1 and reverse Fatou with bound `C₀`). Trace vs strong convergence: no operator-trace limit is taken; `P_h → P_D` strongly (no nesting of the `G_h` needed: finite combinations of `e_t`, `t ∈ D°`, approximated by `e_{t_h}`) is used only to get pointwise kernel convergence `K_h(ω,η) = ⟨P_hK_D(·,η),P_hK_D(·,ω)⟩ → K_D(ω,η)`; `L²` convergence of `Π_h(·,η)` follows from pointwise convergence plus convergence of norms (`∫|Π_h(·,η)|² = Π_h(η,η)`); `A_h`, `B_h` then converge by dominated convergence plus the explicit tail bounds, which is sound. `V` is finite dimensional, so `tr(SΠSΠ) = Σ|⟨Sφ_i,φ_j⟩|²` needs no trace-class argument.
- 39f, wording issues (no mathematical fix): (1) `supp/status_table.tex` l.25 still lists `conj:secondorder` as "conjecture (one half proved, Proposition prop:secondorder)" in Section `sec:nugget`; the statement is now Proposition `prop:secondlimit` with a proof in `sec:pb-second` (row should read "proved"; the stale label `conj:secondorder` can stay as an alias). (2) The remark after the proof (l.527) and `appendix_numerics.tex` l.209 call the noisy differences (`σ_ε² = 0.1`, and the noise coordinate's `-22` to `-25`) "consistent with" `prop:secondlimit`, which is a noiseless, boundary-coordinate statement; suggest "the noiseless difference is consistent with `L_D`; with noise the difference is numerically close to it (not covered by the proposition)". (3) The risk-ranking note "Step 4 not decomposed" referred to the Lean row, not to the paper: the paper's Step 4 is complete.
- 39f, Lean: Step 4 interchange of limits proved (`P2_prop_secondlimit_step4`, `P2_secondlimit_B`, `P2_secondlimit_tail_sym`, `MLEJets/SecondLimitStep4.lean`; general `tendsto_integral_of_local_tail`, `AsymptoticStats/LocalTailConvergence.lean`); abstract localisation `kernel_tail_le`, `norm_sub_sq_le_of_re_inner`, `norm_apply_sq_le_of_near`, `ratio_lower_of_two_sided` (`GaussianLean/Fourier/KernelLocalisation.lean`). Remaining for `prop:secondlimit`: Step 1 (`H_D`, `P_h → P_D`, pointwise limits), the lower half of Step 2 (taper `1_{D^{-2w}}*φ_w`, Poisson summation, Lipschitz inner volume), and the tail estimate of Step 4 (i)-(ii) (now the named field `tail`); `prop:secondorder`: `ScaledKernels`, `P2SecondOrderTrace`. Both rows stay C.
- 39g, paper audit of H6 (E15: `thm:far-U`(c) for REML and profile likelihood, `supp/tool_far.tex` l.275-312; `lem:far-contrast` l.94-108; `lem:lk-pencil` and `sec:lk-proofe`, `supp/tool_lik.tex` l.328-381; `prop:qumle`, `prop:qureml`, `supp/part1.tex` l.656-697). **No mathematical error found; one false intermediate claim (wording, conclusion survives).** Checked by hand: (1) the far bound transfers to the contrasts: brackets pass to `AᵀΣA` (dimension `n-r₀`, so `det` ratio `≤ e^{(n-r₀)δ/2}`); `X̃ = X - WMᵀY` changes each block covariance by rank `≤ 2r₀` under each parameter, so the two pencils agree on a common kernel of codimension `≤ 4r₀`; dropping `≤ r₀` coordinates per block restores positive definiteness (rank of `P_⊥W_b ≥ m_b - r₀`, parameter-free); `lem:lk-pencil`(iii) costs `2·4r₀ + 2r₀` in `Σφ`, so `Φ̃ ≥ Φ - 5r₀` and the factor `e^{5r₀}` (already F as `lem_far_contrast`). (2) Profile: `ℓ_prof = ℓ_REML + ½log det(MᵀΣ⁻¹M) + const` (Harville); with `spec Σ_p, spec Σ₀ ⊂ [a,b]`, `(a/b)Σ₀ ≤ Σ_p ≤ (b/a)Σ₀` gives `|D_n| ≤ (r₀/2)log(b/a)`; with `[n^{-C},n^C]`, `|D_n| ≤ Cr₀ log n = o(κ_n)` in all three settings (`κ_n = n(log n)^{-C'}` or `N_n^d(log n)^{-C'}`); the `C` depends on `β₊` through `λ_min(Σ_p) ≥ cn^{-(2β₊-d)/d}` (separation, `lem:tr-sigma`(d)) and is harmless, unlike the `K ≥ 2` case: the budget has polynomial slack. (3) Contiguity of the contrast laws is proved (images under `y ↦ Aᵀy` of the laws made mutually contiguous by `thm:lk-main`(c3)), not assumed. (4) The eigenvalue hypothesis of (c) holds in the three settings as `prop:qureml` says. (5) `|D_n| ≤ (r₀/2)max{log C₁, log 1/c₁}` near the truth and its `u`-derivative bound match (F1)/(F2).
- 39g, **false step (fix needed, wording):** proof of `thm:far-U`(c), `supp/tool_far.tex` l.301-302, "the profile log-likelihood ratio is at least the full one at the true mean". False: `profile - full = ½(Q₁ - Q₀)`, `Q_j = ‖P_jΣ_j^{-1/2}(Y-Mξ)‖²` the profiling gains; explicit counterexample `n = 2`, `M = e₁`, `Σ₀ = I`, `Σ₁ = diag(4,1)`: `profile - full = -3y₁²/8 < 0` a.s. (`MLEJets.ProfileFullCounter.profile_sub_full`, `profile_lt_full`). The conclusion holds: proposed replacement "the profile log-likelihood ratio is the restricted one plus `D_n(0,\trems{1})`, and `|D_n(0,\trems{1})| ≤ (r₀/2)max\{\log C_1,\log(1/c_1)\}` by (F1)" (or "at least the full one minus `½χ²_{r₀}`-distributed term `Q₀/2 = O_P(1)`"). The Lean docstring of `prop_qureml` repeated the same phrase; the concrete proof now goes through `D_n`.
- 39g, Lean: `MLEJets/Bridge/FarUMean.lean` (11 declarations): `MeanData.abs_Dpr_le_of_eig` (`|Dpr| ≤ (r₀/2)log(b/a)` from eigenvalue bounds), `pξ_far_LA_le` (far bound of the contrasts transported to every `Pξ`), `bddBelowP_LA_feas` (contiguity of contrast laws, derived), `bddBelowP_Lpr_feas` (profile feasibility via `D_n`), `far_U_c_concrete`: `thm:far-U`(c) on the concrete experiment with only (U1) (`HypP`, `FinHyps`), the far bound of the contrasts in density form (conclusion of `lem_far_contrast` + `prop:far`), and the eigenvalue bracket with `κ/2 - (r₀/2)log(b/a) → ∞`; `hdadm` and the contiguity input removed. Remaining for `thm:far-U`(c) F: wiring `cor:far` (`lem_far_contrast` on the contrast covariance) to `farDensProb D.contrastCov` in the concrete settings (as for (a), H2/M-items), and (d)'s growth/volume inputs.
- 39h, paper audit of H9 (D14: `prop:gdpattern`, `supp/part1.tex` l.499-518; fibre representation and constant of `thm:gdperiodic`, l.433-489; main-text mentions `sections/part1.tex` l.39, l.72 are references only). **No mathematical error found.** (i) Alias limits: for `w ≠ 0` in `C_Λ` every alias has `|w_q| ≥ |w|`, so `|w_q|/h → ∞` uniformly in `q`; the relative errors of `f` and `s_j` are then uniform and the error of each sum is `≤ o(1)∑_q|w_q|^{-2β} < ∞` (`2β > d`). No uniformity near `w = 0` is needed: dominated convergence uses convergence off `{0}` only. (ii) The domination bound is not missing: it is the compression argument in the proof. With `G = ∑_qf_qz_qz_q*` and `M_j = ∑_qf_qs_j(ω_q)z_qz_q*` one has `-a_jG ≤ M_j ≤ a_jG`, `a_j = sup_q|s_j(ω_q)| ≤ C(1+|ω|)^{-γ_j}` on the cell, `|tr(B_jB_k)| ≤ pa_ja_k`, hence `≤ pC_jC_kh^{γ_j+γ_k}|w|^{-(γ_j+γ_k)}`. This is now proved in Lean. (iii) Constant: `ω = w/h`, `|C_{h,Λ}| = (2π)^d/(ph^d)`, `n ~ |D|h^{-d}` (`p` points per cell of volume `ph^d`) give exactly `κ_jk`. `J^per` is the multivariate Whittle information (sites × cell volume = `|D|`; the trace does not depend on how `G_h` is normalised), and `p = 1` gives `J_h`. (iv) Fibre representation: the cross-covariances of the sublattice processes periodise to `G_h` (`q·λ ∈ ℤ`), and `G'_h = D*G_hD` as stated. `G∞ ≻ 0` holds by Dedekind independence of the characters `q ↦ e^{2πiq·x_r}` of `Λ*` (distinct as `x_r ≢ x_s` mod `Λ`).
  Independent numerical check (scratch `h9_check.py`: exact `½tr(Σ⁻¹Σ'Σ⁻¹Σ')` for `e^{-|t|}` with the Matérn-`5/8` derivative kernel, i.e. `d = 1`, `β = 1`, `γ = 1/4`, `σ = 1`, `|D| = 1`, `n ≤ 4000`, fitted by `a + bn^{-1/2}`, against `κ` from the alias formula). Grid: `κ = 0.52560`, fit `0.5259`; `p = 2`, `x = (0, 0.6)`, `Λ = 2ℤ`: `0.51394` vs `0.5142`; `x = (0, 0.1)`: `0.44234` vs `0.4427`; `p = 4`: `0.50578` vs `0.5060`. The efficient grid constant is `0.069272`, and the exact `I` at `n = 1000, 2000` reproduces the table in `appendix_numerics.tex` (16.77, 23.66).
- 39h, wording issues (no mathematical fix needed). (W1) `supp/appendix_numerics.tex` l.170-183: the pattern-constant table and the text below it give grid `0.5255`/`0.0692` and two points `δ = 0.05` `0.4422`. The values are `0.52560`/`0.06927` and `0.44234`, matching `supp/part1.tex` l.517 (`0.5256`, `0.0693`), so the last digit is off; use `0.5256`, `0.0693`, `0.4423`. (W2) `supp/part1.tex` l.517-518, "The dominating function does not depend on the pattern": the bound `Cph^g|w|^{-g}` on `C_Λ` depends on `p` and `Λ`. It is pattern-free only for a fixed lattice with random offsets, which is the case in the numerics. Either say so, or use the pattern-free integrated bound `∫_{C_{h,Λ}}tr B_j² ≤ ∫_{|ξ| ≤ c_d/h}s_j² ≤ Ch^{2γ_j-d}`. It follows from `tr(PSPS) ≤ tr(PS²P) = ∑_qs(ω_q)²ℓ_q` with leverages `ℓ_q ∈ [0,1]`, `∑_qℓ_q = p`; unfolding, the weight has total mass `(2π/h)^d`, and the bathtub principle finishes it. The proof also inverts `G_h(ω)`, `ω ≠ 0`, which is nonsingular by the same character argument (`f > 0`); this is not stated but is immediate.
- 39h, Lean: general `GaussianLean/Matrices/GramCompression.lean`: `norm_trace_gram_inv_le` (`|tr(G⁻¹M_SG⁻¹M_T)| ≤ pab` for the Gram matrix of `p` vectors and `‖S‖ ≤ a`, `‖T‖ ≤ b`, via Gram–Schmidt and Bessel). `MLEJets/PatternCompression.lean`: `Gper_eq_gramC`, `Mper_eq_gramOp` (fibre representation in `ℓ²(Λ*)`), `norm_infoTr_Gper_le`, `per_dom` (the domination bound). `prop_gdpattern_ae` fixes a vacuity in `prop_gdpattern`, whose `hdom` was required at `w = 0`, where its right side `Ch^g·0^{-g}` is `0` for `g ≠ 0` (false for the model). `prop_gdpattern_per` discharges `hdom` for the concrete alias sums. Remaining named inputs of `prop:gdpattern`: the alias-sum limits (`hG`, `hMj`, `hMk`), `det G∞ ≠ 0`, `G_h(ω)` nonsingular, `∑_qf(ω_q) < ∞`, and measurability. The row stays C.
- 39i, paper audit of H10 (D1: `prop:density`, `supp/part2.tex` l.226-455: `eq:Jrho`, `ass:nlequi`, remark (E1)-(E2) ⇒ `ass:nlregular`, `eq:pd-balls`, `lem:pd-mono`, `lem:pd-weights`, `lem:pd-gram`, proofs of (a)-(d); `prop:densitycounter` l.236-276). **No paper error found.** Checked by hand: `eq:pd-balls` (`∫_{B(x,ϱ+r)}N_y ≥ Σ_{t∈B(x,ϱ)}|B(t,r)|`, valid for every `ϱ > 0`); remark constants `C₁ = 2^{d+1}ρ₊|B₁|` (`(ϱ+r_n)^d ≤ 2^dϱ^d` for `ϱ ≥ r_n`) and `c₁ = ½min{c_ρ|B₁|, λ_min(G_o)}`. (a): `(Σ_e)_{jk} = (1-δ)λ₊Ω^dψ̌(Ω(t_j-t_k))`; layer-cake row sum `≤ (1+δ/4)ϱ₊n∫κ((|y|-r_n)₊)`, `= Ω^{-d}(2π)^d{1+o(1)}` by dominated convergence (`(Ωr_n+u)^{d-1} ≤ (1+u)^{d-1}`, Bessel kernel decays exponentially); `(1-δ)(1+δ/4) = 1-3δ/4-δ²/4 < 1-δ/2`; `|∇log ψ| = 2p|u|/(1+|u|²) ≤ p`; Peetre `F(ω)/F(η) ≤ max` of the two ratios (mediant); `f/(f+cλ) ≤ c⁻¹f/(f+λ)` for `c ≤ 1`; high-frequency tail `nB^{d-2γ-2β}N^{d-2γ-2β}` needs `2γ+2β > d`; order `θ → δ, ε → B → A → n`, `ρ₁` depends on `ε` only (`e^{pR/Ω} → 1`). (b): `φ_{λϱ} ≥ λφ_ϱ` (`λ ≤ 1`); the part over `D∖∪Q_i` is in fact `≤ ηJ/2`; `eq:pd-r` from `x/(x+y)` monotonicity and `ν_{ik}` within `o(1/n)` of `σ²‖χ‖²/(nρ_{i±})` (`‖∇g_{ik}‖ ≤ CMN`, `r_nMN → 0`); `‖H_i‖² ≤ L^d supχ²|b|² = Γ‖χ‖²|b|²` (orthogonality on `x_i+Q_L`, `Λ = (2π/L)ℤ^d`); Gram ratio `≤ ρ_{i+}/ρ_{i-} ≤ 1+η`; `(x+y)² ≥ (1-η)x² - η⁻¹y²` (`= (√ηx + y/√η)² ≥ 0` after rearranging); `(1-η)L^d ≤ ∫χ²/supχ² ≤ L^d`; constant `(1-η)²(1+η)^{-3}`; order `η → M, K₀, K₁, L, χ (fix I₀) → R → ρ₀ → n`. `lem:pd-weights`: `u_t(x) = N_x⁻¹P((t-x)/r)ᵀG_x⁻¹P(0)` (Lemma `lem:nllpr`), `nρ(t)w_t → (G_oe₀)ᵀG_o⁻¹e₀ = 1`, `|𝒦(x,y)| ≤ Cn⁻¹r^{-d}1{|x-y| ≤ 2r}`, the gradient term `Cr/(nr^d)·|B_{2r}|‖g‖‖∇g'‖`. `lem:pd-gram`: `χ_iχ_j ≡ 0` for `i ≠ j` (supports in open cubes), symbol of the Laurent operator `L^dχ²_per ≤ L^d supχ²`; Schur split as stated. (c): `‖Δ(I-J)Δ‖ ≤ θ‖X‖ ≤ θ tr X ≤ 2qθ`. (d): jittered (`#cells meeting B ≤ |B_{r+√dh}|/h^d`) and i.i.d. (Chernoff/Bernstein over `Z_n`; the annulus count has mean `≤ Cεμ`, failure `e^{-cεμ}`, still summable). `prop:densitycounter` is consistent with `prop:density`: for every admissible `r_n ≤ n^{-1/d+o(1)}` a ball of radius `r_n` at a stack point of `D₂` holds `≍ ns_n^d ≫ n r_n^d` points, so (E1) and (E2) both fail (also with the distinct-location version, points within `1/n ≪ r_n`), and it contradicts only (b) (it is consistent with (a)); its internal steps (`(Σ⁻¹)_{ii} ⪰ Σ_ii⁻¹`, rank bound `m_n`, `I/J ≤ C_*θ` ⇒ entries `≤ -1`, `≤ -½` for `C_*θ < ½`) check.
- 39i, Lean: `hSchur` of `P2_density_upper` is now derived: `P2_density_hSchur` (`MLEJets/DensitySchur.lean`; with `P2_density_rowsum`, `P2_density_schur_noise`, `P2_density_hSchur_of_noise`) from the ball counts at radius `r_n` and `Ω_nr_n → 0`, by a direct covering argument instead of integration by parts (`κ(|x-t_k|)|B_r| ≤ ∫_{B(t_k,r)}κ((|y-x|-r)₊)`, summed: general `GaussianLean.radial_sum_mul_ball_le`, `count_ball_mul_le` = `eq:pd-balls`, Loewner Schur test `posSemidef_smul_one_sub_of_rowsum`, `GaussianLean/Covering/BallCountSchur.lean`; `lintegral_comp_smul_addHaar`, `tendsto_lintegral_radial_shift`, `GaussianLean/Covering/RadialShiftLimit.lean`). Remaining inputs of that step: `Σ_e ⪰ 0` (Bochner) and the Matérn profile facts (`κ` antitone, continuous, `∫κ((|y|-1)₊) < ∞`, `∫κ(|y|) = (2π)^d`). `lem:pd-weights` `ε_n` identity: `P2_pd_weights_eps` (`MLEJets/DensityWeights.lean`). Still open for `prop:density`: `hrep`, `hlo`, `hhi`, `hv`, `hdisp` (with `lem:pd-gram`, `eq:pd-AA`, `nρ(t)w_t → 1`), (d). Row stays C.
- 39j, paper audit of H11 (D16: `prop:nuisbias`, `supp/part3.tex` l.540-562 and proof l.640-655; uses in `supp/semipar.tex` l.37, l.116, `supp/coverage.tex` l.63; not used in the main text `sections/`). **No paper error found.**
  Hand derivations. (a) `E₀∂_vℓ = ½tr(Σ*⁻¹∂Σ*Σ*⁻¹(Σ₀-Σ*))`, `Q* = Φ*Σ*^{-1/2}`, `Q*Q*ᵀ = Π*`: correct. (b) Quantifiers: `ε` and `δ ≤ 1/2` are fixed first, then `χ` (with `(∫χ)²/∫χ² ≥ |D|-ε`), then `ρ = max(ρ₀(ε), ρ(ε,δ,χ))`, then `h ≤ h₀(ε,δ,ρ)`. The error is `≤ C(ε+δ)∫m + K(ρ)` with `K(ρ) ≤ C(C₀+c_D)ρ^d` finite and independent of `h`. In-passing claims all hold: `|r*_h| ≤ Cm_{γ'}` (pc-symb(c) divided by `f_{*,h}`); on the shell `|ω| ≥ |ω|_∞ ≥ (1-δ)π/h`, so `m ≤ Ch^{γ'}`; shell volume `≤ dδ(2π/h)^d`; `∫_{C_h}m_{γ'} ≥ ch^{γ'-d}` for every `γ'` (for `γ' > d` because the integral is `≥ c`); `(∫χ)²/∫χ² ≤ |supp χ| ≤ |D|`, so the lower bound never exceeds `c_D`; `â^ω(ω) = Σ_qχ̂(2πq/h) = ∫χ + O(h^M)`; lem:taper(1) uses only `k ∈ C_h^δ`, `|k| ≥ ρ`. "o(∫m)+O(1)": if `∫m → ∞` (`γ' ≤ d`) the bound gives `o(∫m)`, and if `γ' > d` the whole error is `O(1)` trivially (`|∫r(Π-c_D)| ≤ C∫m`). Remark: the orders `h^{γ'-d/2}`, `h^{d/2}log(1/h)` and `O(h^{d/2})` check (`Δ_{ττ} = (2/n)^{1/2}(1+o(1))`, `n = |D|h^{-d}`). The folded `r*_h ≥ cm` on `C_h ∩ {|ω| ≥ A}` follows from global constant sign and `f*/f*_h ≥ c`. Matérn `d=2` constant `(2|D|)^{1/2}β(α*²-α₀²)h log(1/h)/(4π)` re-derived. Numerics recomputed (scratch `nb.py`, `m=40`, `α₀=4`, `α*=6`, `e^{-α|t|}/α`): leading term 0.3114, exact `(tr(Σ*⁻¹Σ₀)-n)/(2n)^{1/2}` = 0.3708, matching the paper's 0.31 and 0.37. `τ̂-τ₀ = log{1+(2/n)^{1/2}Z̄}` exactly, and the bias is `EZ̄ + O(n^{-1/2})` sd. semipar Remark (i): the proof of (b) uses `γ' > d/2` nowhere, so the order `h^{γ-d/2}` for `γ ≤ d/2` holds.
- 39j, wording (optional, no mathematical fix): (W1) rem:nuisfinite, "Proposition (b) bounds the rate in Theorem nuislan(c) from below": this holds in `L¹` (`E|Z(η*)-Z(η₀)| ≥ |EZ(η*)|`, since `EZ(η₀) = 0`), not for convergence in probability. Suggest "bounds the `L¹` rate". (W2) The closed form `τ̂-τ₀ = log{…}` assumes `τ` is unconstrained. Under `ass:J` `Θ` is a compact box, and then it holds only on the event that the maximiser is interior, which has probability `→ 1`. (W3) Upper bound: the paper's `Π ≤ (1+ε)c_D` is multiplicative, the Lean form `≤ c_D + ε` is additive, and the two are equivalent after rescaling `ε`.
- 39j, Lean: `MLEJets/NuisBiasChr.lean` (3 theorems). `P3_nuisbias_hChr_of_parts` derives the named input `hChr` of `P3_prop_nuisbias_b` from the four estimates of the proof: the upper Christoffel bound `∀ε ∃ρ₀ ∀ρ≥ρ₀`, eventually; the taper lower bound `∀ε ∀δ ∃ρ₁ ∀ρ≥ρ₁` on `C_h^δ`, eventually; the shell mass `≤ C_sδ∑mλ` for `δ ≤ 1/2`; and the low-frequency mass `≤ K(ρ)` for each fixed `ρ`. The choices are `δ = min(ε/(C_s+1),1/2)`, `ρ = max ρ₀ ρ₁` and `K_ε = K(ρ)`. `P3_nuisbias_shell_mass` proves the shell estimate from `m ≤ C_mh^{γ'}`, volume `≤ C_vδh^{-d}` and `∑mλ ≥ c_Mh^{γ'-d}`. `P3_prop_nuisbias_b_of_parts` is (b) with `hChr` replaced by these parts. Remaining for D16: the four parts themselves as facts about `Π*` on grids (`lem:christoffel`, `lem:taper`(1) at `k = ω`, cell volume counts), the (c2) bounds. No row moves.
- 39k, Lean (gap M1, Part 3): `thm:grid`(b), `cor:adaptive`(b),(c), `thm:indep`(a),(b) restated without `hac` on `P3FoldModelABH` (`MLEJets/Bridge/P3GridBPaperH.lean`): `P3_thm_grid_b_paper_H`, `P3_cor_adaptive_paper_H`, `P3_thm_indep_paper_H`; transfer between nuisance values only through contiguity of the stage-`n` grid-data laws (`expand_transfer_stat_from`), estimators assumed to be statistics of the grid data (`IsStageStat`). `thm:grid`(d) without `hac` is `P3_thm_onestep_nuis_paper` (38l). The old `hac` statements (`P3_thm_grid_b/d_paper*`, `P3_thm_indep_paper`, `P3_cor_adaptive` via `p3LkMain_of_paperHyps`) were vacuous for `η ≠ η₀`.
- 39k, remaining in M1: Matérn instances for `cor:matern`, `cor:onestepmatern`, `cor:onestepdle3`; Hájek–Le Cam step of `cor:adaptive`(a); `thm:indep`(c); Part 2 concrete model (M4).
- 39k, Lean (gap M1, Part 2): `thm:part2`(b), `prop:nlbeta`(a),(b) restated without `hcont` (`MLEJets/Bridge/P2NoContPaper.lean`: `P2_thm_part2_b_paper_noCont`, `P2_prop_nlbeta_ab_paper_noCont`); `hcont` was used only for the transfer conjunct of field `c`, now replaced by `P2IsCovModel.expand_transfer_data` for estimators that are measurable functions of the stage data. Remaining: `p2LkMain_of_paperHyps` (the full `P2LkMain` bundle, whose field `c` keeps the unconditional transfer and so `hcont`) and a concrete Part 2 model (M4).

