import MLEJets.Bridge.ConcreteP3Atoms
import GaussianLean.Lattice.FoldingEuclid

/-!
# Part 3 elementary inputs: E1 (`P3PcFactsHyp`), E3 (`P3DensU`, `P3PcUnifDens`), `hL2`, `P3PaperHyp0`

Paper: `supp/part3.tex` (Assumptions A–B, `lem:pc-facts`, `lem:pc-symb`), `supp/tool_trace.tex` (`lem:fold`,
`lem:christoffel`). The general results are in `GaussianLean.Lattice.FoldingEuclid`; here the paper's instances.

* **E1** `P3PcFactsHyp` for `F_h = f_h` (`p3PcFactsHyp_foldE`): `lem:pc-facts` with `F = f_h` for a single density with
  `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`, `s > d`, `|∇_ω f| ≤ A(1+|ω|)^{-1} f` ("for instance ... `F = f_h` for a single
  density ..., Lemma `lem:fold`"); the Euclidean form of these hypotheses, as in the paper, in
  `p3PcFactsHyp_foldE_euclid`.
* **E3** `P3DensU` from Assumptions A–B uniformly on `Θ'` (Euclidean norms, as in the paper) along a local
  parametrization `θ(n,u,η)` that stays in `Θ'` on `𝒰ₙ × H` (`p3DensU_of_assAB`); `P3PcUnifDens` likewise
  (`p3PcUnifDens_of_assAB`), with `θ(n,u,η*) ∈ Θ'` for `|u| ≤ T` eventually in `n`, as in the paper.
* **`hL2`** (`s_a ∈ L²(C_h)`, used by `infoLink_toGrid` for `thm:info`/`thm:infoS`): discharged from `AssAB` at `η₀`
  (`P3DensB`, `γ_a ≥ 0`) and measurability of `f`, `∂_af` (Assumption A: `f_θ` continuous; (B2): `∂_jf_θ` is `C¹`)
  (`memL2_p3Sym_of_densB`); `P3_thm_info_concrete_meas`, `P3_thm_info_concrete_norm_meas` restate `thm:info` without it.
* **`P3PaperHyp0`** (open part of L5) for the concrete model and the atoms `finAtoms`: whitening and representation
  from `P3FinHyps`, the derivative `∂_{u_a}Σₙ = Δₙₐ Σ'ₐ` from the covariance data, and `LocalM` from the grid route
  (`localM_of_rep`, i.e. `lem:pc-local`) (`p3PaperHyp0_of_finHyps`, `p3PaperHyp0_of_grid`).

All class 1.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {d q r : ℕ}

/-! ### E1: `P3PcFactsHyp` for the folded density -/

/-- **E1: the hypotheses of `lem:pc-facts` for `F_h = f_h`** (`lem:fold`(1),(3) transferred to `EuclideanSpace`):
for `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `s > d`, `f` measurable and differentiable with `‖∇f‖ ≤ A w_1 f`, the
Euclidean folding `F_h = foldE h f` satisfies `P3PcFactsHyp` with `C_F = C₁/c`, `M = s`, `C_g = max 1 √d · A`. -/
theorem p3PcFactsHyp_foldE {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f)
    (hf : ∀ η, HasFDerivAt f (f' η) η) (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f η) :
    P3PcFactsHyp (fun h => foldE (d := d) h f) (foldOneConst C s d / c) s (max 1 √d * A) := by
  obtain ⟨hpos, hm, hratio, hg⟩ := gridFacts_foldE hc hlo hhi hs hA hmeas hf hf'
  have hC : 0 ≤ C := by
    have := (le_trans (by positivity) (hlo 0)).trans (hhi 0); simp at this; linarith
  exact ⟨div_nonneg (foldOneConst_nonneg hC) hc.le, hpos, hm, hratio, hg⟩

/-- **E1 in the paper's Euclidean form**: `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}` and `|∇_ω f| ≤ A(1+|ω|)^{-1}f` with the
Euclidean norm `|ω| = ‖toLp ω‖` (Assumption A and the gradient bound of Assumption B / `ass:scorebounds` at the
base point). The constants become `c' = c(max 1 √d)^{-s}`, `C_F = C₁/c'`, `C_g = max 1 √d · A`. -/
theorem p3PcFactsHyp_foldE_euclid {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖)⁻¹ * f η) :
    P3PcFactsHyp (fun h => foldE (d := d) h f) (foldOneConst C s d / (c * (max 1 √d) ^ (-s))) s
      (max 1 √d * A) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  obtain ⟨hlo', hhi'⟩ := supBounds_of_euclid hc.le hs0 hlo hhi
  have hc' : 0 < c * (max 1 √d) ^ (-s) := mul_pos hc (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  refine p3PcFactsHyp_foldE hc' hlo' hhi' hs hA hmeas hf fun η => (hf' η).trans ?_
  have hf0 : 0 ≤ f η := le_trans (by positivity) (hlo η)
  have hw : (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖)⁻¹ ≤ wEnv 1 η := by
    unfold wEnv
    rw [rpow_neg_one]
    have : ‖η‖ ≤ ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖ := by
      simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))
    exact inv_anti₀ (by positivity) (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hA) hf0

/-! ### E3: `P3DensU`, `P3PcUnifDens` from Assumptions A–B -/

/-- **Assumptions A and (B1) uniformly on a parameter set `Θ'`, in the paper's Euclidean norm**
(`supp/part3.tex`, `ass:A`, `ass:B`; with a nuisance, the same bounds on `Θ' × H'`): for `θ ∈ Θ'`,
`c(1+|ω|)^{-s} ≤ f_θ(ω) ≤ C(1+|ω|)^{-s}` (`s = 2β > d`), `|∂_af_θ| ≤ A w_{γ_a} f_θ`,
`|∂_a∂_bf_θ| ≤ A w_{γ_a} w_{γ_b} f_θ`, `w_γ(ω) = (1+|ω|)^{-γ}`, `γ_a ≥ 0`. -/
structure P3AssABEuclid {P : Type*} (Θ' : Set P) (fθ : P → (Fin d → ℝ) → ℝ) (dθ : P → Fin q → (Fin d → ℝ) → ℝ)
    (d2θ : P → Fin q → Fin q → (Fin d → ℝ) → ℝ) (γ : Fin q → ℝ) (c C A s : ℝ) : Prop where
  c_pos : 0 < c
  A_nonneg : 0 ≤ A
  s_gt : (d : ℝ) < s
  γ_nonneg : ∀ a, 0 ≤ γ a
  lo : ∀ θ ∈ Θ', ∀ ω, c * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-s) ≤ fθ θ ω
  hi : ∀ θ ∈ Θ', ∀ ω, fθ θ ω ≤ C * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-s)
  d1 : ∀ θ ∈ Θ', ∀ a ω, |dθ θ a ω| ≤ A * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ a) * fθ θ ω
  d2 : ∀ θ ∈ Θ', ∀ a b ω, |d2θ θ a b ω| ≤
    A * ((1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ a) *
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ b)) * fθ θ ω

/-- The Euclidean weight is below the sup-norm weight: `(1+|ω|₂)^{-γ} ≤ w_γ(ω)` (`γ ≥ 0`). -/
lemma euclidW_le_wEnv {γ : ℝ} (hγ : 0 ≤ γ) (ω : Fin d → ℝ) :
    (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ) ≤ wEnv γ ω := by
  unfold wEnv
  have : ‖ω‖ ≤ ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ := by
    simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))
  exact rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- **E3: `P3DensU` from Assumptions A–B** along a local parametrization `θ(n,u,η)` (`θ₀ + Δₙu` with nuisance `η`)
that stays in `Θ'` on `𝒰ₙ × H`, with base density `f_{θ₀}` (`θ₀ ∈ Θ'`): constants `c' = c(max 1 √d)^{-s}`, `C`, `A`,
`s` (the sup-norm forms of the paper's Euclidean bounds). -/
theorem p3DensU_of_assAB {P N : Type*} {Θ' : Set P} {fθ : P → (Fin d → ℝ) → ℝ} {dθ : P → Fin q → (Fin d → ℝ) → ℝ}
    {d2θ : P → Fin q → Fin q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C A s : ℝ}
    (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) (θ : ℕ → (Fin q → ℝ) → N → P) (θ₀ : P) (hθ₀ : θ₀ ∈ Θ')
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (hθ : ∀ n, ∀ u ∈ 𝒰 n, ∀ e ∈ H, θ n u e ∈ Θ') :
    P3DensU (fun n u e => fθ (θ n u e)) (fun n u e a => dθ (θ n u e) a) (fun n u e a b => d2θ (θ n u e) a b)
      (fun _ => fθ θ₀) γ 𝒰 H (c * (max 1 √d) ^ (-s)) C A s := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hAB.s_gt.le
  have sb := fun (t : P) (ht : t ∈ Θ') => supBounds_of_euclid hAB.c_pos.le hs0 (hAB.lo t ht) (hAB.hi t ht)
  have hf0 : ∀ t ∈ Θ', ∀ ω, 0 ≤ fθ t ω := fun t ht ω =>
    le_trans (by have := hAB.c_pos; positivity) (hAB.lo t ht ω)
  refine ⟨mul_pos hAB.c_pos (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _), hAB.A_nonneg,
    hAB.s_gt, hAB.γ_nonneg, fun _ ω => (sb θ₀ hθ₀).1 ω, fun _ ω => (sb θ₀ hθ₀).2 ω,
    fun n u hu e he ω => (sb _ (hθ n u hu e he)).1 ω, fun n u hu e he ω => (sb _ (hθ n u hu e he)).2 ω,
    fun n u hu e he a ω => ?_, fun n u hu e he a b ω => ?_⟩
  · refine (hAB.d1 _ (hθ n u hu e he) a ω).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (euclidW_le_wEnv (hAB.γ_nonneg a) ω)
      hAB.A_nonneg) (hf0 _ (hθ n u hu e he) ω)
  · refine (hAB.d2 _ (hθ n u hu e he) a b ω).trans ?_
    have hw : (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ a) *
        (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ b) ≤ wEnv (γ a + γ b) ω := by
      rw [← rpow_add (by positivity), show -γ a + -γ b = -(γ a + γ b) by ring]
      exact euclidW_le_wEnv (add_nonneg (hAB.γ_nonneg a) (hAB.γ_nonneg b)) ω
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hAB.A_nonneg) (hf0 _ (hθ n u hu e he) ω)

/-- **E3: `P3PcUnifDens` from Assumptions A–B**, for the parametrization `θ(n,u,η*)` with `θ(n,0,η*) = θ₀ ∈ Θ'`.
The premise `hθ` is asked only eventually in `n` (`θ₀ + Δₙu ∈ Θ'` for large `n`, as in the paper);
`P3PcUnifDens` asks the bounds at `θ_u` only for `n ≥ N(T)` (round-26 merge). -/
theorem p3PcUnifDens_of_assAB {P : Type*} {Θ' : Set P} {fθ : P → (Fin d → ℝ) → ℝ}
    {dθ : P → Fin q → (Fin d → ℝ) → ℝ} {d2θ : P → Fin q → Fin q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C A s : ℝ}
    (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) (θ : ℕ → (Fin q → ℝ) → P3Vec r → P) (ηs : P3Vec r)
    (h0 : ∀ n, θ n 0 ηs ∈ Θ') (h00 : ∀ n, θ n 0 ηs = θ 0 0 ηs)
    (hθ : ∀ T : ℝ, ∀ᶠ n in Filter.atTop, ∀ u ∈ Metric.closedBall (0 : Fin q → ℝ) T, θ n u ηs ∈ Θ') :
    P3PcUnifDens (fun n u e => fθ (θ n u e)) (fun n u e a => dθ (θ n u e) a)
      (fun n u e a b => d2θ (θ n u e) a b) γ ηs := by
  intro T
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hθ T)
  have hD := p3DensU_of_assAB hAB θ (θ 0 0 ηs) (h0 0)
    (fun n => {u | N ≤ n ∧ u ∈ Metric.closedBall (0 : Fin q → ℝ) T}) {ηs}
    (fun n u hu e he => by rw [Set.mem_singleton_iff.1 he]; exact hN n hu.1 u hu.2)
  refine ⟨c * (max 1 √d) ^ (-s), C, A, s, N, ?_⟩
  have e : (fun n => fθ (θ n 0 ηs)) = fun _ => fθ (θ 0 0 ηs) := funext fun n => by rw [h00 n]
  show P3DensU _ _ _ (fun n => fθ (θ n 0 ηs)) _ _ _ _ _ _ _
  rw [e]; exact hD

/-! ### `hL2`: the folded symbols are in `L²(C_h)` -/

-- `volume_gridCube_ne_top`: `MLEJets.volume_gridCube_ne_top` (`MLEJets/GridEnvelopes`; round-26 merge).

/-- **`hL2` discharged**: under (B1) at the truth (`P3DensB f g g' γ s`, `γ_a ≥ 0`) with `f`, `g_a` measurable
(Assumption A: `f_θ` continuous; (B2): `∂_jf_θ` continuous), the folded symbols `s_a = (g_a)_h / f_h` are bounded by
`A C₁/c` and lie in `L²(C_h)` for `0 < h ≤ 1`. -/
theorem memL2_p3Sym_of_densB {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ}
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ : Fin q → ℝ} {s : ℝ} (hB : P3DensB f g g' γ s)
    (hγ : ∀ a, 0 ≤ γ a) (hf : Measurable f) (hg : ∀ a, Measurable (g a)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) :
    ∀ n a, MemLp (p3Sym h f g n a) 2 (volume.restrict (gridCube (d := d) (h n) 0)) := by
  obtain ⟨c, C, A, hc, hA, hs, hlo, hhi, hga⟩ := hB
  intro n a
  exact memLp_two_foldSum_div hc hlo hhi hs (hγ a) (hh n) (hh1 n) hA (hga a).2.1 hf (hg a)
    (MLEJets.volume_gridCube_ne_top (h n) 0)

section ConcreteInfo

variable (D : P3CovData q r)

/-- **`thm:info` on the concrete model and grid without `hL2`**: as `P3_thm_info_concrete`, with `s_a ∈ L²(C_h)`
derived from `AssAB` at `η₀` and measurability of `f`, `∂_af` (`memL2_p3Sym_of_densB`). Remaining: `P3PcInfoInput`
(D7), `normJ`. -/
theorem P3_thm_info_concrete_meas (Aₜ : P3Atoms q r D.N) (G : P3GridData (D.toModel Aₜ) d)
    (hfm : Measurable G.f) (hgm : ∀ a, Measurable (G.g a))
    (hin : (∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a)) (fun n => (D.toModel Aₜ).Δ n a) G.A) →
      P3PcSymbA G.h G.f G.g (G.gω (D.toModel Aₜ).η0) G.γ G.s →
      P3PcInfoInput G.h G.f G.g G.γ (D.toModel Aₜ).Δ (N := (D.toModel Aₜ).N) (fun n u => D.Sig n u D.η0)
        (fun n a => D.dSig n D.η0 a) G.cD)
    (hnorm : G.toGrid.normJ) (hA : G.toGrid.AssAB (D.toModel Aₜ).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((D.toModel Aₜ).Δ n)
      ((D.toModel Aₜ).Info n 0 (D.toModel Aₜ).η0 - G.toGrid.Jw n 0 (D.toModel Aₜ).η0)) atTop (𝓝 0) :=
  P3_thm_info_concrete D Aₜ G (memL2_p3Sym_of_densB hA.2 G.hγ hfm hgm G.hh G.hh1) hin hnorm hA hC1

/-- **`thm:info` with the norming `Δ_{h,aa} = J_{h,aa}^{-1/2}` without `hL2`** (as `P3_thm_info_concrete_norm`);
remaining: `P3PcInfoInput` (D7). -/
theorem P3_thm_info_concrete_norm_meas (Aₜ : P3Atoms q r D.N) (G : P3GridData (D.toModel Aₜ) d)
    (hΔ : ∀ n a, D.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hfm : Measurable G.f) (hgm : ∀ a, Measurable (G.g a))
    (hin : (∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a)) (fun n => (D.toModel Aₜ).Δ n a) G.A) →
      P3PcSymbA G.h G.f G.g (G.gω (D.toModel Aₜ).η0) G.γ G.s →
      P3PcInfoInput G.h G.f G.g G.γ (D.toModel Aₜ).Δ (N := (D.toModel Aₜ).N) (fun n u => D.Sig n u D.η0)
        (fun n a => D.dSig n D.η0 a) G.cD)
    (hA : G.toGrid.AssAB (D.toModel Aₜ).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((D.toModel Aₜ).Δ n)
      ((D.toModel Aₜ).Info n 0 (D.toModel Aₜ).η0 - G.toGrid.Jw n 0 (D.toModel Aₜ).η0)) atTop (𝓝 0) :=
  P3CovData.P3_thm_info_concrete_norm (D := D) Aₜ G hΔ (memL2_p3Sym_of_densB hA.2 G.hγ hfm hgm G.hh G.hh1) hin hA hC1

end ConcreteInfo

/-! ### `P3PaperHyp0` for the concrete model and the built atoms -/

section PaperHyp0

variable {D : P3CovData q r} {F : FinRep q (P3Vec r) D.N} {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
  {w : ℝ → ℝ} {lam : ∀ n, Fin (F.K n) → ℝ} {𝒰₀ : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}

/-- **`P3PaperHyp0` for the concrete model** (open part of link L5): the whitening `VVᵀ = Σ₀` and the representation
`V⁻¹Σ_uV⁻ᵀ = I + Φᵀdiag(r_u)Φ` from `P3FinHyps`, the derivative `∂_{u_a}Σₙ|₀ = Δₙₐ Σ'ₐ` from the covariance data,
and the local hypotheses `LocalM` (given; from the grid route by `localM_of_rep`, see `p3PaperHyp0_of_grid`). -/
theorem p3PaperHyp0_of_finHyps (Aₜ : P3Atoms q r D.N) (hF : D.P3FinHyps F V w lam 𝒰₀ H₀) (hloc : F.LocalM) :
    P3PaperHyp0 (D.toModel Aₜ) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) F V where
  η₀_eq := hF.η₀_eq
  whitens n := by
    obtain ⟨h1, h2, -⟩ := hF.whitens n
    refine ⟨h1, h2.trans ?_⟩
    show D.Sig n (WithLp.toLp 2 0) F.η₀ = D.Sig n 0 D.η0
    rw [hF.η₀_eq]; rfl
  rep n u := by
    obtain ⟨-, -, h3⟩ := hF.whitens n
    have := h3 u F.η₀
    rw [hF.η₀_eq] at this ⊢
    exact this
  deriv n a := by
    have := D.toCovData_isDeriv n D.η0 a
    exact this
  loc := hloc

/-- **`P3PaperHyp0` from the finite-form hypotheses and the grid inputs of `lem:pc-local`**: `LocalM` by
`localM_of_rep` (structural part `P3GridRep`, `P3ChristDesign`, `P3PcFactsHyp`, envelope systems, `P3PcLocalSymb`). -/
theorem p3PaperHyp0_of_grid (Aₜ : P3Atoms q r D.N) (hF : D.P3FinHyps F V w lam 𝒰₀ H₀)
    {h : ℕ → ℝ} {γ : Fin q → ℝ} {Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)}
    {lam' : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ} {Δ : ℕ → Fin q → ℝ} {Dd : Set (EuclideanSpace ℝ (Fin d))}
    {rc Cd CF Mx Cg Aex : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
    (RL : P3GridRep F h γ Fh Tg node lam' Cs Δ) (hdes : P3ChristDesign Fh h Tg Dd rc Cd)
    (hPF : P3PcFactsHyp Fh CF Mx Cg) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => Δ n a) Aex)
    (hΔ0 : ∀ n a, 0 ≤ Δ n a) (hsymb : P3PcLocalSymb F Δ h γ node Cs 𝒰) :
    P3PaperHyp0 (D.toModel Aₜ) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) F V :=
  p3PaperHyp0_of_finHyps Aₜ hF (localM_of_rep RL hdes hPF hh hh1 hES hΔ0 hsymb)

end PaperHyp0

end MLEJets.Bridge
