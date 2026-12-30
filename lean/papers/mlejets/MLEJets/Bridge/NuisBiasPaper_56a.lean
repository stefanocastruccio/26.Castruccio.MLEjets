import MLEJets.Bridge.NuisBiasModel_56a

/-!
# `prop:nuisbias` (paper statement)

See `NuisBiasModel_56a.lean` for the setting.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.ShellEnvelope ProbabilityTheory Asymptotics
open MLEJets.NuisBiasFull MLEJets.NuisBiasPaper
open scoped InnerProductSpace

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma trace_smul_mid_56a {n : ℕ} (S D R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (S⁻¹ * (c • D) * S⁻¹ * R).trace = c * (S⁻¹ * D * S⁻¹ * R).trace := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

lemma hasDerivAt_affine_56a {n : ℕ} (S D : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => S + t • D) D 0 := by
  open scoped Matrix.Norms.L2Operator in
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add S

namespace P3FoldModelABH

/-- A free log-scale: `f_{ϑ,η} = e^{ϑ_j}g_{ϑ,η}` with `g` not depending on `ϑ_j`. Then `∂_jf = f`. -/
lemma dθ_eq_of_logScale_56a (M : P3FoldModelABH q r d) {j : Fin q} {g : P3Vec q → P3Vec r → (Fin d → ℝ) → ℝ}
    (hfg : ∀ ϑ ∈ M.U, ∀ e ∈ M.H, ∀ ω, M.fθ (ϑ, e) ω = exp (ϑ j) * g ϑ e ω)
    (hg : ∀ (ϑ : P3Vec q) (t : ℝ) (e : P3Vec r), g (ϑ + t • EuclideanSpace.single j 1) e = g ϑ e)
    {e : P3Vec r} (he : e ∈ M.H) : M.dθ (M.ϑ0, e) j = M.fθ (M.ϑ0, e) := by
  funext ω
  have h1 := M.hdiff (M.ϑ0, e) ⟨M.ϑ0_mem, he⟩ j ω
  have h2 : HasDerivAt (fun τ : ℝ => exp (M.ϑ0 j + τ) * g M.ϑ0 e ω) (M.fθ (M.ϑ0, e) ω) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add (M.ϑ0 j)).exp).mul_const (g M.ϑ0 e ω)
    refine this.congr_deriv ?_
    rw [hfg _ M.ϑ0_mem _ he]; simp
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hc : Continuous fun τ : ℝ => M.ϑ0 + τ • (EuclideanSpace.single j 1 : P3Vec q) := by fun_prop
  have hmem : ∀ᶠ τ : ℝ in 𝓝 0, M.ϑ0 + τ • (EuclideanSpace.single j 1 : P3Vec q) ∈ M.U :=
    hc.continuousAt.eventually_mem (M.U_open.mem_nhds (by simpa using M.ϑ0_mem))
  filter_upwards [hmem] with τ hτ
  have e1 : (M.ϑ0, e) + τ • ((EuclideanSpace.single j 1 : P3Vec q), (0 : P3Vec r)) =
      (M.ϑ0 + τ • (EuclideanSpace.single j 1 : P3Vec q), e) := by ext <;> simp
  rw [e1, hfg _ hτ _ he, hg]
  simp

/-- **`prop:nuisbias` (the score at a wrong nuisance), paper statement.** The grid model `P3FoldModelABH`: Assumptions
A–B on `Θ' × H` (`ass:H`(ii), smoothness known), `ass:H`(i) on `Θ' × H'` (`P3AssHi`), (B2) at `(ϑ₀,e)`, `e ∈ H`
(`hfH`, `hfH'`), spectral densities even, `γ_a ≤ d/2`, the first part of Assumption C at `η₀` (`hC1`), the grid
`G_h = D ∩ hℤ^d`, `h → 0`; `Δ_h = diag(J_h(η₀))^{-1/2}` (`withJNorm`), `Z_h(η*) = P.Z n η*` the model's normalized
score at `(ϑ₀,η*)`, `P.QM η₀ = P_{ϑ₀,η₀}` the truth, `f_{*} = f_{ϑ₀,η*}`, `f_0 = f_{ϑ₀,η₀}`,
`r*_h = f_{0,h}/f_{*,h} - 1`, `s*_a = (∂_af_*)_h/f_{*,h}`. For every `η* ∈ H`, under `P_{ϑ₀,η₀}`:
(a) for every `h` and `u`, `E uᵀZ_h(η*) = ½tr(S*_vΠ*R*Π*)` exactly, `v = Δ_hu`, in `L²(f_{*,h}1_{C_h}dω)`, with `Π*`
the projection onto `K = span{e^{i⟨·,x_j⟩}}`, `S*_v`, `R*` the multiplications by `s*_v = ∑_a v_as*_a` and `r*_h` on
`C_h` (all shown to be well defined; the trace of the finite-rank operator is taken on `K`);
(b) if coordinate `j` is a free log-scale (`f_{ϑ,η} = e^{ϑ_j}g_{ϑ,η}`, `g` free of `ϑ_j`), then
`E Z_{h,j}(η*) = ½Δ_{h,jj}{c_D∫_{C_h}r*_h + o(∫_{C_h}m_{γ'}) + O(1)}`, `c_D = |D|/(2π)^d`;
(c) `E Z_{h,a}(η*) → 0` for every jet coordinate `a`. -/
theorem prop_nuisbias_paper_56a (M : P3FoldModelABH q r d) (hd : 1 ≤ d) (A : P3Atoms q r M.N)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    (heven : ∀ e ∈ M.H, ∀ ω, M.fθ (M.ϑ0, e) (-ω) = M.fθ (M.ϑ0, e) ω)
    {ηs : P3Vec r} (hηs : ηs ∈ M.H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel A
    let fs : ℕ → E → ℝ := fun n => foldE (M.h n) (M.fθ (M.ϑ0, ηs))
    let rs : ℕ → E → ℝ := fun n ω => foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω / fs n ω - 1
    let ss : ℕ → Fin q → E → ℝ := fun n a ω => foldE (M.h n) (M.dθ (M.ϑ0, ηs) a) ω / fs n ω
    let μ : ℕ → Measure E := fun n =>
      volume.withDensity fun ω => ENNReal.ofReal ((Ch (M.h n) : Set E).indicator (fs n) ω)
    (∀ n (u : P3Vec q), Integrable (fun ω => inner ℝ u (P.Z n ηs ω)) (P.QM M.η0) ∧
      ∃ (_ : IsFiniteMeasure (μ n)) (K : Submodule ℝ (Lp ℂ 2 (μ n))) (_ : FiniteDimensional ℝ K) (Ms Mr : ℝ)
        (hsμ : AEStronglyMeasurable ((Ch (M.h n) : Set E).indicator (fun ω => ∑ a, P.Δ n a * u a * ss n a ω)) (μ n))
        (hsB : ∀ᵐ ω ∂(μ n), |(Ch (M.h n) : Set E).indicator (fun ω => ∑ a, P.Δ n a * u a * ss n a ω) ω| ≤ Ms)
        (hrμ : AEStronglyMeasurable ((Ch (M.h n) : Set E).indicator (rs n)) (μ n))
        (hrB : ∀ᵐ ω ∂(μ n), |(Ch (M.h n) : Set E).indicator (rs n) ω| ≤ Mr),
        K = Submodule.span ℝ (Set.range fun j => spectralVec (μ n) (M.h n • zE (M.m n j))) ∧
        ∫ ω, inner ℝ u (P.Z n ηs ω) ∂(P.QM M.η0) =
          (1 / 2) * LinearMap.trace ℝ K ((compression K (mulOp (μ n) hsμ hsB) ∘L
            compression K (mulOp (μ n) hrμ hrB) : K →L[ℝ] K) : K →ₗ[ℝ] K)) ∧
    (∀ (j : Fin q) (g : P3Vec q → P3Vec r → (Fin d → ℝ) → ℝ),
      (∀ ϑ ∈ M.U, ∀ e ∈ M.H, ∀ ω, M.fθ (ϑ, e) ω = exp (ϑ j) * g ϑ e ω) →
      (∀ (ϑ : P3Vec q) (t : ℝ) (e : P3Vec r), g (ϑ + t • EuclideanSpace.single j 1) e = g ϑ e) →
      ∃ e₁ e₂ : ℕ → ℝ, (∀ n, ∫ ω, P.Z n ηs ω j ∂(P.QM M.η0) =
          1 / 2 * P.Δ n j * (cD * (∫ ω in (Ch (M.h n) : Set E), rs n ω) + e₁ n + e₂ n)) ∧
        e₁ =o[atTop] (fun n => ∫ ω in (Ch (M.h n) : Set E), menv γ' ω) ∧ e₂ =O[atTop] (fun _ => (1 : ℝ))) ∧
    (∀ a, Tendsto (fun n => ∫ ω, P.Z n ηs ω a ∂(P.QM M.η0)) atTop (𝓝 0)) := by
  intro cD M' P fs rs ss μ
  set D := M'.toFoldCov.toCovData with hDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hγ' := hJ.γ'_gt
  have hγ0 : 0 ≤ γ' := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have hs0 : (M.ϑ0, ηs) ∈ M.toAB.Θ' := M.ϑ0_mem
  have hdg : (d : ℝ) < M.s := M.hAB.s_gt
  -- two-sided bounds
  have hsb := fun e (he : e ∈ M.H) => supBounds_of_euclid (d := d) M.hAB.c_pos.le
    ((Nat.cast_nonneg d).trans M.hAB.s_gt.le) (M.hAB.lo (M.ϑ0, e) ⟨M.ϑ0_mem, he⟩) (M.hAB.hi (M.ϑ0, e) ⟨M.ϑ0_mem, he⟩)
  set c' := M.c * (max 1 √d) ^ (-M.s) with hc'def
  have hc' : 0 < c' := mul_pos M.hAB.c_pos (rpow_pos_of_pos (by positivity) _)
  have hfm : ∀ e ∈ M.H, Measurable (M.fθ (M.ϑ0, e)) := fun e he => M.fθ_meas _ ⟨M.ϑ0_mem, he⟩
  have hdm : ∀ a, Measurable (M.dθ (M.ϑ0, ηs) a) := M.dθ_meas _ ⟨M.ϑ0_mem, hηs⟩
  have hgrad : ∀ ω, ‖fH ηs ω‖ ≤ Aω * wEnv 1 ω * M.fθ (M.ϑ0, ηs) ω := fun ω => by
    refine (hfH' ηs hηs ω).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hAω)
      ((by positivity : 0 ≤ c' * (1 + ‖ω‖) ^ (-M.s)).trans ((hsb ηs hηs).1 ω)))
    have := euclidW_le_wEnv zero_le_one ω
    rwa [rpow_neg_one] at this
  have hfold : ∀ (g : (Fin d → ℝ) → ℝ), Measurable g → ∀ h, Measurable (foldE (d := d) h g) := fun g hg h =>
    (measurable_foldSum hg h).comp (PiLp.continuous_ofLp 2 _).measurable
  have hfsm : ∀ n, Measurable (fs n) := fun n => hfold _ (hfm ηs hηs) _
  have hpos : ∀ e ∈ M.H, ∀ n (ω : E), 0 < foldE (M.h n) (M.fθ (M.ϑ0, e)) ω := fun e he n ω =>
    foldSum_pos hc' (hsb e he).1 (hsb e he).2 hdg (M.hh n) _
  have hfint : ∀ e ∈ M.H, ∀ n, IntegrableOn (foldE (M.h n) (M.fθ (M.ϑ0, e))) (Ch (M.h n) : Set E) := fun e he n =>
    integrableOn_foldE_of_bounds hc' (hsb e he).1 (hsb e he).2 hdg (hfm e he) (M.hh n) (M.hh1 n)
  have hCh : ∀ n, MeasurableSet (Ch (M.h n) : Set E) := fun n => measurableSet_Ch _
  -- `r*_h`
  obtain ⟨Kr, hKr, hr⟩ := P3_pc_symb_c_value (fun e => M.fθ (M.ϑ0, e)) hJ.convex (fun e => dηfJ (M.ϑ0, e)) hγ0
    hJ.CN_nonneg (hJ.pos _ M.ϑ0_mem) (hJ.hasDeriv_fJ _ M.ϑ0_mem) (hJ.bd_fJ _ M.ϑ0_mem)
    (hJ.H_sub M.η0_mem) (hJ.H_sub hηs) hc' (hsb ηs hηs).1 (hsb ηs hηs).2 hdg
  set rh : ℝ → E → ℝ := fun h ω => foldE h (M.fθ (M.ϑ0, M.η0)) ω / foldE h (M.fθ (M.ϑ0, ηs)) ω - 1 with hrh
  have hrm : ∀ h, Measurable (rh h) := fun h =>
    ((hfold _ (hfm _ M.η0_mem) h).div (hfold _ (hfm _ hηs) h)).sub_const 1
  have hm1 : ∀ ω : E, menv γ' ω ≤ 1 := fun ω => menv_le_one hγ0 ω
  have hrB1 : ∀ n, ∀ ω ∈ (Ch (M.h n) : Set E), |rs n ω| ≤ Kr := fun n ω hω =>
    (hr _ (M.hh n) (M.hh1 n) ω hω).trans (mul_le_of_le_one_right hKr (hm1 ω))
  -- `s*_a`
  set Cb := M.A * (foldOneConst M.C M.s d / c')
  have hssb : ∀ n a (ω : E), |ss n a ω| ≤ Cb * mEnv (M.h n) (M.γ a) (WithLp.ofLp ω) := fun n a ω =>
    fold_value_div_le hc' (hsb ηs hηs).1 (hsb ηs hηs).2 (hsb ηs hηs).1 (hsb ηs hηs).2 hdg (M.hAB.γ_nonneg a)
      (M.hh n) (M.hh1 n) M.hAB.A_nonneg (fun η => (M.hAB.d1 _ ⟨M.ϑ0_mem, hηs⟩ a η).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (euclidW_le_wEnv (M.hAB.γ_nonneg a) η)
          M.hAB.A_nonneg) ((by positivity : 0 ≤ c' * (1 + ‖η‖) ^ (-M.s)).trans ((hsb ηs hηs).1 η)))) _
  have hssm : ∀ n a, Measurable (ss n a) := fun n a => (hfold _ (hdm a) _).div (hfsm n)
  have hCb0 : 0 ≤ Cb := mul_nonneg M.hAB.A_nonneg (div_nonneg M.toAB.foldOneConst_pos.le hc'.le)
  have hssB : ∀ n a (ω : E), |ss n a ω| ≤ Cb := fun n a ω =>
    (hssb n a ω).trans (mul_le_of_le_one_right hCb0 (mEnv_le_one (M.hAB.γ_nonneg a) _))
  -- covariances
  set x : ∀ n, Fin (M.N n) → E := fun n j => M.h n • zE (M.m n j) with hx
  set Sg : ∀ n, (E → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ := fun n w =>
    specCov volume (x n) ((Ch (M.h n) : Set E).indicator w) with hSg
  have hSs : ∀ n, D.Sig n 0 ηs = Sg n (fs n) := fun n => M.sig_zero_56a cD n hηs
  have hS0 : ∀ n, D.Sig n 0 M.η0 = Sg n (foldE (M.h n) (M.fθ (M.ϑ0, M.η0))) := fun n =>
    M.sig_zero_56a cD n M.η0_mem
  have hdS : ∀ n a, D.dSig n ηs a = Sg n (fun ω => ss n a ω * fs n ω) := fun n a => by
    refine (M.dSig_56a cD n hηs a).trans ?_
    show Sg n _ = _
    congr 1; funext ω
    exact (div_mul_cancel₀ _ (hpos ηs hηs n ω).ne').symm
  have hdiff : ∀ n, D.Sig n 0 M.η0 - D.Sig n 0 ηs = Sg n (fun ω => rs n ω * fs n ω) := fun n => by
    rw [hS0, hSs]
    refine (specCov_sub (x n) ((integrable_indicator_iff (hCh n)).2 (hfint _ M.η0_mem n))
      ((integrable_indicator_iff (hCh n)).2 (hfint _ hηs n))).trans ?_
    show specCov volume (x n) _ = specCov volume (x n) _
    congr 1; funext ω
    by_cases hω : ω ∈ (Ch (M.h n) : Set E)
    · simp only [Set.indicator_of_mem hω]
      have := (hpos ηs hηs n ω).ne'
      show _ = (_ / fs n ω - 1) * fs n ω
      rw [sub_mul, div_mul_cancel₀ _ this, one_mul]
    · simp [Set.indicator_of_notMem hω]
  have hEZ : ∀ n a, ∫ ω, P.Z n ηs ω a ∂(P.QM M.η0) = 1 / 2 * (P.Δ n a * ((Sg n (fs n))⁻¹ *
      Sg n (fun ω => ss n a ω * fs n ω) * (Sg n (fs n))⁻¹ * Sg n (fun ω => rs n ω * fs n ω)).trace) := fun n a => by
    refine (D.integral_Z_56a A n ηs M.η0 a).trans ?_
    rw [hdiff, hSs, hdS]
    exact congrArg (1 / 2 * ·) (trace_smul_mid_56a (Sg n (fs n)) _ _ _)
  -- the envelope system
  have hES := P3FoldModelAB.gridEnvSys_paper (M := M') hd hh0 hγd (P3FoldModelAB.withJNorm_Δ hcD hC1) hC1
  have hΔ0 : ∀ a, Tendsto (fun n => P.Δ n a) atTop (𝓝 0) := fun a =>
    tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans (M'.Δ_pos n a), fun b hb =>
      (P3FoldModelAB.Δ_small (M := M') hES a (b / 2) (by positivity)).mono fun n hn =>
        lt_of_le_of_lt hn (by linarith)⟩
  refine ⟨fun n u => ?_, fun j g hfg hg => ?_, fun a => ?_⟩
  · -- (a)
    have hZi := fun a => D.integrable_Z_56a A n ηs M.η0 a
    have hin : ∀ ω, inner ℝ u (P.Z n ηs ω) = ∑ a, u a * P.Z n ηs ω a := fun ω => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
    have hfin : IsFiniteMeasure (μ n) := by
      refine isFiniteMeasure_withDensity_ofReal ?_
      exact ((integrable_indicator_iff (hCh n)).2 (hfint _ hηs n)).2
    have hv : Measurable (fun ω : E => ∑ a, P.Δ n a * u a * ss n a ω) :=
      Finset.measurable_sum _ fun a _ => (hssm n a).const_mul _
    have hsB : ∀ᵐ ω ∂(μ n), |(Ch (M.h n) : Set E).indicator (fun ω => ∑ a, P.Δ n a * u a * ss n a ω) ω| ≤
        ∑ a, |P.Δ n a * u a| * Cb := ae_of_all _ fun ω => by
      by_cases hω : ω ∈ (Ch (M.h n) : Set E)
      · rw [Set.indicator_of_mem hω]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hssB n a ω) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hω, abs_zero]
        exact Finset.sum_nonneg fun a _ => by positivity
    have hrB : ∀ᵐ ω ∂(μ n), |(Ch (M.h n) : Set E).indicator (rs n) ω| ≤ Kr := ae_of_all _ fun ω => by
      by_cases hω : ω ∈ (Ch (M.h n) : Set E)
      · rw [Set.indicator_of_mem hω]; exact hrB1 n ω hω
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact hKr
    have hKfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun j => spectralVec (μ n) (M.h n • zE (M.m n j)))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    refine ⟨?_, hfin, _, hKfd, ∑ a, |P.Δ n a * u a| * Cb, Kr,
      (hv.indicator (hCh n)).aestronglyMeasurable, hsB,
      ((hrm (M.h n)).indicator (hCh n)).aestronglyMeasurable, hrB, rfl, ?_⟩
    · simp_rw [hin]
      exact integrable_finsetSum _ fun a _ => (hZi a).const_mul _
    · -- the trace identity
      set DD : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
        Sg n (fun ω => (∑ a, P.Δ n a * u a * ss n a ω) * fs n ω) with hDD
      have hsum : DD = ∑ a, (P.Δ n a * u a) • Sg n (fun ω => ss n a ω * fs n ω) := by
        simp only [hSg]
        rw [← specCov_finsetSum _ _ _ _ fun a _ => (integrable_indicator_iff (hCh n)).2
          (integrableOn_mul_of_bound (hfint _ hηs n) (hssm n a) (fun ω _ => hssB n a ω))]
        simp only [hDD, hSg]
        congr 1; funext ω
        by_cases hω : ω ∈ (Ch (M.h n) : Set E)
        · simp only [Set.indicator_of_mem hω, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        · simp [Set.indicator_of_notMem hω]
      have hSpd : (Sg n (fs n)).PosDef := hSs n ▸ D.Sig_pd n 0 ηs
      have hS0pd : (Sg n (foldE (M.h n) (M.fθ (M.ϑ0, M.η0)))).PosDef := hS0 n ▸ D.Sig_pd n 0 M.η0
      have hR : Sg n (foldE (M.h n) (M.fθ (M.ϑ0, M.η0))) - Sg n (fs n) = Sg n (fun ω => rs n ω * fs n ω) := by
        have := hdiff n; rw [hS0, hSs] at this; exact this
      have hpath : HasDerivAt (fun t : ℝ => Sg n (fs n) + t • DD) DD 0 :=
        hasDerivAt_affine_56a _ _
      have key := nuis_a_operator (M.hh n) (M.hm n) (F := fs n) (hpos _ hηs n) (hfsm n) (hfint _ hηs n) (μ n) rfl _ rfl
        (hv.indicator (hCh n)).aestronglyMeasurable hsB
        ((hrm (M.h n)).indicator (hCh n)).aestronglyMeasurable hrB hS0pd.posSemidef hR
        (fun t : ℝ => Sg n (fs n) + t • DD) 0 hpath (by simp [hSg, hx])
      refine Eq.trans ?_ key
      rw [Density.integral_deriv_log_mvGaussianPDFReal hpath (by simpa using hSpd) hS0pd.posSemidef]
      simp only [zero_smul, add_zero]
      rw [hR, hsum]
      simp_rw [hin]
      rw [integral_finsetSum _ fun a _ => (hZi a).const_mul _]
      simp_rw [integral_const_mul]
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [trace_smul_mid_56a, hEZ]
      ring
  · -- (b)
    have hdf := M.dθ_eq_of_logScale_56a hfg hg hηs
    have hss1 : ∀ n, (fun ω => ss n j ω * fs n ω) = fs n := fun n => by
      funext ω
      show foldE (M.h n) (M.dθ (M.ϑ0, ηs) j) ω / fs n ω * fs n ω = _
      rw [hdf]; exact div_mul_cancel₀ _ (hpos ηs hηs n ω).ne'
    have hb := nuisbias_seq_b_56a hDd hDd0 hDf hc' (hsb ηs hηs).1 (hsb ηs hηs).2 hdg hAω (hfm ηs hηs)
      (hfH ηs hηs) hgrad (heven ηs hηs) M.hh M.hh1 hh0 M.hm hKr hrm hr hgrid hγ0
    obtain ⟨e₁, e₂, he, h1, h2⟩ := exists_isLittleO_add_isBigO_56a
      (x := fun n => ((Sg n (fs n))⁻¹ * Sg n (fun ω => rs n ω * fs n ω)).trace -
        cD * ∫ ω in (Ch (M.h n) : Set E), rs n ω)
      (y := fun n => ∫ ω in (Ch (M.h n) : Set E), menv γ' ω)
      (fun n => setIntegral_nonneg (hCh n) fun ω _ => by unfold menv; positivity)
      (menv_mass_dichotomy_56a M.hh hh0 hγ0) hb
    refine ⟨e₁, e₂, fun n => ?_, h1, h2⟩
    have hSpd : (Sg n (fs n)).PosDef := hSs n ▸ D.Sig_pd n 0 ηs
    have hinv : (Sg n (fs n))⁻¹ * Sg n (fs n) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hSpd.det_pos.ne')
    rw [hEZ, hss1, hinv, Matrix.one_mul]
    have := he n
    linear_combination (1 / 2 * P.Δ n j) * this
  · -- (c)
    obtain ⟨C2, hC2⟩ := (hES a).e2
    have hc := nuisbias_seq_c_56a hDd hDd0 hc' (hsb ηs hηs).1 (hsb ηs hηs).2 hdg hAω (hfm ηs hηs)
      (hfH ηs hηs) hgrad (heven ηs hηs) M.hh M.hh1 M.hm hKr hrm hr hgrid hγ' (sj := fun n => ss n a)
      (fun n => hssm n a) (fun n ω _ => hssB n a ω) (hΔ0 a) (CΔ := Cb ^ 2 * C2) (fun n => ?_)
    · have := hc.const_mul (1 / 2)
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [hEZ]
    · have hI : ∫ ω in (Ch (M.h n) : Set E), ss n a ω ^ 2 ≤
          Cb ^ 2 * ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 := by
        have h1 : ∫ ω in (Ch (M.h n) : Set E), (Cb * mEnv (M.h n) (M.γ a) (WithLp.ofLp ω)) ^ 2 =
            Cb ^ 2 * ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 := by
          rw [PcLower.Ch_eq_preimage (M.hh n), PcLower.setIntegral_ofLp _
            (fun x => (Cb * mEnv (M.h n) (M.γ a) x) ^ 2), ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun x => by ring)
        rw [← h1]
        have hb : ∀ ω : E, |ss n a ω| ^ 2 ≤ Cb ^ 2 := fun ω => pow_le_pow_left₀ (abs_nonneg _) (hssB n a ω) 2
        have hfv := volume_Ch_ne_top (d := d) (M.h n)
        refine setIntegral_mono_on ?_ ?_ (hCh n) fun ω _ => ?_
        · refine Measure.integrableOn_of_bounded (M := Cb ^ 2) hfv ((hssm n a).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun ω => ?_)
          rw [norm_pow, Real.norm_eq_abs]; exact hb ω
        · refine Measure.integrableOn_of_bounded (M := Cb ^ 2) hfv
            ((((continuous_mEnv _ _).comp (PiLp.continuous_ofLp 2 _)).const_smul Cb).pow 2).aestronglyMeasurable
            (ae_of_all _ fun ω => ?_)
          rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCb0 (mEnv_nonneg _ _ _))]
          exact pow_le_pow_left₀ (mul_nonneg hCb0 (mEnv_nonneg _ _ _))
            (mul_le_of_le_one_right hCb0 (mEnv_le_one (M.hAB.γ_nonneg a) _)) 2
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hssb n a ω) 2
      calc _ ≤ P.Δ n a ^ 2 * (Cb ^ 2 * ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2) :=
            mul_le_mul_of_nonneg_left hI (sq_nonneg _)
        _ = Cb ^ 2 * (P.Δ n a ^ 2 * ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC2 n) (sq_nonneg _)

end P3FoldModelABH

end MLEJets.Bridge
