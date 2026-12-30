import MLEJets.Bridge.P3MleL2Paper
import MLEJets.Bridge.P3L2NuisBase
import MLEJets.Bridge.L2KLLower
import MLEJets.GaussianP3
import AsymptoticStats.ContiguityEigen

/-!
# Part 3: `thm:jointmle`(a), expansion part, on the `L²` route (known smoothness, joint maximisation)

The hypotheses of `sec:lk-hyp` on `𝒰ₙ × H` (not only at `η₀`) for the folded model with atoms `l2AtomsH`:

* `l2RepN_range_all`, `hypF1_l2Spec_H`: (F1) on `𝒰ₙ × H` (Assumption A on `Θ'`, every `η`);
* `hypF2_l2RepN_H`: (F2) on `H`, from (E) at `(u,η)` and `Δₙ → 0`;
* `contig_l2RepN_H`: contiguity of `P_{ϑ₀,η}` and `P_{ϑ₀,η₀}` (laws of the data) for `η ∈ H`, from the
  Hilbert–Schmidt bound `‖E_{0,η}‖²_HS ≤ C` (`L2Rep.trace_sq_sub_le`, Step 2 of `thm:lk-main`(d)) and (F1)
  (`AsymptoticStats.mutContig_multivariateGaussian_one_add_of_eigen`), transported by the whitening factor;
* `P3_thm_jointmle_ML_of_NJH`: every maximiser `(θ̂,η̂)` of the likelihood over `Θ × H₁` (`H₁ ⊆ H` closed nonempty,
  `H` convex) satisfies `Δₙ⁻¹(θ̂-θ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` and, if measurable, `⇒ N(0,Γ⁻¹)`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator
open ProbabilityTheory

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- The two-sided range of `1 + r_{u,η} = f_{u,η,h}/f_{0,η₀,h}` for every `(u,η)` (Assumption A on `Θ'`). -/
lemma l2RepN_range_all (Cs : ℝ) : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ n (u : Fin q → ℝ) (η : P3Vec r) x,
      c ≤ 1 + (M.l2RepN Cs).r n u η x ∧ 1 + (M.l2RepN Cs).r n u η x ≤ C := by
  have hD := p3DensU_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) Set.univ (fun n u _ e _ => M.ptS_mem n _ e)
  have hK := fun n (u : Fin q → ℝ) (η : P3Vec r) (ω : Fin d → ℝ) =>
    fold_ratio_bounds hD.c_pos (hD.lo n u trivial η trivial) (hD.hi n u trivial η trivial)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (M.hh n) (M.hh1 n) ω
  obtain ⟨hf0, hl0, hu0⟩ := hK 0 0 M.η0 0
  have hf := (fold_ratio_bounds hD.c_pos (hD.base_lo 0) (hD.base_hi 0) (hD.lo 0 0 trivial M.η0 trivial)
    (hD.hi 0 0 trivial M.η0 trivial) hD.s_gt (M.hh 0) (M.hh1 0) 0).1
  have hKc := (div_pos hf hf0).trans_le hu0
  have hK0 : 0 < foldOneConst M.C M.s d := by
    have := mul_pos hKc hD.c_pos; rwa [div_mul_cancel₀ _ hD.c_pos.ne'] at this
  refine ⟨_, _, div_pos hD.c_pos hK0, hl0.trans hu0, fun n u η x => ?_⟩
  rw [l2RepN_r, add_sub_cancel]
  obtain ⟨-, hl, hu⟩ := hK n u η (WithLp.ofLp x.1)
  exact ⟨hl, hu⟩

/-- **(F1) on `Sₙ × H`** for the concrete model with spectral atoms read on `M.l2RepN C_s`. -/
theorem hypF1_l2Spec_H (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.toFoldCov.toCovData.N) (Cs : ℝ) (dl : ℕ)
    (Sig : ∀ n, (Fin q → ℝ) → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (S : ℕ → Set (P3Vec q))
    (H : Set (P3Vec r)) :
    (M.toFoldCov.toCovData.toModel
      ((A.withL2Spec (M.l2RepN Cs)).withL2Local (M.l2RepN Cs) dl Sig)).HypF1 S H := by
  obtain ⟨c, C, hc, hcC, hr⟩ := M.l2RepN_range_all (q := q) (r := r) Cs
  obtain ⟨hspec, hnorm⟩ := (M.l2RepN Cs).specOn_of_range (𝒰 := fun _ => Set.univ) (H := H) hcC
    (fun n u η => M.l2RepN_r_meas Cs n u η)
    (Eventually.of_forall fun n u _ η _ => hr n u η)
  refine ⟨c, max C (max (C - 1) (1 - c)), hc, ?_⟩
  filter_upwards [hspec, hnorm] with n hs hn u _ η hη
  have : Nonempty (Fin (M.toFoldCov.toCovData.N n)) := ⟨⟨0, hN n⟩⟩
  have hs' := hs u.ofLp trivial η hη
  refine ⟨le_ciInf fun i => (hs' i).1, ciSup_le fun i => (hs' i).2.trans (le_max_left _ _),
    (hn u.ofLp trivial η hη).trans (le_max_right _ _)⟩

variable {H H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- A point of `𝒰ₙ` (at `η₀`) and `η ∈ H` give a point of `Θ'` in the centred coordinates (Assumption (H)(ii)). -/
lemma mem_Θc_of_calUΘ (hJ : P3AssNJH M M.Uθ H H' γ' CN dηfJ dηdJ) {n : ℕ} {u : P3Vec q} (hu : u ∈ M.calUΘ n)
    {η : P3Vec r} (hη : η ∈ H) : (p3Loc M.θc (M.Δ n) u.ofLp, η) ∈ M.Θc := by
  have h0 : WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u.ofLp) ∈ M.Uθ := by
    show (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u.ofLp), M.η0) ∈ M.Θ'
    rw [← M.pt_toLp, WithLp.toLp_ofLp]; exact hu
  exact hJ.AB _ h0 η hη

/-- **(E) on `𝒰ₙ × H`** for the model with atoms `l2AtomsH`. -/
theorem hypE_l2AtomsH_H (hJ : P3AssNJH M M.Uθ H H' γ' CN dηfJ dηdJ) (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (A : P3Atoms q r M.N) :
    (M.toFoldCov.toCovData.toModel (M.l2AtomsH M.Uθ H' Cs A)).HypE M.calUΘ H :=
  Eventually.of_forall fun _ _ hu η hη =>
    l2RepN_ept (M := M) hB hCs (hJ.AB _ hJ.ϑ0_mem η hη) (mem_Θc_of_calUΘ hJ hu hη)

/-- **(F2) on `H`** for the model with atoms `l2AtomsH`: `|∂_{u_a}r_{u,η}| ≤ C_sΔ_{aa}m_{γ_a} ≤ C_sΔ_{aa}` by (E)
at `(u,η)`, and `Δₙ → 0`. -/
theorem hypF2_l2AtomsH_H (hJ : P3AssNJH M M.Uθ H H' γ' CN dηfJ dηdJ) (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (A : P3Atoms q r M.N)
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ M.calUΘ n)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) :
    (M.toFoldCov.toCovData.toModel (M.l2AtomsH M.Uθ H' Cs A)).HypF2 H := by
  intro T a ε hε
  have hC1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hCs0 : 0 < Cs := lt_of_lt_of_le one_pos hC1
  filter_upwards [hball T, hΔ a (ε / Cs) (div_pos hε hCs0)] with n hb hn u hu η hη
  have hu' : u ∈ M.calUΘ n := hb (by simpa using hu)
  have hE := l2RepN_ept (M := M) hB hCs (hJ.AB _ hJ.ϑ0_mem η hη) (mem_Θc_of_calUΘ hJ hu' hη)
  show ‖l2Mat ((M.l2RepN Cs).ν n) ((M.l2RepN Cs).φ n) ((M.l2RepN Cs).dr n a u.ofLp η)‖ ≤ ε
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have hdm : AEStronglyMeasurable ((M.l2RepN Cs).dr n a u.ofLp η) ((M.l2RepN Cs).ν n) := by
    have e : (M.l2RepN Cs).dr n a u.ofLp η = fun x : E × Fin 2 => M.Δ n a * foldSum (M.h n)
        (M.dθ (M.ptS n (WithLp.toLp 2 u.ofLp) η) a) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) := by
      funext x; exact DrC_single n u.ofLp η x a
    rw [e]
    exact (((measurable_foldSum (M.dθ_meas _ (M.ptS_mem n _ _) a) _).comp hof).const_mul _ |>.div
      ((measurable_foldSum (M.fθ_meas _ M.mem0) _).comp hof)).aestronglyMeasurable
  refine norm_l2Mat_le ((M.l2RepN Cs).ortho n) ⟨hdm, ae_of_all _ fun x => ?_⟩ hε.le
  have h1 := (hE x).2.2.1 a
  have hM : (M.l2RepN Cs).M n a x = Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) := rfl
  have hm1 := mEnv_le_one (h := M.h n) (M.hAB.γ_nonneg a) (WithLp.ofLp x.1)
  have hm0 := mEnv_nonneg (M.h n) (M.γ a) (WithLp.ofLp x.1)
  have hΔ0 := (M.Δ_pos n a).le
  calc |(M.l2RepN Cs).dr n a u.ofLp η x| ≤ (M.l2RepN Cs).M n a x := h1
    _ = Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) := hM
    _ ≤ Cs * (ε / Cs) := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hΔ0 hm1).trans hn) hCs0.le
    _ = ε := by field_simp

/-- **Contiguity of the laws of the data at `(ϑ₀,η)` and `(ϑ₀,η₀)`, `η ∈ H`** (`thm:lk-main`(c3) in the form used by
`P3_expand_of_cov_HS`): whitened by `Σₙ(0,η₀) = WWᵀ`, `Σₙ(0,η) = W(1 + E_{0,η})Wᵀ` with the spectrum of
`1 + E_{0,η}` in `[c,C]` ((F1), Assumption A) and `‖E_{0,η}‖²_HS ≤ C'` (Step 2 of `thm:lk-main`(d): (F5), (N) on
`𝒰ₙ × H`, `H` convex bounded); then `mutContig_multivariateGaussian_one_add_of_eigen` and the linear image. -/
theorem contig_l2AtomsH_H (hJ : P3AssNJH M M.Uθ H H' γ' CN dηfJ dηdJ) (hH : Convex ℝ H) (Cs : ℝ)
    (A : P3Atoms q r M.N)
    (h5 : (M.toFoldCov.toCovData.toModel (M.l2AtomsH M.Uθ H' Cs A)).HypF5)
    (hN : (M.toFoldCov.toCovData.toModel (M.l2AtomsH M.Uθ H' Cs A)).HypN M.calUΘ H)
    {η : P3Vec r} (hη : η ∈ H) :
    P3Contig (fun n => (multivariateGaussian 0 (M.toFoldCov.toCovData.toCovData.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (M.toFoldCov.toCovData.toCovData.Sig n 0
        M.toFoldCov.toCovData.toCovData.η₀)).map WithLp.ofLp) := by
  let R := M.l2RepN Cs
  obtain ⟨w, C₀, d', h5R, hw, hreg, hb, hN1⟩ :=
    l2RepN_nuis_JH hJ Cs (A.withL2Spec R) M.toFoldCov.toCovData.SigU M.calUΘ H h5 hN
  obtain ⟨D, hD⟩ := (hJ.H_compact.isBounded.sub (Bornology.isBounded_singleton (x := M.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - R.η₀‖ ≤ D := fun e he => by
    have := hD (Set.sub_mem_sub he (Set.mem_singleton M.η0))
    show ‖e - M.η0‖ ≤ D
    simpa using this
  obtain ⟨Cd, hCd⟩ := R.trace_sq_sub_le hH hJ.η0_memH hDη h5R hw hreg hb hN1
  have h0mem : ∀ n, (0 : Fin q → ℝ) ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M.calUΘ n} := fun n => by
    show M.pt n (WithLp.toLp 2 0) M.η0 ∈ M.Θ'
    have : (WithLp.toLp 2 (0 : Fin q → ℝ) : P3Vec q) = 0 := rfl
    rw [this, M.pt_zero]; exact M.mem0
  have htr : ∀ᶠ n in atTop, (R.Eη n 0 η * R.Eη n 0 η).trace ≤ Cd := hCd.mono fun n hn => by
    have := hn 0 (h0mem n) η hη
    have e0 : R.Eη n 0 R.η₀ = 0 := R.E_zero n
    rwa [e0, sub_zero] at this
  obtain ⟨c, C, hc, hcC, hr⟩ := M.l2RepN_range_all (q := q) (r := r) Cs
  obtain ⟨hspec, -⟩ := R.specOn_of_range (𝒰 := fun _ => Set.univ) (H := {η}) hcC
    (fun n u e => M.l2RepN_r_meas Cs n u e) (Eventually.of_forall fun n u _ e _ => hr n u e)
  have heig : ∀ᶠ n in atTop, ∀ i,
      c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)).eigenvalues i ∧
        1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)).eigenvalues i ≤ C :=
    hspec.mono fun n hn => hn 0 trivial η rfl
  have hmc := AsymptoticStats.mutContig_multivariateGaussian_one_add_of_eigen (fun n => R.Eη n 0 η)
    (fun n => l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)) hc heig htr
  have hW := l2RepN_whitens (M := M) Cs
  let Sg : ∀ n, P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ := fun n e => M.toFoldCov.toCovData.SigU n 0 e
  have hinv : ∀ n, M.sqrtW n * (M.sqrtW n)⁻¹ = 1 := fun n => Matrix.mul_nonsing_inv _ (hW n).1
  have hinvT : ∀ n, ((M.sqrtW n)⁻¹)ᵀ * (M.sqrtW n)ᵀ = 1 := fun n => by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hSη : ∀ n, M.sqrtW n * (1 + R.Eη n 0 η) * (M.sqrtW n)ᵀ = Sg n η := fun n => by
    rw [← (hW n).2.2 0 η]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ _ (M.sqrtW n)ᵀ, hinvT, Matrix.mul_one]
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (hW n).1
  have hS0 : ∀ n, M.sqrtW n * 1 * (M.sqrtW n)ᵀ = Sg n M.η0 := fun n => by
    rw [Matrix.mul_one]; exact (hW n).2.1
  have hpsd : ∀ n, (1 + R.Eη n 0 η).PosSemidef := fun n => by
    rw [← (hW n).2.2 0 η]
    have h0 : (Sg n η).PosSemidef := (M.toFoldCov.toCovData.Sig_pd n _ η).posSemidef
    have := h0.mul_mul_conjTranspose_same (M.sqrtW n)⁻¹
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  set g : ∀ n, EuclideanSpace ℝ (Fin (M.N n)) → (Fin (M.N n) → ℝ) :=
    fun n => WithLp.ofLp ∘ (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.sqrtW n)) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (PiLp.continuous_ofLp 2 _).measurable.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.sqrtW n)).continuous.measurable
  have emap : ∀ n (S : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ), S.PosSemidef →
      (multivariateGaussian 0 S).map (g n) = (multivariateGaussian 0 (M.sqrtW n * S * (M.sqrtW n)ᵀ)).map WithLp.ofLp :=
    fun n S hS => by
      rw [hg, ← Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.sqrtW n)).continuous.measurable, map_multivariateGaussian S (M.sqrtW n) hS]
  have h1 := p3Contig_map hmc.2 hgm
  have e1 : (fun n => (multivariateGaussian 0 (1 + R.Eη n 0 η)).map (g n)) =
      fun n => (multivariateGaussian 0 (Sg n η)).map WithLp.ofLp :=
    funext fun n => by rw [emap n _ (hpsd n), hSη]
  have e0 : (fun n => (multivariateGaussian 0 (1 : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)).map (g n)) =
      fun n => (multivariateGaussian 0 (Sg n M.η0)).map WithLp.ofLp :=
    funext fun n => by rw [emap n _ Matrix.PosSemidef.one, hS0]
  rw [e1, e0] at h1
  exact h1

/-- (P) for the box `Uₙ = Δₙ⁻¹(Θ-θ₀)`, `𝒰ₙ = Δₙ⁻¹(Θ'-θ₀)` and a nuisance set `H` (compact convex, `η₀ ∈ H`) with
`H₁ ⊆ H` closed nonempty. -/
theorem hypP_box_H (P : P3Model q r) (hη : P.η0 = M.η0) (hconv : Convex ℝ M.Θ')
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) {H H1 : Set (P3Vec r)} (hHc : IsCompact H)
    (hHv : Convex ℝ H) (h0 : M.η0 ∈ H) (h1 : H1 ⊆ H) (h1c : IsClosed H1) (h1n : H1.Nonempty) :
    P.HypP M.calUΘ (M.boxU lo hi) H H1 := by
  have h := hypP_box (M := M) P hη hconv hlo hhi hΘ hΔ
  exact ⟨h.calU_convex, h.calU_ball, h.U_ball, h.U_cubes, hHc, hHv, hη ▸ h0, h1, h1c, h1n⟩

/-- **`thm:jointmle`(a), expansion part (known smoothness, `L²` route), given the joint regularity `P3AssNJH` on
`U' × H'`.** Hypotheses as `P3_thm_mle_ML_of_NJH` (Assumptions A–D, `Θ'` open convex, `Θ` a box with `θ₀`
interior, `Θ × {η₀} ⊆ Θ'`, the design, `h → 0`, `γ_a ≤ d/2`), with the nuisance set `H` of Assumption (H) (`H`
compact convex, `η₀ ∈ H`, `U' × H ⊆ Θ'`, `P3AssNJH` on `U' × H'`, `U' = {θ : (θ,η₀) ∈ Θ'}`) and `H₁ ⊆ H`
closed nonempty; no condition linking the constants (the representation's envelope constant is taken as
`C_s = max(C_b, 1, K_NC_N)`, which only enters the atoms, not the likelihood). Every exact maximiser `(uh, eh)` of the likelihood over `Uₙ × H₁` satisfies
`uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` and, when measurable, `uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_jointmle_ML_of_NJH (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : P3AssNJH M M.Uθ H H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.L (M'.boxU lo hi) H1 uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro M' P
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H' A) hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => P3FoldModelAB.dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ' : P3AssNJH M' M'.Uθ H H' γ' CN dηfJ dηdJ := { hJ with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN) with hCsdef
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := hΓn0
  have hclt : TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := hclt0
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  obtain ⟨C₀, h5R⟩ := l2RepN_hF5 (M := M') hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' Cs
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H' A).withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  -- (P)
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  -- (F1) on `𝒰ₙ × H`
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H' A) _ d _ _ H
  -- (F2) on `H`
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_H (M := M') hJ' hB hCs A hP.calU_ball hΔs
  -- (E) on `𝒰ₙ × H`
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_H (M := M') hJ' hB hCs A
  -- (N) on `𝒰ₙ × H`
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  -- (K) on `Uₙ`
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A) { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  -- (B) at every `η ∈ H`
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H' A).withL2Spec (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))))
      (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  -- (d) on the `L²` route
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JH_full (M := M') hJ' hB hCs hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  intro uh eh hmax
  have hexp := P3_expand_of_cov_HS nobs hc.covLik hc.likPath hAll
    (fun η hη => contig_l2AtomsH_H (M := M') hJ' hHv _ A h5 hNh (hH1 hη)) hsup hkl htail uh eh
    (P.isAsMax_of_max hmax)
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

end P3FoldModelAB

end MLEJets.Bridge
