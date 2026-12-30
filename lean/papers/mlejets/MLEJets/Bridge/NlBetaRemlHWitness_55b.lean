import MLEJets.Bridge.NlBetaRemlHPaper_55b
import MLEJets.Bridge.NlBetaFarHWitness_54b
import MLEJets.Bridge.NlBetaRemlWitness_53r
import MLEJets.Bridge.NoisyHypsWitness_52v

/-!
# non-vacuity of `nlbeta_reml_jointH_paper_55b` with a genuine nuisance and a nontrivial regressor

* `exists_contrasts_55b`: for every `X : K × r₀` of full column rank there are contrasts `Ac : K × (K − r₀)` with
  `range Ac = ker Xᵀ`; so the contrast hypotheses never restrict the regressors.
* `interceptX_55b`: the intercept `X = (1,…,1)ᵀ` (`r₀ = 1`, unknown constant mean), of full rank for `Kₙ = n + 1` for EVERY
  `n`; `interceptRegressors_55b`: the complete regressor and contrast data for it.
* `quasiUnif_shift_55b`, `infoEps_shift_55b`: the cube grid and `ass:infoeps` along `n ↦ n + 1`.
* **`famWP_reml_jointH_55b`**: every hypothesis of `nlbeta_reml_jointH_paper_55b` discharged for 53v's Matérn family with a
  genuine nuisance (`ℓ'(ϑ,η) − ℓ'(ϑ,η₀) = η₁g`, `g > 0`; `H = B̄(0,1) ⊂ ℝ¹`, `d ≥ 4`, cube grid with `n + 1` points,
  `S = [σ₀²/2, 2σ₀²]`), for every full-rank `X` and contrasts; **`famWP_reml_intercept_55b`**: with the intercept plugged in,
  no hypothesis left, `H₁ = H` and `H₁ = {η*}` for every `η* ∈ H` (so `η* ≠ η₀` occurs).
* **`fam2WP_reml_jointH_TB_55b`**, **`fam2WP_reml_intercept_TB_55b`**: the same for the `(τ,β)`-jet statement
  `nlbeta_reml_jointH_TB_paper_55b` (Matérn `(τ,β)` family `fam2W` perturbed by the same nuisance).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55b

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge MLEJets.MeanE MLEJets.Bridge.R53r
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c MLEJets.Bridge.MaternNlBetaR53h
  MLEJets.Bridge.MaternNlBetaR53m MLEJets.Part1Lower MLEJets.Bridge.R53v
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)
open scoped Matrix

/-! ### Regressors and contrasts -/

/-- **Contrasts always exist**: for `X : K × r₀` with injective `v ↦ Xv` there is `Ac : K × k`, `k + r₀ = K`, whose range is
`ker Xᵀ`. -/
theorem exists_contrasts_55b {K r₀ : ℕ} (X : Matrix (Fin K) (Fin r₀) ℝ) (hX : Function.Injective X.mulVec) :
    ∃ (k : ℕ) (Ac : Matrix (Fin K) (Fin k) ℝ),
      LinearMap.range Ac.mulVecLin = LinearMap.ker Xᵀ.mulVecLin ∧ k + r₀ = K := by
  set W := LinearMap.ker Xᵀ.mulVecLin with hW
  set b := Module.finBasis ℝ W with hb
  refine ⟨Module.finrank ℝ W, Matrix.of fun i j => (b j : Fin K → ℝ) i, ?_, ?_⟩
  · have hcol : ∀ v : Fin (Module.finrank ℝ W) → ℝ,
        (Matrix.of fun i j => (b j : Fin K → ℝ) i).mulVecLin v = ((∑ j, v j • b j : W) : Fin K → ℝ) := by
      intro v
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Submodule.coe_sum,
        Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      rw [hcol]
      exact (∑ j, v j • b j : W).2
    · intro hw
      refine ⟨fun j => b.repr ⟨w, hw⟩ j, ?_⟩
      rw [hcol, b.sum_repr]
  · have hrank : Module.finrank ℝ (LinearMap.range Xᵀ.mulVecLin) = r₀ := by
      have h1 : Xᵀ.rank = X.rank := Matrix.rank_transpose X
      have h2 : X.rank = r₀ := by
        have h3 : Module.finrank ℝ (LinearMap.range X.mulVecLin) = Module.finrank ℝ (Fin r₀ → ℝ) :=
          LinearMap.finrank_range_of_inj hX
        rw [← Matrix.finrank_range_mulVecLin, h3, Module.finrank_fin_fun]
      rw [Matrix.finrank_range_mulVecLin]
      exact h1.trans h2
    have h := Xᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [hrank, Module.finrank_fin_fun] at h
    rw [← hW] at h
    omega

/-- **The intercept**: `X = (1,…,1)ᵀ`, `n + 1` observations, `r₀ = 1`. -/
def interceptX_55b (n : ℕ) : Matrix (Fin (n + 1)) (Fin 1) ℝ := fun _ _ => 1

lemma interceptX_inj_55b (n : ℕ) : Function.Injective (interceptX_55b n).mulVec := by
  intro v w h
  have h0 := congrFun h 0
  simp only [interceptX_55b, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, one_mul] at h0
  funext i
  rw [Subsingleton.elim i default]
  exact h0

/-- **The regressor and contrast data of the intercept**, at every `n`. -/
theorem interceptRegressors_55b :
    ∃ (k : ℕ → ℕ) (Ac : ∀ n, Matrix (Fin (n + 1)) (Fin (k n)) ℝ),
      (∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (interceptX_55b n)ᵀ.mulVecLin) ∧
        ∀ n, k n + 1 = n + 1 := by
  choose k Ac h1 h2 using fun n => exists_contrasts_55b (interceptX_55b n) (interceptX_inj_55b n)
  exact ⟨k, Ac, h1, h2⟩

/-! ### Shifts -/

variable {d : ℕ}

lemma quasiUnif_shift_55b (hd : 0 < d) :
    QuasiUnifK2 (unitCube d) (fun n => n + 1) (fun n => cubePt d (n + 1)) := by
  obtain ⟨h1, D₂, hD₂, Ch, hfill⟩ := NoisyScaleR52v.cube_quasiUnifK2_52v hd
  exact ⟨fun n j => h1 (n + 1) j, D₂, hD₂, Ch, (tendsto_add_atTop_nat 1).eventually hfill⟩

lemma infoEps_shift_55b {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : P.NlBetaInfoEps_52u L K xd σ0sq w) :
    P.NlBetaInfoEps_52u (fun n => L (n + 1)) (fun n => K (n + 1)) (fun n => xd (n + 1)) σ0sq w := by
  obtain ⟨⟨c, hc, h1⟩, c', hc', h2⟩ := h
  exact ⟨⟨c, hc, (tendsto_add_atTop_nat 1).eventually h1⟩, c', hc', (tendsto_add_atTop_nat 1).eventually h2⟩

/-! ### The Matérn family with a genuine nuisance -/

/-- `S = [σ₀²/2, 2σ₀²]` is an admissible range of the noise variance. -/
lemma noiseRange_55b {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    IsCompact (Icc (σ0sq / 2) (2 * σ0sq)) ∧ Icc (σ0sq / 2) (2 * σ0sq) ⊆ Ioi 0 ∧ Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq :=
  ⟨isCompact_Icc, fun s hs => lt_of_lt_of_le (by positivity) hs.1, Icc_mem_nhds (by linarith) (by linarith)⟩

set_option maxHeartbeats 4000000 in
/-- **All hypotheses of `nlbeta_reml_jointH_paper_55b` hold for `famWP`** (genuine nuisance, `H = B̄(0,1)`, `d ≥ 4`, cube
grid of `n + 1` points), for every full-rank regressor matrix and contrasts. -/
theorem famWP_reml_jointH_55b (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (n + 1)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (n + 1)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = n + 1) :
    let L : ℕ → ℝ := fun n => Lsc (famWP hd).β0 (n + 1)
    let xd := fun n => cubePt d (n + 1)
    let U := (famWP hd).remlU_55b L (fun n => n + 1) xd σ0sq (thWb d) (Icc (σ0sq / 2) (2 * σ0sq))
    let Dm := meanDataOfSpan ((famWP hd).remlCov_55b L (fun n => n + 1) xd σ0sq hσ) X hX Ac hspan hk
    ∀ H₁ : Set (P2Vec 1), (H₁ = closedBall 0 1 ∨ ∃ ηs ∈ closedBall (0 : P2Vec 1) 1, H₁ = {ηs}) →
      RemlStmt_53r Dm U H₁ ∧
      RemlLinStmt_55b Dm ((famWP hd).natΔ L (fun n => n + 1) xd σ0sq) σ0sq U H₁ := by
  obtain ⟨c, C, CG, h, hF3, hIE, -⟩ := famWP_inputs_53v hd4 hd σ0sq hσ
  obtain ⟨hS1, hS2, hS3⟩ := noiseRange_55b hσ
  have hIE' := infoEps_shift_55b _ _ _ _ _ _ hIE
  exact (famWP hd).nlbeta_reml_jointH_paper_55b (fun n => Lsc (famWP hd).β0 (n + 1)) (fun n => n + 1)
    (fun n => cubePt d (n + 1)) σ0sq hσ hd h hF3 hS1 hS2 hS3 (fun n => rfl) (tendsto_add_atTop_nat 1)
    unitCube_bounded (quasiUnif_shift_55b (by omega)) hIE' X hX Ac hspan hk

/-- **No hypothesis left, intercept regressor, genuine nuisance**: `cor:reml` clause F (general jets) for `famWP` with an
unknown constant mean (`X = (1,…,1)ᵀ`), jointly over `H = B̄(0,1)` and at every `η* ∈ H`; and the nuisance is genuine. -/
theorem famWP_reml_intercept_55b (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    (∃ (k : ℕ → ℕ) (Ac : ∀ n, Matrix (Fin (n + 1)) (Fin (k n)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (interceptX_55b n)ᵀ.mulVecLin)
      (hk : ∀ n, k n + 1 = n + 1),
      let L : ℕ → ℝ := fun n => Lsc (famWP hd).β0 (n + 1)
      let xd := fun n => cubePt d (n + 1)
      let U := (famWP hd).remlU_55b L (fun n => n + 1) xd σ0sq (thWb d) (Icc (σ0sq / 2) (2 * σ0sq))
      let Dm := meanDataOfSpan ((famWP hd).remlCov_55b L (fun n => n + 1) xd σ0sq hσ) interceptX_55b
        interceptX_inj_55b Ac hspan hk
      ∀ H₁ : Set (P2Vec 1), (H₁ = closedBall 0 1 ∨ ∃ ηs ∈ closedBall (0 : P2Vec 1) 1, H₁ = {ηs}) →
        RemlStmt_53r Dm U H₁ ∧
        RemlLinStmt_55b Dm ((famWP hd).natΔ L (fun n => n + 1) xd σ0sq) σ0sq U H₁) ∧
    (∀ θ (η : P2Vec 1) ω, (famWP hd).ℓ θ η ω - (famWP hd).ℓ θ (famWP hd).η0 ω = η 0 * gW (d : ℝ) ω) ∧
    (∀ ω : EuclideanSpace ℝ (Fin d), 0 < gW (d : ℝ) ω) := by
  obtain ⟨k, Ac, hspan, hk⟩ := interceptRegressors_55b
  obtain ⟨c, C, CG, -, -, -, -, -, -, -, hg1, hg2, -⟩ := famWP_inputs_53v hd4 hd σ0sq hσ
  exact ⟨⟨k, Ac, hspan, hk, famWP_reml_jointH_55b hd4 hd σ0sq hσ interceptX_55b interceptX_inj_55b Ac hspan hk⟩,
    hg1, hg2⟩

/-! ### `(τ,β)` jets: no `ass:infoeps` input -/

/-- **The `(τ,β)` Matérn family with a genuine nuisance**: `ℓ'(ϑ,η,ω) = ℓ_{fam2W}(ϑ,ω) + η₁(1+|ω|²)^{-d/2}`. -/
def fam2WP_55b (hd : 1 ≤ d) : NlBetaFamily 2 1 d :=
  pertFam (fam2W hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one (Nat.cast_nonneg d))

set_option maxHeartbeats 4000000 in
/-- **All hypotheses of `nlbeta_reml_jointH_TB_paper_55b` hold for `fam2WP_55b`** (genuine nuisance, `d ≥ 4`). -/
theorem fam2WP_reml_jointH_TB_55b (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (n + 1)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (n + 1)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = n + 1) :
    let L : ℕ → ℝ := fun n => Lsc (fam2WP_55b hd).β0 (n + 1)
    let xd := fun n => cubePt d (n + 1)
    let U := (fam2WP_55b hd).remlU_55b L (fun n => n + 1) xd σ0sq (th2Wb d) (Icc (σ0sq / 2) (2 * σ0sq))
    let Dm := meanDataOfSpan ((fam2WP_55b hd).remlCov_55b L (fun n => n + 1) xd σ0sq hσ) X hX Ac hspan hk
    ∀ H₁ : Set (P2Vec 1), (H₁ = closedBall 0 1 ∨ ∃ ηs ∈ closedBall (0 : P2Vec 1) 1, H₁ = {ηs}) →
      RemlStmt_53r Dm U H₁ ∧
      RemlLinStmt_55b Dm ((fam2WP_55b hd).natΔ L (fun n => n + 1) xd σ0sq) σ0sq U H₁ := by
  obtain ⟨c, h⟩ := fam2W_nlBetaAss hd4
  obtain ⟨CG, hF3⟩ := fam2W_quNearF3w hd
  have hs : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hCg : 0 ≤ CgW d := le_trans (by positivity) (le_max_left _ _)
  have hgw : ∀ ω : EuclideanSpace ℝ (Fin d), |gW (d : ℝ) ω| ≤ CgW d * GaussianLean.R1.wP d ω := fun ω =>
    (gW_le_wP hs ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wP_nonneg' _ ω))
  have hgd : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt (gW (d : ℝ)) G ω ∧
      ‖G‖ ≤ CgW d * (1 + ‖ω‖)⁻¹ := fun ω => by
    obtain ⟨G, hG, hGn⟩ := gW_deriv hs ω
    exact ⟨G, hG, hGn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hH2 := pert_nlBetaAssH2 (fam2W hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) h hCg hgw hgd
    one_pos
  have h2 : ∀ b : Fin 2, b = (fam2WP_55b hd).iτ ∨ b = (fam2WP_55b hd).iβ := fun b => by
    show b = (fam2W hd).iτ ∨ b = (fam2W hd).iβ
    rw [fam2W_iτ, fam2W_iβ]; fin_cases b <;> simp
  obtain ⟨hS1, hS2, hS3⟩ := noiseRange_55b hσ
  exact (fam2WP_55b hd).nlbeta_reml_jointH_TB_paper_55b (fun n => Lsc (fam2WP_55b hd).β0 (n + 1)) (fun n => n + 1)
    (fun n => cubePt d (n + 1)) σ0sq hσ hd hH2
    (pert_quNearF3w (fam2W hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) hF3) h2 hS1 hS2 hS3
    (fun n => rfl) (tendsto_add_atTop_nat 1) unitCube_bounded (quasiUnif_shift_55b (by omega)) X hX Ac hspan hk

/-- **No hypothesis left, `(τ,β)` jets, intercept regressor, genuine nuisance.** -/
theorem fam2WP_reml_intercept_TB_55b (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    (∃ (k : ℕ → ℕ) (Ac : ∀ n, Matrix (Fin (n + 1)) (Fin (k n)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (interceptX_55b n)ᵀ.mulVecLin)
      (hk : ∀ n, k n + 1 = n + 1),
      let L : ℕ → ℝ := fun n => Lsc (fam2WP_55b hd).β0 (n + 1)
      let xd := fun n => cubePt d (n + 1)
      let U := (fam2WP_55b hd).remlU_55b L (fun n => n + 1) xd σ0sq (th2Wb d) (Icc (σ0sq / 2) (2 * σ0sq))
      let Dm := meanDataOfSpan ((fam2WP_55b hd).remlCov_55b L (fun n => n + 1) xd σ0sq hσ) interceptX_55b
        interceptX_inj_55b Ac hspan hk
      ∀ H₁ : Set (P2Vec 1), (H₁ = closedBall 0 1 ∨ ∃ ηs ∈ closedBall (0 : P2Vec 1) 1, H₁ = {ηs}) →
        RemlStmt_53r Dm U H₁ ∧
        RemlLinStmt_55b Dm ((fam2WP_55b hd).natΔ L (fun n => n + 1) xd σ0sq) σ0sq U H₁) ∧
    (∀ θ (η : P2Vec 1) ω, (fam2WP_55b hd).ℓ θ η ω - (fam2WP_55b hd).ℓ θ (fam2WP_55b hd).η0 ω = η 0 * gW (d : ℝ) ω) := by
  obtain ⟨k, Ac, hspan, hk⟩ := interceptRegressors_55b
  refine ⟨⟨k, Ac, hspan, hk, fam2WP_reml_jointH_TB_55b hd4 hd σ0sq hσ interceptX_55b interceptX_inj_55b Ac hspan hk⟩,
    fun θ η ω => ?_⟩
  have hs : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have e1 := pert_ℓ0 (fam2W hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) θ ω
  have e2 := pert_ℓ (fam2W hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) θ η ω
  show (pertFam (fam2W hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs)).ℓ θ η ω -
    (pertFam (fam2W hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs)).ℓ θ
      (pertFam (fam2W hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs)).η0 ω = _
  rw [e1, e2]; ring

end MLEJets.Bridge.R55b
