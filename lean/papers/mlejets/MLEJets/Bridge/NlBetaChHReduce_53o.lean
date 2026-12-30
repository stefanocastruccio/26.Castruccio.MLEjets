import MLEJets.Bridge.NlBetaJointHPaper_53o

/-!
# (ChH) for a general family reduced to three statements at the true nuisance `η₀`

Paper: `supp/tool_lik.tex` Step 2 of `thm:lk-main`(d) over `H` (the `(u,η)`-derivatives of `Σₙ` and their
Hilbert–Schmidt bounds, l.304–309); `supp/notation.tex` `ass:scorebounds` on `U × H'`.

**`NlBetaAssH2_53o.sigTailData_of_eta0_53o`**: the covariance-level Step 2 data `SigTailData_53f` of the general
noisy model on `P2near(2,U) × H` (hence (ChH), `nlbeta_c_jointH_paper_sig_53o`) from the paper-complete package
`NlBetaAssH2_53o`, the orders `Δₙ → 0`, `Δₙ_βLₙ → 0`, `Lₙ → ∞`, locations in a bounded set, and three statements
**at the true nuisance `η₀` only**, on `𝒲ₙ = P2near(4, noisyRawU κ Θ')` (the set on which 52m proves Step 2 at `η₀`,
`nlbeta_farChaos_52m`):

* (A1) the Loewner bracket `c₀Σ₀ ≤ Σₙ(u,η₀) ≤ C₀Σ₀`;
* (A2) `tr(Σ₀⁻¹(Σₙ(u,η₀) − Σ₀)Σ₀⁻¹(Σₙ(u,η₀) − Σ₀)) ≤ C(1+‖u‖)²`;
* (A3) `tr(Σ₀⁻¹∂_{u_i}Σₙ(u,η₀)Σ₀⁻¹∂_{u_i}Σₙ(u,η₀)) ≤ C`.

Everything uniform in `η` is derived here: the affine parametrisation of `H` (`exists_affParam`), the lattice of
unit cubes and its tail, `Σₙ` `C¹` jointly in `(u,p)` with the derivative `D = fderiv` (`sigEntry_differentiableAt_53o`,
`continuousOn_fderiv_sigEntry_53o`) and its symmetry, the bracket in `η` (`sig_bracket_eta_53o`), the η-part of the
growth (`hsEnv_53o`), the `p`-directions (`hderEta_53o`), and the `u`-directions at `η` as the `η₀` derivative
plus the two comparison terms (`hderMixedDir_53o`, `hderCross_53o`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper
open AsymptoticStats (dirMat MatDerivWithin UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- The centred coordinate directions are bounded: `∑ₐ|ϑ(n, eᵢ)ₐ − ϑ₀ₐ| ≤ 3q` eventually (`Δₙ → 0`,
`Δₙ_βLₙ → 0`). -/
lemma cdir_bound_53o (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ i : Fin (q + 1),
      ∑ a, |P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) a| ≤ 3 * q := by
  have h1 : ∀ᶠ n in atTop, ∀ a : Fin (q + 1), Δ n a ≤ 1 := by
    rw [eventually_all]
    exact fun a => (hΔ0 a).eventually (ge_mem_nhds one_pos)
  have h2 : ∀ᶠ n in atTop, |Δ n (Fin.castSucc P.iβ) * L n| ≤ 1 := by
    have := hβL.abs
    simp only [abs_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  filter_upwards [h1, h2] with n hn1 hn2 i
  have hv : ∀ a : Fin q, |jetRest q (Pi.single i 1 : Fin (q + 1) → ℝ) a| ≤ 1 := fun a => by
    rw [jetRest_apply, Pi.single_apply]; split_ifs <;> simp
  have hc : ∀ a : Fin q, |P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) a| ≤ 3 := fun a => by
    rw [P.cclm_apply, cmap, uncentreCLM_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set v := jetRest q (Pi.single i 1 : Fin (q + 1) → ℝ)
    have hδ : ∀ b, |jetΔ Δ n b * v b| ≤ 1 := fun b => by
      rw [abs_mul]
      have h0 : |jetΔ Δ n b| ≤ 1 := by
        show |Δ n (Fin.castSucc b)| ≤ 1
        rw [abs_of_pos (hΔ n _)]; exact hn1 _
      calc |jetΔ Δ n b| * |v b| ≤ 1 * 1 := mul_le_mul h0 (hv b) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hβ : |2 * L n * (jetΔ Δ n P.iβ * v P.iβ)| ≤ 2 := by
      have e : 2 * L n * (jetΔ Δ n P.iβ * v P.iβ) = 2 * ((Δ n (Fin.castSucc P.iβ) * L n) * v P.iβ) := by
        simp only [jetΔ]; ring
      rw [e, abs_mul, abs_mul, abs_two]
      nlinarith [hv P.iβ, abs_nonneg (v P.iβ), abs_nonneg (Δ n (Fin.castSucc P.iβ) * L n)]
    have hs : |(Pi.single P.iτ (1 : ℝ) : Fin q → ℝ) a| ≤ 1 := by
      rw [Pi.single_apply]; split_ifs <;> simp
    calc |jetΔ Δ n a * v a + 2 * L n * (jetΔ Δ n P.iβ * v P.iβ) * (Pi.single P.iτ (1 : ℝ) : Fin q → ℝ) a|
        ≤ |jetΔ Δ n a * v a| + |2 * L n * (jetΔ Δ n P.iβ * v P.iβ)| * |(Pi.single P.iτ (1 : ℝ) : Fin q → ℝ) a| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + 2 * 1 := add_le_add (hδ a) (mul_le_mul hβ hs (abs_nonneg _) zero_le_two)
      _ = 3 := by norm_num
  calc ∑ a, |P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) a| ≤ ∑ _a : Fin q, (3 : ℝ) :=
        Finset.sum_le_sum fun a _ => hc a
    _ = 3 * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


lemma bracket_combine_53o {B c0 C0 a0 a1 a2 : ℝ} (hB : 0 ≤ B) (h1 : c0 * a0 ≤ a1 ∧ a1 ≤ C0 * a0)
    (h2 : Real.exp (-B) * a1 ≤ a2 ∧ a2 ≤ Real.exp B * a1) :
    c0 * Real.exp (-B) * a0 ≤ a2 ∧ a2 ≤ C0 * Real.exp B * a0 := by
  have he1 := Real.exp_pos B
  have he2 := Real.exp_pos (-B)
  constructor
  · have := mul_le_mul_of_nonneg_left h1.1 he2.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left h1.2 he1.le
    nlinarith


lemma trace_congr_53o {k : ℕ} {G M S : Matrix (Fin k) (Fin k) ℝ} {b : ℝ} (hM : M = S)
    (hb : (G⁻¹ * S * G⁻¹ * S).trace ≤ b) : (G⁻¹ * M * G⁻¹ * M).trace ≤ b := hM ▸ hb

lemma dd_split_53o {k : ℕ} {G W M A0 X Y : Matrix (Fin k) (Fin k) ℝ} (hW : W * G * Wᵀ = 1)
    (hM : M = A0 + X + Y) (hA0 : A0ᵀ = A0) (hX : Xᵀ = X) (hY : Yᵀ = Y) {a0 bx byy : ℝ}
    (h0 : (G⁻¹ * A0 * G⁻¹ * A0).trace ≤ a0) (h1 : (G⁻¹ * X * G⁻¹ * X).trace ≤ bx)
    (h2 : (G⁻¹ * Y * G⁻¹ * Y).trace ≤ byy) : (G⁻¹ * M * G⁻¹ * M).trace ≤ 4 * a0 + 4 * bx + 2 * byy := by
  subst hM
  have hAX : (A0 + X)ᵀ = A0 + X := by rw [Matrix.transpose_add, hA0, hX]
  have s1 := R52j.trace_inv_add_sq_le_52j hW hAX hY
  have s2 := R52j.trace_inv_add_sq_le_52j hW hA0 hX
  linarith

lemma growth_split_53o {k : ℕ} {G W M M1 M2 : Matrix (Fin k) (Fin k) ℝ} (hW : W * G * Wᵀ = 1)
    (hM : M = M1 + M2) (h1s : M1ᵀ = M1) (h2s : M2ᵀ = M2) {X Cg0 t : ℝ} (ht : 1 ≤ t) (hX0 : 0 ≤ X)
    (h1 : (G⁻¹ * M1 * G⁻¹ * M1).trace ≤ X) (h2 : (G⁻¹ * M2 * G⁻¹ * M2).trace ≤ Cg0 * t) :
    (G⁻¹ * M * G⁻¹ * M).trace ≤ (2 * X + 2 * Cg0) * t := by
  subst hM
  have s1 := R52j.trace_inv_add_sq_le_52j hW h1s h2s
  nlinarith

/-- A spectral entry function is symmetric in its indices, so its derivative is. -/
lemma fderivMat_symm_53o {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (S : V → Matrix (Fin k) (Fin k) ℝ) (hS : ∀ v, (S v)ᵀ = S v) (v0 w : V) :
    (Matrix.of fun a b => fderiv ℝ (fun v => S v a b) v0 w)ᵀ = Matrix.of fun a b => fderiv ℝ (fun v => S v a b) v0 w := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have e : (fun v => S v b a) = fun v => S v a b := funext fun v => by
    have := congrFun (congrFun (hS v) a) b
    simpa [Matrix.transpose_apply] using this
  rw [e]

lemma sig_symm_P2_53o {q' r' d' : ℕ} (Cv : P2CovData q' r' d') (n : ℕ) (u : P2Vec q') (η : P2Vec r') :
    (Cv.Sig n u η)ᵀ = Cv.Sig n u η := by
  have := (Cv.Sig_pd n u η).isHermitian.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this



/-- Integrability of `cos⟨ω,v⟩ f_{ϑ,η}(ω) ∂_ϑℓ(ϑ,η,ω)·y` on `Θ' × H'`. -/
theorem NlBetaAssH2_53o.integrable_cos_exp_Dℓ_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {θ : Fin q → ℝ} (hθ : θ ∈ Θ') {η : P2Vec r} (hη : η ∈ H') (v : EuclideanSpace ℝ (Fin d)) (y : Fin q → ℝ) :
    Integrable (fun ω => Real.cos ⟪ω, v⟫_ℝ * Real.exp (P.ℓ θ η ω) * P.Dℓ θ η ω y) := by
  have hC := h.base.C_nonneg_52m
  have hdfin : (d : ℝ) < 2 * βlo := h.base.βlo_gt
  have hbi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := integrable_logPow_mul 1 hdfin
  have hm : Measurable fun ω => P.Dℓ θ η ω y := by
    have e : (fun ω => P.Dℓ θ η ω y) = fun ω => ∑ k, y k * P.Dℓ θ η ω (Pi.single k 1) :=
      funext fun ω => Dℓ_apply_eq_sum_53o θ η ω y
    rw [e]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (P.measD θ η k)
  refine (hbi.const_mul (C * (q * (C + 2)) * ‖y‖)).mono'
    (((continuous_cos_inner v).measurable.mul (P.meas θ η).exp).mul hm).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he := h.base.exp_le_lo_53o hθ hη ω
  have hD : |P.Dℓ θ η ω y| ≤ q * ((C + 2) * (1 + Real.log (1 + ‖ω‖))) * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((P.Dℓ θ η ω).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.base.norm_Dℓ_le_53o θ hθ η hη ω) (norm_nonneg y))
  have hl : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
  calc |Real.cos ⟪ω, v⟫_ℝ| * Real.exp (P.ℓ θ η ω) * |P.Dℓ θ η ω y|
      ≤ 1 * (C * (1 + ‖ω‖) ^ (-(2 * βlo))) * (q * ((C + 2) * (1 + Real.log (1 + ‖ω‖))) * ‖y‖) :=
        mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) he (Real.exp_pos _).le zero_le_one) hD (abs_nonneg _)
          (by positivity)
    _ = C * (q * (C + 2)) * ‖y‖ * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * βlo))) := by ring

/-- **The `η`-part of the growth on `Θ'`**: `tr(Σ₀⁻¹(Σₙ(u,η) − Σₙ(u,η₀))Σ₀⁻¹(·)) ≤ C` (the `Σ`-form of `hdiff_53m`). -/
theorem NlBetaAssH2_53o.growthEta_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ n u, P.cpt L Δ n u ∈ Θ' → |P.cpt L Δ n u P.iβ - P.β0| ≤ (2 * γ' - d) / 8 →
      ∀ η ∈ H',
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u η - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u η - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0)).trace
        ≤ Ce := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  obtain ⟨Cst, hCst, hT⟩ := h.base.hsEnv_53o hN.gt L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨RH, hdec⟩ := h.toH_53o.etaDecay_53m
  have hγ0 : 0 ≤ γ' := by have := hN.gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set B1 := max (C * RH) 0 with hB1
  have hB10 : 0 ≤ B1 := le_max_right _ _
  refine ⟨(Real.exp B1 * B1) ^ 2 * Cst, by positivity, fun n u hu hβ η hη => ?_⟩
  have hη0' : P.η0 ∈ H' := hN.sub h.base.η0mem
  have hM : Cv.Sig n u η - Cv.Sig n u P.η0 = specCov volume (Cv.x n)
      (fun ω => Real.exp (P.ℓ (P.cpt L Δ n u) η ω) - Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω)) := by
    show (specCov volume (Cv.x n) (Cv.F n u η) + Cv.nv n u • 1) -
      (specCov volume (Cv.x n) (Cv.F n u P.η0) + Cv.nv n u • 1) = _
    rw [add_sub_add_right_eq_sub, ← specCov_sub' (Cv.x n) (Cv.F_int n u η) (Cv.F_int n u P.η0)]
    rfl
  rw [hM]
  refine hT n _ hu hβ P.η0 hη0' (Real.exp B1 * B1) (by positivity) _
    (((P.meas _ η).exp).sub ((P.meas _ P.η0).exp)) fun ω => ?_
  have hw0 : 0 ≤ GaussianLean.R1.wP γ' ω := wP_nonneg_53o γ' ω
  have hw1 : GaussianLean.R1.wP γ' ω ≤ 1 := wP_le_one hγ0 ω
  set z := P.ℓ (P.cpt L Δ n u) η ω - P.ℓ (P.cpt L Δ n u) P.η0 ω with hz
  have hzb : |z| ≤ B1 * GaussianLean.R1.wP γ' ω :=
    (hdec _ hu η hη ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
  have hz1 : |z| ≤ B1 := hzb.trans (mul_le_of_le_one_right hB10 hw1)
  have e : Real.exp (P.ℓ (P.cpt L Δ n u) η ω) - Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) =
      (Real.exp z - 1) * Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) := by
    rw [hz, Real.exp_sub]; field_simp [(Real.exp_pos (P.ℓ (P.cpt L Δ n u) P.η0 ω)).ne']
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := (abs_exp_sub_one_le_53o z).trans
    (mul_le_mul (Real.exp_le_exp.2 hz1) hzb (abs_nonneg _) (Real.exp_pos _).le)
  calc |Real.exp z - 1| * Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω)
      ≤ Real.exp B1 * (B1 * GaussianLean.R1.wP γ' ω) * Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp B1 * B1 * GaussianLean.R1.wP γ' ω * Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) := by ring

lemma affUP_apply_fst_53o (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (v : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')) :
    (P.affUP_53o L Δ n Lp v).1 = P.cclm (L n) (jetΔ Δ n) (jetRest q v.1) := rfl

lemma affUP_apply_snd_53o (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) (v : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')) :
    (P.affUP_53o L Δ n Lp v).2 = Lp v.2 := rfl

/-- **The `p`-directions of `Σₙ`**: `∂_{(0,e)}Σₙ(u, η₀ + L_H p) = Σ[(∂_ηℓ·L_He) f_{ϑ,η}]`. -/
theorem NlBetaAssH2_53o.dirP_eq_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) {z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')}
    (hz : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H') (e : EuclideanSpace ℝ (Fin r')) :
    Matrix.of (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') =>
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z (0, e)) =
    specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
      (fun ω => Dηℓ (P.cpt L Δ n (WithLp.toLp 2 z.1)) (Lp z.2 + P.η0) ω (Lp e) *
        Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 z.1)) (Lp z.2 + P.η0) ω)) := by
  ext a b
  rw [Matrix.of_apply, h.fderiv_sigEntry_apply_53o L K xd Δ hΔ σ0sq hσ n Lp a b hz (0, e)]
  simp only [jac_apply_53o, affUP_apply_fst_53o, affUP_apply_snd_53o, affUP_fst_53o, affUP_snd_53o, map_zero,
    zero_add, add_zero]
  show _ = ∫ ω, _ * _
  congr 1
  funext ω
  simp only [show (P.noisyCov L K xd Δ hΔ σ0sq hσ).x n = xd n from rfl]
  ring

/-- **The `u`-directions of `Σₙ` at `η`**: `∂_{(y,0)}Σₙ(u, η) = ∂_yΣₙ(u, η₀) + Σ[X] + Σ[Y]` with
`X = (∂_ϑℓ(ϑ,η) − ∂_ϑℓ(ϑ,η₀))·c·f_{ϑ,η}`, `Y = ∂_ϑℓ(ϑ,η₀)·c·(f_{ϑ,η} − f_{ϑ,η₀})`, `c = ϑ(n,y) − ϑ₀`. -/
theorem NlBetaAssH2_53o.dirU_eq_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) {r' : ℕ}
    (Lp : EuclideanSpace ℝ (Fin r') →L[ℝ] P2Vec r) {z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')}
    (hz : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H')
    (hz0 : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp (z.1, 0) ∈ Θ' ×ˢ H') (y : Fin (q + 1) → ℝ) :
    Matrix.of (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') =>
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z (y, 0)) =
    Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) z.1 y) +
    specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
      (fun ω => (P.Dℓ (P.cpt L Δ n (WithLp.toLp 2 z.1)) (Lp z.2 + P.η0) ω (P.cclm (L n) (jetΔ Δ n) (jetRest q y)) -
          P.Dℓ (P.cpt L Δ n (WithLp.toLp 2 z.1)) P.η0 ω (P.cclm (L n) (jetΔ Δ n) (jetRest q y))) *
        Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 z.1)) (Lp z.2 + P.η0) ω)) +
    specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
      (fun ω => P.Dℓ (P.cpt L Δ n (WithLp.toLp 2 z.1)) P.η0 ω (P.cclm (L n) (jetΔ Δ n) (jetRest q y)) *
        (Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 z.1)) (Lp z.2 + P.η0) ω) -
          Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 z.1)) P.η0 ω))) := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set A := P.affUP_53o L Δ n Lp
  set θ := P.cpt L Δ n (WithLp.toLp 2 z.1) with hθ
  set η := Lp z.2 + P.η0 with hη
  set cy := P.cclm (L n) (jetΔ Δ n) (jetRest q y) with hcy
  have hθ' : θ ∈ Θ' := by have := hz.1; rwa [affUP_fst_53o] at this
  have hη' : η ∈ H' := by have := hz.2; rwa [affUP_snd_53o] at this
  have hη0' : P.η0 ∈ H' := by have := hz0.2; rwa [affUP_snd_53o, map_zero, zero_add] at this
  ext a b
  -- the `η₀` derivative through `v ↦ (v, 0)`
  have hd0 := (h.sigEntry_differentiableAt_53o L K xd Δ hΔ σ0sq hσ n Lp a b hz0).hasFDerivAt
  have hι : HasFDerivAt (fun v : Fin (q + 1) → ℝ => ((v, 0) : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r')))
      ((ContinuousLinearMap.id ℝ _).prod 0) z.1 := (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const 0 z.1)
  have hcomp := hd0.comp z.1 hι
  have hfeq : (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) =
      (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') => Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) ∘
        (fun v => ((v, 0) : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r'))) := by
    funext v; simp
  have hA0 : fderiv ℝ (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) z.1 y =
      fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r') =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) (z.1, 0) (y, 0) := by
    rw [hfeq, hcomp.fderiv]; rfl
  simp only [Matrix.add_apply, Matrix.of_apply]
  rw [hA0, h.fderiv_sigEntry_apply_53o L K xd Δ hΔ σ0sq hσ n Lp a b hz (y, 0),
    h.fderiv_sigEntry_apply_53o L K xd Δ hΔ σ0sq hσ n Lp a b hz0 (y, 0)]
  simp only [jac_apply_53o, affUP_apply_fst_53o, affUP_apply_snd_53o, affUP_fst_53o, affUP_snd_53o, map_zero,
    add_zero, zero_add]
  have hI1 := h.integrable_cos_exp_Dℓ_53o hθ' hη' (xd n a - xd n b) cy
  have hI0 := h.integrable_cos_exp_Dℓ_53o hθ' hη0' (xd n a - xd n b) cy
  -- the integrand of `X`
  obtain ⟨RH, hRH, hmix⟩ := h.mixedDecay_53o
  have hXi : Integrable (fun ω => Real.cos ⟪ω, xd n a - xd n b⟫_ℝ *
      ((P.Dℓ θ η ω cy - P.Dℓ θ P.η0 ω cy) * Real.exp (P.ℓ θ η ω))) := by
    have hm : ∀ η', Measurable fun ω => P.Dℓ θ η' ω cy := fun η' => by
      have e : (fun ω => P.Dℓ θ η' ω cy) = fun ω => ∑ k, cy k * P.Dℓ θ η' ω (Pi.single k 1) :=
        funext fun ω => Dℓ_apply_eq_sum_53o θ η' ω cy
      rw [e]
      exact Finset.measurable_sum _ fun k _ => measurable_const.mul (P.measD θ η' k)
    refine ((P.integrable_exp θ η).const_mul (C * RH * ∑ k, |cy k|)).mono'
      ((continuous_cos_inner _).measurable.mul (((hm η).sub (hm P.η0)).mul (P.meas θ η).exp)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hγ0 : 0 ≤ γ' := by
      obtain ⟨Cη, RH', hN⟩ := h.base.nuis
      have := hN.gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    have hdiff : |P.Dℓ θ η ω cy - P.Dℓ θ P.η0 ω cy| ≤ C * RH * ∑ k, |cy k| := by
      rw [Dℓ_apply_eq_sum_53o θ η ω cy, Dℓ_apply_eq_sum_53o θ P.η0 ω cy, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub, abs_mul]
      have h1 := hmix θ hθ' η hη' ω k
      have h2 : C * RH * GaussianLean.R1.wP γ' ω ≤ C * RH := by
        have hC0 := h.base.C_nonneg_52m
        exact mul_le_of_le_one_right (by positivity) (wP_le_one hγ0 ω)
      nlinarith [abs_nonneg (cy k), abs_nonneg (P.Dℓ θ η ω (Pi.single k 1) - P.Dℓ θ P.η0 ω (Pi.single k 1))]
    calc |Real.cos ⟪ω, xd n a - xd n b⟫_ℝ| * (|P.Dℓ θ η ω cy - P.Dℓ θ P.η0 ω cy| * Real.exp (P.ℓ θ η ω))
        ≤ 1 * ((C * RH * ∑ k, |cy k|) * Real.exp (P.ℓ θ η ω)) :=
          mul_le_mul (Real.abs_cos_le_one _) (mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le)
            (by positivity) zero_le_one
      _ = _ := one_mul _
  have hsplit : (fun ω => Real.cos ⟪ω, xd n a - xd n b⟫_ℝ * Real.exp (P.ℓ θ η ω) * P.Dℓ θ η ω cy) =
      fun ω => Real.cos ⟪ω, xd n a - xd n b⟫_ℝ * Real.exp (P.ℓ θ P.η0 ω) * P.Dℓ θ P.η0 ω cy +
        (Real.cos ⟪ω, xd n a - xd n b⟫_ℝ * ((P.Dℓ θ η ω cy - P.Dℓ θ P.η0 ω cy) * Real.exp (P.ℓ θ η ω)) +
        Real.cos ⟪ω, xd n a - xd n b⟫_ℝ * (P.Dℓ θ P.η0 ω cy * (Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω)))) := by
    funext ω; ring
  have hYi : Integrable (fun ω => Real.cos ⟪ω, xd n a - xd n b⟫_ℝ *
      (P.Dℓ θ P.η0 ω cy * (Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω)))) := by
    have := (hI1.sub hI0).sub hXi
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  show (∫ ω, Real.cos ⟪ω, xd n a - xd n b⟫_ℝ * Real.exp (P.ℓ θ η ω) * P.Dℓ θ η ω cy) + _ =
    ((∫ ω, Real.cos ⟪ω, xd n a - xd n b⟫_ℝ * Real.exp (P.ℓ θ P.η0 ω) * P.Dℓ θ P.η0 ω cy) + _) +
      (∫ ω, Real.cos ⟪ω, xd n a - xd n b⟫_ℝ * ((P.Dℓ θ η ω cy - P.Dℓ θ P.η0 ω cy) * Real.exp (P.ℓ θ η ω))) +
      (∫ ω, Real.cos ⟪ω, xd n a - xd n b⟫_ℝ *
        (P.Dℓ θ P.η0 ω cy * (Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω))))
  rw [hsplit]
  have e1 := integral_add hI0 (hXi.add hYi)
  have e2 := integral_add hXi hYi
  linear_combination e1 + e2

set_option maxHeartbeats 4000000 in
/-- **(ChH) data for a general family from three statements at `η₀`** (see the module docstring). The conclusion is
the `SigTailData_53f` input of `nlbeta_c_jointH_paper_sig_53o` (with `U = noisyRawSet_52m Θ S`). -/
theorem NlBetaAssH2_53o.sigTailData_of_eta0_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : P2Atoms (q + 1) r K)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {κ0 κ : ℝ} (hκ0 : 0 ≤ κ0) (hκ : κ0 < κ)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    {U : ℕ → Set (P2Vec (q + 1))} (hU : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n)
    (hA1 : ∃ c0 C0 : ℝ, 0 < c0 ∧ ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      ∀ x : Fin ((P.noisyCov L K xd Δ hΔ σ0sq hσ).K n) → ℝ,
      c0 * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 *ᵥ x)) ≤
        x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 *ᵥ x) ∧
      x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 *ᵥ x) ≤
        C0 * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 *ᵥ x)))
    (hA2 : ∃ Cg0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 -
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 -
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)).trace ≤ Cg0 * (1 + ‖u‖) ^ 2)
    (hA3 : ∃ Cd0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n, ∀ i : Fin (q + 1),
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u (Pi.single i 1)) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u (Pi.single i 1))).trace ≤ Cd0) :
    R53f.SigTailData_53f ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov
      (fun n => {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈ U n ∧
        |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n}) H := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ with hCv
  -- the package
  obtain ⟨θlo, θhi, hbox⟩ := h.base.box
  have hΘc : IsCompact Θ := hbox ▸ isCompact_Icc
  have hΘ'o := h.base.isOpen'
  have hsub := h.base.sub
  have h0' : P.ϑ0 ∈ Θ' := h.base.ϑ0_mem_52m
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 hΘ'o P.ϑ0 h0'
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  have hγ : (d : ℝ) < 2 * γ' := hN.gt
  have hC0 : 0 ≤ C := h.base.C_nonneg_52m
  have hη0' : P.η0 ∈ H' := hN.sub h.base.η0mem
  obtain ⟨rH, Lp, hAP⟩ := exists_affParam h.base.Hconv h.base.Hcpt h.base.η0mem
  set Hc : Set (EuclideanSpace ℝ (Fin rH)) := {p | Lp p + P.η0 ∈ H} with hHcdef
  -- the near sets and the cylinders
  have hcube := P.cubeHull_nearFQ_52m L Δ hΔ σ0sq hσ κ hκ hΘc hΘ'o hsub hΔ0 hβL hLt hU
  have hball := P.balls_nearFQ_52m L Δ hΔ σ0sq hσ κ (hκ0.trans_lt hκ) hρ hΘρ hΔ0 hβL hLt 1
  have hmemS : ∀ n (z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)),
      z.1 ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n → Lp z.2 + P.η0 ∈ H' →
      (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H' := fun n z hz1 hz2 => by
    refine ⟨?_, ?_⟩
    · rw [affUP_fst_53o, P.cpt_toLp_52m]; exact hz1.1.1
    · rw [affUP_snd_53o]; exact hz2
  -- `|β − β₀|` small on the near sets
  have he16 : 0 < (2 * γ' - d) / 16 := by linarith
  have hLev : ∀ᶠ n in atTop, 4 / L n ≤ (2 * γ' - d) / 16 := by
    filter_upwards [hLt.eventually_ge_atTop (4 / ((2 * γ' - d) / 16)), hLt.eventually_gt_atTop 0] with n hn hn0
    rw [div_le_iff₀ hn0]; rw [div_le_iff₀ he16] at hn; linarith
  have hβW : ∀ n, 4 / L n ≤ (2 * γ' - d) / 16 → ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      |P.cpt L Δ n (WithLp.toLp 2 u) P.iβ - P.β0| ≤ (2 * γ' - d) / 16 := fun n hn u hu => by
    rw [cpt_beta_53h]
    exact (le_of_lt hu.2).trans (by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hn)
  -- the constants
  obtain ⟨B, hB0, hbr⟩ := h.toH_53o.sig_bracket_eta_53o L K xd Δ hΔ σ0sq hσ
  obtain ⟨c0, C0, hc0, hA1ev⟩ := hA1
  obtain ⟨Cg0, hA2ev⟩ := hA2
  obtain ⟨Cd0, hA3ev⟩ := hA3
  obtain ⟨Ce, hCe, hTe⟩ := h.growthEta_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨Cet, hCet, hEta⟩ := h.hderEta_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨Cm, RHm, hCm, hRHm, hMix⟩ := h.hderMixedDir_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨Cx, hCx, hCross⟩ := h.hderCross_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨RH, hdec⟩ := h.toH_53o.etaDecay_53m
  set B1 := max (C * RH) 0 with hB1
  have hB10 : 0 ≤ B1 := le_max_right _ _
  have hcd := cdir_bound_53o (P := P) L Δ hΔ hΔ0 hβL
  set Kc : ℝ := 3 * q with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set s : ℝ := ((q + 1 + rH : ℕ) : ℝ) + 2 with hs
  have hsq : ((q + 1 : ℕ) : ℝ) < s := by
    have : ((q + 1 : ℕ) : ℝ) ≤ ((q + 1 + rH : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  set Cg : ℝ := 2 * Ce + 2 * Cg0 with hCg
  set Cd : ℝ := max ((C * ‖Lp‖) ^ 2 * Cet) (4 * Cd0 + 4 * ((C * RHm * Kc) ^ 2 * Cm) + 2 * (Kc ^ 2 * Cx)) with hCd
  refine ⟨rH, Lp, Hc, Hc, s,
    fun n j => GaussianLean.TailLattice.ctrOf {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈ U n ∧
        |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n} j,
    fun n z a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
      Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z,
    c0 * Real.exp (-B), C0 * Real.exp B, Cg, Cd, by positivity, ?h1, subset_rfl, hAP.convex, hAP.compact,
    hAP.interior_nonempty, ?s1, ?s2, ?cov, ?der, ?cont, ?symm, ?br, ?gr, ?dd, ?lat⟩
  case h1 =>
    intro η hη
    obtain ⟨p, hp⟩ := hAP.onto η hη
    exact ⟨p, show Lp p + P.η0 ∈ H by rw [hp]; exact hη, hp⟩
  case s1 =>
    have : (0 : ℝ) ≤ ((q + 1 + rH : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  case s2 => linarith
  case cov => exact Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu
  case der =>
    filter_upwards [hcube, hball] with n hh hb j z hz a b
    obtain ⟨hz1, hz2⟩ := cyl_ctrOf_subset hb hh Hc j hz
    exact (h.sigEntry_differentiableAt_53o L K xd Δ hΔ σ0sq hσ n Lp a b
      (hmemS n z hz1 (hN.sub hz2))).hasFDerivAt.hasFDerivWithinAt
  case cont =>
    filter_upwards [hcube, hball] with n hh hb j a b
    refine (h.continuousOn_fderiv_sigEntry_53o L K xd Δ hΔ σ0sq hσ n Lp a b).mono fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := cyl_ctrOf_subset hb hh Hc j hz
    exact hmemS n z hz1 (hN.sub hz2)
  case symm =>
    intro n z a b
    have e : (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) =
        fun z => Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) b a := by
      funext z
      exact congrFun (congrFun (sig_symm_P2_53o Cv n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0)) b) a
    exact congrArg (fun f => fderiv ℝ f z) e
  case br =>
    filter_upwards [hcube, hball, hA1ev] with n hh hb hA1n j z hz x
    obtain ⟨hz1, hz2⟩ := cyl_ctrOf_subset hb hh Hc j hz
    have hS1 : P.cpt L Δ n (WithLp.toLp 2 z.1) ∈ Θ' := by
      have := (hmemS n z hz1 (hN.sub hz2)).1; rwa [affUP_fst_53o] at this
    exact bracket_combine_53o hB0 (hA1n z.1 hz1 x)
      (hbr n (WithLp.toLp 2 z.1) hS1 (Lp z.2 + P.η0) (hN.sub hz2) x)
  case gr =>
    filter_upwards [hcube, hball, hA2ev, hLev] with n hh hb hA2n hLn j z hz
    obtain ⟨hz1, hz2⟩ := cyl_ctrOf_subset hb hh Hc j hz
    have hS1 : P.cpt L Δ n (WithLp.toLp 2 z.1) ∈ Θ' := by
      have := (hmemS n z hz1 (hN.sub hz2)).1; rwa [affUP_fst_53o] at this
    have hβ8 : |P.cpt L Δ n (WithLp.toLp 2 z.1) P.iβ - P.β0| ≤ (2 * γ' - d) / 8 :=
      (hβW n hLn z.1 hz1).trans (by linarith)
    have ht : (1 : ℝ) ≤ (1 + ‖z.1‖) ^ 2 := by nlinarith [norm_nonneg z.1]
    have hs1 : (Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) - Cv.Sig n (WithLp.toLp 2 z.1) P.η0)ᵀ =
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) - Cv.Sig n (WithLp.toLp 2 z.1) P.η0 := by
      rw [Matrix.transpose_sub, sig_symm_P2_53o, sig_symm_P2_53o]
    have hs2 : (Cv.Sig n (WithLp.toLp 2 z.1) P.η0 - Cv.Sig n 0 P.η0)ᵀ =
        Cv.Sig n (WithLp.toLp 2 z.1) P.η0 - Cv.Sig n 0 P.η0 := by
      rw [Matrix.transpose_sub, sig_symm_P2_53o, sig_symm_P2_53o]
    exact growth_split_53o (((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.wh_whiten n _)
      (sub_add_sub_cancel _ _ _).symm hs1 hs2 ht hCe
      (hTe n _ hS1 hβ8 _ (hN.sub hz2)) (hA2n z.1 hz1)
  case dd =>
    filter_upwards [hcube, hball, hA3ev, hLev, hcd] with n hh hb hA3n hLn hcdn j z hz i
    obtain ⟨hz1, hz2⟩ := cyl_ctrOf_subset hb hh Hc j hz
    have hS := hmemS n z hz1 (hN.sub hz2)
    have hS0 : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp (z.1, 0) ∈ Θ' ×ˢ H' :=
      hmemS n (z.1, 0) hz1 (by simpa using hη0')
    have hS1 : P.cpt L Δ n (WithLp.toLp 2 z.1) ∈ Θ' := by
      have := hS.1; rwa [affUP_fst_53o] at this
    have hβ16 := hβW n hLn z.1 hz1
    have hβ8 : |P.cpt L Δ n (WithLp.toLp 2 z.1) P.iβ - P.β0| ≤ (2 * γ' - d) / 8 := hβ16.trans (by linarith)
    have hwh := ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.wh_whiten n
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.η₀
    rcases i with i | k
    · rw [stdBasis_inl]
      set cy := P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) with hcy
      have hsum := hcdn i
      have hnorm : ‖cy‖ ≤ Kc := by
        refine ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_).trans hsum
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun a => |cy a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have hCRH : 0 ≤ C * RHm := mul_nonneg hC0 hRHm
      have hbx := (hMix n _ hS1 hβ8 _ (hN.sub hz2) cy).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hsum hCRH) 2) hCm)
      have hby := (hCross n _ hS1 hβ16 _ (hN.sub hz2) cy).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hCx)
      refine (dd_split_53o hwh (h.dirU_eq_53o L K xd Δ hΔ σ0sq hσ n Lp hS hS0 (Pi.single i 1))
        (fderivMat_symm_53o (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0)
          (fun v => sig_symm_P2_53o Cv n _ _) z.1 (Pi.single i 1))
        (specCov_symm _ _) (specCov_symm _ _) (hA3n z.1 hz1 i) hbx hby).trans (le_max_right _ _)
    · rw [stdBasis_inr]
      have hb := hEta n _ hS1 hβ8 _ (hN.sub hz2) (Lp (EuclideanSpace.single k 1))
      have hLe : ‖Lp (EuclideanSpace.single k (1 : ℝ))‖ ≤ ‖Lp‖ := by
        refine (Lp.le_opNorm _).trans ?_
        simp
      refine (trace_congr_53o (h.dirP_eq_53o L K xd Δ hΔ σ0sq hσ n Lp hS (EuclideanSpace.single k 1))
        (hb.trans ?_)).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hLe hC0) 2) hCet
  case lat =>
    intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n =>
      (GaussianLean.TailLattice.tsum_ctrOf_le _ (by linarith)).trans hT⟩


variable (P)
variable (D2ℓ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
  (hσ : 0 < σ0sq)

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), joint maximisation over the compact `H`, general family, (ChH) reduced to `η₀`**: as
`nlbeta_c_jointH_paper_53o`, with (ChH) derived (`sigTailData_of_eta0_53o`) from the three statements (A1)–(A3) at
the true nuisance `η₀` on `P2near(4, noisyRawU κ Θ')` (the Loewner bracket, the Hilbert–Schmidt growth and the
Hilbert–Schmidt bound of the `u`-derivatives of `Σₙ(·,η₀)`). Named inputs: (FarH), (d3H), (A1)–(A3). -/
theorem nlbeta_c_jointH_paper_eta0_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    let Cv := P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    let 𝒲 := P.nearFQ_52m L (P.natΔ L K xd σ0sq) σ0sq κ Θ'
    let hc := Cv.isCovModel
      ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
    -- (FarH)
    P2FarBound M (P2far M (Fin.castSucc P.iβ) L 2 U H) →
    -- (d3H)
    UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H →
    -- (A1) the bracket at `η₀`
    (∃ c0 C0 : ℝ, 0 < c0 ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒲 n, ∀ x : Fin (Cv.K n) → ℝ,
      c0 * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x)) ≤ x ⬝ᵥ (Cv.Sig n (WithLp.toLp 2 u) P.η0 *ᵥ x) ∧
      x ⬝ᵥ (Cv.Sig n (WithLp.toLp 2 u) P.η0 *ᵥ x) ≤ C0 * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x))) →
    -- (A2) the growth at `η₀`
    (∃ Cg0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒲 n,
      ((Cv.Sig n 0 P.η0)⁻¹ * (Cv.Sig n (WithLp.toLp 2 u) P.η0 - Cv.Sig n 0 P.η0) * (Cv.Sig n 0 P.η0)⁻¹ *
        (Cv.Sig n (WithLp.toLp 2 u) P.η0 - Cv.Sig n 0 P.η0)).trace ≤ Cg0 * (1 + ‖u‖) ^ 2) →
    -- (A3) the `u`-derivatives at `η₀`
    (∃ Cd0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒲 n, ∀ i : Fin (q + 1),
      ((Cv.Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) u
          (Pi.single i 1)) * (Cv.Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) u
          (Pi.single i 1))).trace ≤ Cd0) →
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_jointH_paper_sig_53o D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill Cv 𝒲 hc M U hfar hd3
    hA1 hA2 hA3
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.base.γ_nonneg j, by linarith [h.base.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hU : ∀ n, U n ⊆ P.noisyRawU_52m L (P.natΔ L K xd σ0sq) σ0sq κ0 Θ n := fun n =>
    P.noisyRawSet_sub_52m L (P.natΔ L K xd σ0sq) σ0sq hσ hSκ n
  have hsig := h.sigTailData_of_eta0_53o L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    hD hxD hκ0 hκ hΔ0 hβL hLt hU hA1 hA2 hA3
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh hfill hfar hd3 hsig

end NlBetaFamily

end MLEJets.NlBeta
