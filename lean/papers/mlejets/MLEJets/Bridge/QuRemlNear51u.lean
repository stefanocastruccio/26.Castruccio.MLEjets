import MLEJets.Bridge.QuRemlFar51u

/-!
# `prop:qureml` on quasi-uniform designs, reduced to (U1) for the contrasts

* `NlBetaFamily.qureml_far_data_51u`: the far-region inputs of `thm:far-U`(c) (far bound of the contrasts, eigenvalue
  bracket, growth) at paper level.
* `NlBetaFamily.prop_qureml_qu_of_nearL2_51u`: **`prop:qureml` on quasi-uniform designs** (REML and profile
  maximisers over `{u : ϑ(n,u) ∈ Θₙ} × H₁`, every `ξ`), from the far-region hypotheses of `prop:qumle` and (U1) on the
  near region `|Δₙ_βu_β| ≤ C₀/Lₙ` in the `L²` form of `MeanData.reml_conv_of_l2` for a representation of the contrast
  data (the only input not derived at paper level: see `cor_reml_partial_51u`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper MLEJets.FarBlocks MLEJets.MeanE
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The far-region data of `thm:far-U`(c) for `prop:qureml` on quasi-uniform designs**: the far bound of the
contrasts on the far set at level `κₙ/2`, the eigenvalue bracket `[aₙ,bₙ]` of `Σₙ` on the far set and at the truth,
and `κₙ/2 - (r₀/2)log(bₙ/aₙ) → ∞` (the inputs of `far_U_c_l2` besides (U1)), from the hypotheses of
`qureml_far_reml_51u`. -/
theorem qureml_far_data_51u (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs) (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w₀ RΘ CF BH) {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (hHc : IsCompact H) {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {C0 : ℝ} (hC0 : 1 < C0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n) :
    let Dm := meanDataOfSpan ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) X hX Ac hspan hk
    ∃ κ a b : ℕ → ℝ,
      Tendsto (fun n => farDensProb Dm.contrastCov n (P.farSet L Δ Θn H₁ (cutP C0 L) n) (κ n / 2)) atTop (𝓝 0) ∧
      (∀ n, 0 < a n) ∧ (∀ n, a n ≤ b n) ∧
      (∀ n, ∀ θ ∈ P.farSet L Δ Θn H₁ (cutP C0 L) n, ∀ v, a n * (v ⬝ᵥ v) ≤ v ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ v ∧
        v ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ v ≤ b n * (v ⬝ᵥ v)) ∧
      (∀ n v, a n * (v ⬝ᵥ v) ≤ v ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ v ∧
        v ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ v ≤ b n * (v ⬝ᵥ v)) ∧
      Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (b n / a n)) atTop atTop := by
  intro Dm
  obtain ⟨κ, ⟨c, Cr, hc, hrate⟩, hκ, hD, -⟩ := P.qureml_far_reml_51u hd L Kd x hx Δ hK hK1 hK₂ hfill hcs hsep hL hN hFarB hMη hgradAll hHc hρ hΘn0 hη₁ hC0 X hX Ac hspan hk
  have hFar := QuFarB.toQuFarF P hFarB hgradAll
  have hβ0 := hFar.βrange _ hN.mem0
  have hβm : (d : ℝ) / 2 < βm := by have := hFar.βlo; linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβp : 0 ≤ βp := by linarith [hβ0.1, hβ0.2]
  have hcP := hFar.cP_pos
  obtain ⟨cW, hcW, I0, hI00, hbr⟩ := P.quSig_bracket hd L Kd x Δ hFar hβp hcs
  have hCP : 0 ≤ CP := by
    have h := (Real.exp_pos _).le.trans (hFar.hi _ hN.mem0 _ hN.η0mem 0)
    have : 0 < (1 + ‖(0 : E)‖) ^ (-(2 * P.ϑ0 P.iβ)) := by positivity
    exact nonneg_of_mul_nonneg_left h this
  set e : ℝ := 2 * βp - d with he_def
  have he : 0 ≤ e := by linarith
  set aq : ℕ → ℝ := fun n => cW * cP * (min (cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) 1) ^ e with haq
  set bq : ℕ → ℝ := fun n => max (aq n) ((Kd n : ℝ) * (CP * I0)) with hbq
  have hϱ0 : ∀ n, 0 < min (cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) 1 := fun n =>
    lt_min (mul_pos hcs (Real.rpow_pos_of_pos (by exact_mod_cast hK1 n) _)) one_pos
  have ha : ∀ n, 0 < aq n := fun n => mul_pos (mul_pos hcW hcP) (Real.rpow_pos_of_pos (hϱ0 n) _)
  have hab : ∀ n, aq n ≤ bq n := fun n => le_max_left _ _
  have hbx : ∀ n (v : Fin (Kd n) → ℝ), 0 ≤ v ⬝ᵥ v := fun n v => by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hquad : ∀ n u η, P.cptN L Δ n u ∈ Θc → η ∈ H → ∀ v : Fin (Kd n) → ℝ,
      aq n * (v ⬝ᵥ v) ≤ v ⬝ᵥ Dm.C.Sig n u η *ᵥ v ∧ v ⬝ᵥ Dm.C.Sig n u η *ᵥ v ≤ bq n * (v ⬝ᵥ v) := by
    intro n u η hu hη v
    obtain ⟨h1, h2⟩ := hbr n (hK1 n) (hsep n) u η hu hη v
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hbx n v))⟩
  have hquad0 : ∀ n (v : Fin (Kd n) → ℝ),
      aq n * (v ⬝ᵥ v) ≤ v ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ v ∧ v ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ v ≤ bq n * (v ⬝ᵥ v) :=
    fun n v => hquad n 0 P.η0 (by rw [P.cptN_zero]; exact hN.mem0) hN.η0mem v
  -- growth of `log(bₙ/aₙ)`
  set Cb : ℝ := cW * cP + CP * I0 with hCb
  have hCb0 : 0 < Cb := by have := mul_nonneg hCP hI00; have := mul_pos hcW hcP; linarith
  have hlogab : ∀ᶠ n in atTop, (r₀ / 2 : ℝ) * Real.log (bq n / aq n) ≤
      (r₀ / 2 : ℝ) * |Real.log Cb| + (r₀ / 2 : ℝ) * (e / d + 2) * Real.log (Kd n) := by
    filter_upwards [hK.eventually_ge_atTop (1 / (cW * cP * min cs 1 ^ e))] with n hn
    have hK1' : (1 : ℝ) ≤ Kd n := by exact_mod_cast hK1 n
    have hK0 : (0 : ℝ) < Kd n := by linarith
    have hlow := cl_bound (mul_pos hcW hcP) hcs hd0 he hK1' hn
    have hϱ1 : (min (cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) 1) ^ e ≤ 1 :=
      Real.rpow_le_one (hϱ0 n).le (min_le_right _ _) he
    have hbup : bq n ≤ Cb * Kd n := by
      refine max_le ?_ ?_
      · have : aq n ≤ cW * cP := by
          show cW * cP * _ ≤ _
          exact mul_le_of_le_one_right (mul_pos hcW hcP).le hϱ1
        nlinarith [mul_nonneg hCP hI00]
      · nlinarith [mul_nonneg hCP hI00, mul_pos hcW hcP]
    have hKp : 0 < (Kd n : ℝ) ^ (-(e / d + 1)) := Real.rpow_pos_of_pos hK0 _
    have hratio : bq n / aq n ≤ Cb * Kd n * (Kd n : ℝ) ^ (e / d + 1) := by
      rw [div_le_iff₀ (ha n)]
      have hinv : (Kd n : ℝ) ^ (e / d + 1) * (Kd n : ℝ) ^ (-(e / d + 1)) = 1 := by
        rw [← Real.rpow_add hK0]; simp
      calc bq n ≤ Cb * Kd n := hbup
        _ = Cb * Kd n * (Kd n : ℝ) ^ (e / d + 1) * (Kd n : ℝ) ^ (-(e / d + 1)) := by
            rw [mul_assoc (Cb * Kd n), hinv, mul_one]
        _ ≤ Cb * Kd n * (Kd n : ℝ) ^ (e / d + 1) * aq n := by
            gcongr
    have hpos : 0 < bq n / aq n := div_pos ((ha n).trans_le (hab n)) (ha n)
    have hlog := Real.log_le_log hpos hratio
    rw [Real.log_mul (mul_pos hCb0 hK0).ne' (Real.rpow_pos_of_pos hK0 _).ne', Real.log_mul hCb0.ne' hK0.ne',
      Real.log_rpow hK0] at hlog
    have hlK : 0 ≤ Real.log (Kd n) := Real.log_nonneg hK1'
    have hr : (0 : ℝ) ≤ r₀ / 2 := by positivity
    have : Real.log Cb ≤ |Real.log Cb| := le_abs_self _
    have h3 : Real.log (bq n / aq n) ≤ |Real.log Cb| + (e / d + 2) * Real.log (Kd n) := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 hr
    nlinarith
  have hLt : Tendsto (fun n => Real.log (Kd n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hrate' : ∀ᶠ n in atTop, c * Real.exp (1 * Real.log (Kd n)) * Real.log (Kd n) ^ (-Cr) ≤ κ n := by
    filter_upwards [hrate] with n hn
    have hK0 : (0 : ℝ) < Kd n := by have : (1 : ℝ) ≤ Kd n := by exact_mod_cast hK1 n
                                    linarith
    rwa [one_mul, Real.exp_log hK0]
  have hr : (0 : ℝ) ≤ r₀ / 2 := by positivity
  have hed : 0 ≤ e / d + 2 := by have := div_nonneg he hd0.le; linarith
  have hgrow := kap_half_sub_tendsto (g := fun n => (r₀ / 2 : ℝ) * Real.log (bq n / aq n)) hLt hc one_pos
    (mul_nonneg hr (abs_nonneg _)) (mul_nonneg hr hed) hrate' hlogab
  exact ⟨κ, aq, bq, hD, ha, hab, fun n θ hθ v => hquad n θ.1 θ.2 (hFar.sub hθ.1) (hFar.sub1 hθ.2.2) v,
    hquad0, hgrow⟩

/-- **`prop:qureml` on quasi-uniform designs from (U1) for the contrasts** (see the module docstring): the far region
is derived (`qureml_far_data_51u`); the near region `Uₙ^near` (any sets with `Uₙ^near ⊆ {ϑ(n,u) ∈ Θₙ}` covering
the points with `|Δₙ_βu_β| ≤ C₀/Lₙ`) enters through the hypotheses of `MeanData.reml_conv_of_l2`. -/
theorem prop_qureml_qu_of_nearL2_51u (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs) (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w₀ RΘ CF BH) {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (hHc : IsCompact H) {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {C0 : ℝ} (hC0 : 1 < C0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
    {Dm : MeanData Kd q (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) X hX Ac hspan hk)
    {RA : L2Rep q (P2Vec r) Dm.k Y} {VA : ∀ n, Matrix (Fin (Dm.k n)) (Fin (Dm.k n)) ℝ}
    (hW : RA.WhitensCov (contrCov Dm.C Dm.A Dm.A_inj).Sig VA) (hη : RA.η₀ = Dm.C.η₀)
    (hdv : (contrCov Dm.C Dm.A Dm.A_inj).IsDeriv) (h2 : RA.HF2 {RA.η₀})
    {Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H' : Set (P2Vec r)} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ Unear n)
    (hhull : ∀ᶠ n in atTop, cubeHull (Unear n) ⊆ 𝒰 n) (hconv : Convex ℝ H') (hcpt : IsCompact H')
    (hη₀ : Dm.C.η₀ ∈ H') (hsubH : H₁ ⊆ H') {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : RA.SpecOn 𝒰 H' c₁ C₁)
    (h4 : RA.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : RA.HF5 C₀ d') (hw : RA.HW w) (hreg : RA.RegEnv w)
    (hbdd : RA.BddOn 𝒰 H') (hN1 : RA.HN1on w 𝒰 H') (hE : RA.HE 𝒰 H') (hC1 : RA.HC1on 𝒰 H')
    {Lη : ℕ → (Fin q → ℝ) → P2Vec r → Y → P2Vec r →L[ℝ] ℝ} (hmix : RA.HNmixOn w 𝒰 H' Lη)
    (hder : RA.RegDer 𝒰 H' Lη)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H',
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η)
    (hop : MLEJets.RemlFin.RemlOpCond Dm.C) (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀))
    (hcf : Contig (Pb Dm.C.toExper η₁) (Pb Dm.C.toExper Dm.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin q → ℝ) → P2Vec r → ℝ, DAdm D' Unear H' ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n)
    (hnearsub : ∀ n, Unear n ⊆ {u | P.cptN L Δ n u ∈ Θn})
    (hnearcov : ∀ n u, P.cptN L Δ n u ∈ Θn → u ∉ Unear n → cutP C0 L n < |Δ n P.iβ * u P.iβ|) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (Kd n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (fun n => {u | P.cptN L Δ n u ∈ Θn}) H₁ S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have hfar := P.qureml_far_data_51u hd L Kd x hx Δ hK hK1 hK₂ hfill hcs hsep hL hN hFarB hMη hgradAll hHc hρ hΘn0 hη₁ hC0 X hX Ac hspan hk
  rw [← hDm] at hfar
  obtain ⟨κ, a, b, hD, ha, hab, heig, heig0, hκ⟩ := hfar
  have hA : ∀ n, ({u | P.cptN L Δ n u ∈ Θn} \ Unear n) ×ˢ H₁ ⊆ P.farSet L Δ Θn H₁ (cutP C0 L) n := by
    rintro n ⟨u, η⟩ ⟨⟨hu, hun⟩, hη⟩
    exact ⟨hu, hnearcov n u hu hun, hη⟩
  exact Dm.far_U_c_l2 hW hη hdv h2 h𝒰c hball hUball hhull hconv hcpt hη₀ hsubH hc₁ hspec h4 h5 hw hreg hbdd hN1
    hE hC1 hmix hder hklA hop hEig hη₁ hcf hdadm hnearsub hA hD ha hab heig heig0 hκ


end NlBetaFamily

end MLEJets.NlBeta
