import MLEJets.Bridge.FarURemlL2_51u
import MLEJets.Bridge.NoisyRemlStar51u
import MLEJets.Bridge.P1PropQumle51oFull
import MLEJets.NlBetaQuFR2
import MLEJets.NlBetaQuFarBlocksS

/-!
# `prop:qureml` (REML with unknown smoothness, quasi-uniform designs), far region of the contrasts

`prop:qureml` (supp/part1.tex l.687-694) is `thm:far-U`(c) with (U1)–(U2) as verified for `prop:qumle`. This file:

* `MeanData.far_U_c_l2_blocks`: `thm:far-U`(c) with (U1) in `L²` form (`far_U_c_l2`) and the far bound of the
  contrasts derived from the block inputs of `cor:far` (as `far_U_c_blocks`).
* `NlBetaFamily.qureml_far_reml_51u` (paper level, quasi-uniform designs, no noise): from the far-region hypotheses of
  `prop:qumle` (`QuNearF`, `QuFarB` and the gradient clause of `ass:nlbeta`(i), `ass:quasi` with separation,
  `|Lₙ - (1/d)log n| ≤ B_L`, `C₀ > 1`; `lem:nlsparse`(b) derived by `quFR2S_of_paper`), for regressors `X` (injective)
  and contrasts `A` spanning `ker Xᵀ`: there is `κₙ ≥ cn(log n)^{-C}` such that the far bound of the contrasts
  `AᵀΣA` holds at level `κₙ/2` on the far set `|β - β₀| ≥ C₀/Lₙ` (`lem:far-contrast` + `prop:far` + `cor:far`(b)),
  and, for every `ξ` and every `M`, `P_ξ(∃ far (u,η) with LA(u,η) ≥ -M) → 0`: the far half of (U2) for the
  restricted likelihood.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge MLEJets.FarBlocks

namespace MeanData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀) {Y : Type*} [MeasurableSpace Y]
  {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ}

/-- **`thm:far-U`(c), (U1) in `L²` form, far bound from the block inputs of `cor:far`** (see the module docstring). -/
theorem far_U_c_l2_blocks {RA : L2Rep q N D.k Y} {VA : ∀ n, Matrix (Fin (D.k n)) (Fin (D.k n)) ℝ}
    (hW : RA.WhitensCov (contrCov D.C D.A D.A_inj).Sig VA) (hη : RA.η₀ = D.C.η₀)
    (hdv : (contrCov D.C D.A D.A_inj).IsDeriv) (h2 : RA.HF2 {RA.η₀})
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ Unear n)
    (hhull : ∀ᶠ n in atTop, cubeHull (Unear n) ⊆ 𝒰 n) (hconv : Convex ℝ H) (hcpt : IsCompact H) (hη₀ : D.C.η₀ ∈ H)
    (hsubH : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : RA.SpecOn 𝒰 H c₁ C₁)
    (h4 : RA.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : RA.HF5 C₀ d') (hw : RA.HW w) (hreg : RA.RegEnv w)
    (hbdd : RA.BddOn 𝒰 H) (hN1 : RA.HN1on w 𝒰 H) (hE : RA.HE 𝒰 H) (hC1 : RA.HC1on 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → Y → N →L[ℝ] ℝ} (hmix : RA.HNmixOn w 𝒰 H Lη) (hder : RA.RegDer 𝒰 H Lη)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov D.C D.A D.A_inj).klM n u η)
    (hop : MLEJets.RemlFin.RemlOpCond D.C) (hEig : EigBdd (fun n => D.C.toExper.Γ n D.C.toExper.η₀))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hcf : Contig (Pb D.C.toExper η₁) (Pb D.C.toExper D.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n)
    (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n)
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ (D.C.Sig n 0 D.C.η₀) (fun θ => D.C.Sig n θ.1 θ.2) (A n))
    (hbud : ∀ᶠ n in atTop, (B n).budget)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {c₂ e a' A' B' : ℝ} (hc₂ : 0 < c₂) (he : 0 < e) (hA' : 0 ≤ A')
    (hB' : 0 ≤ B') (hrate : ∀ᶠ n in atTop, c₂ * Real.exp (e * L n) * L n ^ (-a') ≤ (B n).kap)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ b n)
    (heig : ∀ n, ∀ θ ∈ A n, ∀ x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (hlogab : ∀ᶠ n in atTop, Real.log (b n / a n) ≤ A' + B' * L n) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) U H₁ S →
        ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
            D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω)‖) := by
  have hκ := kap_tendsto hL hc₂ he hrate
  have hr : (0 : ℝ) ≤ r₀ / 2 := by positivity
  have hκ' : Tendsto (fun n => (B n).kap / 2 - (r₀ / 2) * Real.log (b n / a n)) atTop atTop :=
    kap_half_sub_tendsto (g := fun n => (r₀ / 2 : ℝ) * Real.log (b n / a n)) hL hc₂ he (mul_nonneg hr hA')
      (mul_nonneg hr hB') hrate (by
        filter_upwards [hlogab] with n hn
        have := mul_le_mul_of_nonneg_left hn hr
        linarith)
  exact D.far_U_c_l2 hW hη hdv h2 h𝒰c hball hUball hhull hconv hcpt hη₀ hsubH hc₁ hspec h4 h5 hw hreg hbdd hN1 hE
    hC1 hmix hder hklA hop hEig hη₁ hcf hdadm hsub hA (farDensProb_contrast_tendsto_of_blocks D B hbud hκ hlog) ha
    hab heig heig0 hκ'

end MeanData

end MLEJets.MeanE

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper MLEJets.FarBlocks MLEJets.MeanE
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **Eigenvalue bracket of `Σₙ(u,η)` on `Θ_c × H`, separated designs** (`lem:tr-sigma`(d) as used in the proof of
`prop:qureml`, supp/part1.tex l.692-693; the argument of `farSet_eig` with explicit constants): there are `c_W > 0`
and `I₀ ≥ 0` with `c_Wc_Pϱₙ^{2β₊-d}|b|² ≤ bᵀΣₙ(u,η)b ≤ KₙC_PI₀|b|²`, `ϱₙ = min(c_sKₙ^{-1/d}, 1)`. -/
theorem quSig_bracket (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {βm βp cP CP Mη G cb K₀ : ℝ}
    {Lω : (Fin q → ℝ) → P2Vec r → E → (E →L[ℝ] ℝ)}
    (hF : P.QuFarF Θc Θn H H₁ βm βp cP CP Mη G cb K₀ Lω) (hβp : 0 ≤ βp) {cs : ℝ} (hcs : 0 < cs) :
    ∃ cW > (0 : ℝ), ∃ I0 : ℝ, 0 ≤ I0 ∧ ∀ n, 1 ≤ Kd n →
      (∀ j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k)) →
      ∀ u η, P.cptN L Δ n u ∈ Θc → η ∈ H → ∀ b : Fin (Kd n) → ℝ,
        cW * cP * (min (cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) 1) ^ (2 * βp - d) * (b ⬝ᵥ b) ≤
            b ⬝ᵥ ((P.p1CovC L Kd x Δ).Sig n u η *ᵥ b) ∧
          b ⬝ᵥ ((P.p1CovC L Kd x Δ).Sig n u η *ᵥ b) ≤ (Kd n : ℝ) * (CP * I0) * (b ⬝ᵥ b) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨cW, hcW, hW⟩ := MLEJets.QuFar.hypMinEig_sep (d := d) hβp
  have hcP := hF.cP_pos
  have hs : (Module.finrank ℝ E : ℝ) < 2 * βm := by simpa using hF.βlo
  set I0 := ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * βm)) with hI0
  have hint0 : Integrable (fun ω : E => (1 + ‖ω‖) ^ (-(2 * βm))) := integrable_one_add_norm hs
  have hI00 : 0 ≤ I0 := integral_nonneg fun ω => by positivity
  refine ⟨cW, hcW, I0, hI00, fun n hK1 hsep u η hθc hηH b => ?_⟩
  set ϱ := min (cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) 1 with hϱ
  have hϱ0 : 0 < ϱ :=
    lt_min (mul_pos hcs (Real.rpow_pos_of_pos (by exact_mod_cast hK1) _)) one_pos
  set g := (P.p1CovC L Kd x Δ).F n u η with hg
  have hgi : Integrable g := (P.p1CovC L Kd x Δ).F_int n u η
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => (Real.exp_pos _).le
  have hglo : ∀ ω, cP * (1 + ‖ω‖) ^ (-(2 * βp)) ≤ g ω := by
    intro ω
    refine le_trans ?_ (hF.lo _ hθc _ hηH ω)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_)
      hcP.le
    linarith [(hF.βrange _ hθc).2]
  have hCP : 0 ≤ CP := by
    have h := (Real.exp_pos _).le.trans (hF.hi _ hθc _ hηH 0)
    have : 0 < (1 + ‖(0 : E)‖) ^ (-(2 * P.cptN L Δ n u P.iβ)) := by positivity
    exact nonneg_of_mul_nonneg_left h this
  have hghi : ∀ ω, g ω ≤ CP * (1 + ‖ω‖) ^ (-(2 * βm)) := by
    intro ω
    refine (hF.hi _ hθc _ hηH ω).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_) hCP
    linarith [(hF.βrange _ hθc).1]
  have hquad : b ⬝ᵥ ((P.p1CovC L Kd x Δ).Sig n u η *ᵥ b) = gramForm volume (innerSL ℝ) (x n) g b := by
    show b ⬝ᵥ (specCov volume (x n) g *ᵥ b) = _
    rw [specCov_eq_covMat]; exact covMat_quad volume (innerSL ℝ) (x n) hgi b
  have hbb : b ⬝ᵥ b = ∑ i, b i ^ 2 := by simp [dotProduct, sq]
  rw [hquad, hbb]
  refine ⟨hW g hgi cP hcP.le hglo ϱ hϱ0 (min_le_right _ _) (Kd n) (x n)
      (fun j k hjk => (min_le_left _ _).trans (hsep j k hjk)) b, ?_⟩
  have h1 := gramForm_le_card volume (innerSL ℝ) (x n) hgi hg0 b
  have h2 : ∫ ω, g ω ≤ CP * I0 := by
    rw [hI0, ← integral_const_mul]
    exact integral_mono hgi (hint0.const_mul _) hghi
  have hb : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [Fintype.card_fin] at h1
  calc gramForm volume (innerSL ℝ) (x n) g b ≤ (Kd n : ℝ) * (∫ ω, g ω) * ∑ i, b i ^ 2 := h1
    _ ≤ (Kd n : ℝ) * (CP * I0) * ∑ i, b i ^ 2 := by gcongr


/-- **`prop:qureml`, far region of the restricted likelihood, at paper level** (see the module docstring). -/
theorem qureml_far_reml_51u (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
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
    ∃ κ : ℕ → ℝ, (∃ c Cr : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * Kd n * Real.log (Kd n) ^ (-Cr) ≤ κ n) ∧
      Tendsto κ atTop atTop ∧
      Tendsto (fun n => farDensProb Dm.contrastCov n (P.farSet L Δ Θn H₁ (cutP C0 L) n) (κ n / 2)) atTop (𝓝 0) ∧
      ∀ (ξ : Fin r₀ → ℝ) (M : ℝ), Tendsto (fun n => Dm.Pξ n ξ
        {y | ∃ θ ∈ P.farSet L Δ Θn H₁ (cutP C0 L) n, -M ≤ Dm.LA n θ.1 θ.2 y}) atTop (𝓝 0) := by
  intro Dm
  have hG : 0 ≤ G := by
    have h := (norm_nonneg _).trans ((hgradAll _ hN.mem0 _ hN.η0mem).2 0)
    have : 0 < (1 + ‖(0 : E)‖)⁻¹ := by positivity
    exact nonneg_of_mul_nonneg_left h this
  have hFar := QuFarB.toQuFarF P hFarB hgradAll
  have hβ0 := hFar.βrange _ hN.mem0
  have hβm : (d : ℝ) / 2 < βm := by have := hFar.βlo; linarith
  have hd00 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbq : 0 < (βm + d / 2) / 2 := div_pos (by linarith) two_pos
  obtain ⟨a₀, Lχ, ha₀, hLχ, ε, hFR2, Cε, η', hη', hεr⟩ := P.quFR2S_of_paper hd Kd x hK hK1 hK₂ hfill hN hFar
    hgradAll (κ₁ := 2 / ((βm + d / 2) / 2)) (by rw [div_mul_cancel₀ _ hbq.ne']; norm_num)
  obtain ⟨c₀, B, hbud, hκB, hlog, c, Cr, hc, hrate⟩ := P.quFar_blocksS hd L Kd x hx Δ hK hK1 hcs hsep hL hN hFar
    hMη hG hHc hρ hΘn0 hη₁ hC0 ha₀ (by positivity) hLχ (halfSpaceLike_lex (by omega)) hFR2 hη' hεr
  have hD := farDensProb_contrast_tendsto_of_blocks Dm B hbud hκB hlog
  refine ⟨fun n => (B n).kap, ⟨c, Cr, hc, hrate⟩, hκB, hD, fun ξ M => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(hκB.atTop_div_const two_pos).eventually_ge_atTop M] with n hn
  refine le_trans (measure_mono ?_) (Dm.pξ_far_LA_le n ξ _ ((B n).kap / 2))
  rintro y ⟨θ, hθ, hLθ⟩
  exact ⟨θ, hθ, by linarith⟩

/-- **`prop:qureml`, far region of the profile likelihood, at paper level**: under the hypotheses of
`qureml_far_reml_51u`, for every `ξ` and `M`, `P_ξ(∃ far (u,η) with Lpr(u,η) ≥ -M) → 0`. The profile correction is
controlled on the far set by the eigenvalue bracket of `Σₙ` (`quSig_bracket`: `[n^{-C}, n^C]`, separation) through
`abs_Dpr_le_of_eig` (`|Dpr| ≤ (r₀/2)log(bₙ/aₙ) = O(log n)`), against `κₙ ≥ cn(log n)^{-C}`. -/
theorem qureml_far_prof_51u (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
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
    ∀ (ξ : Fin r₀ → ℝ) (M : ℝ), Tendsto (fun n => Dm.Pξ n ξ
      {y | ∃ θ ∈ P.farSet L Δ Θn H₁ (cutP C0 L) n, -M ≤ Dm.Lpr n θ.1 θ.2 y}) atTop (𝓝 0) := by
  intro Dm ξ M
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
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hgrow.eventually_ge_atTop M] with n hn
  refine le_trans (measure_mono ?_) (Dm.pξ_far_LA_le n ξ _ (κ n / 2))
  rintro y ⟨θ, hθ, hLθ⟩
  obtain ⟨hθn, hθb, hη⟩ := hθ
  have hθ' : θ ∈ P.farSet L Δ Θn H₁ (cutP C0 L) n := ⟨hθn, hθb, hη⟩
  have hDb := (abs_le.1 (Dm.abs_Dpr_le_of_eig n θ.1 θ.2 (ha n) (hab n)
    (hquad n θ.1 θ.2 (hFar.sub hθn) (hFar.sub1 hη)) (hquad0 n))).2
  rw [Dm.Lpr_eq] at hLθ
  refine ⟨θ, hθ', ?_⟩
  have hn' : M ≤ κ n / 2 - (r₀ / 2 : ℝ) * Real.log (bq n / aq n) := hn
  linarith

end NlBetaFamily

end MLEJets.NlBeta
