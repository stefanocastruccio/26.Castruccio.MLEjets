import MLEJets.Bridge.GridRemlFar50c
import MLEJets.Bridge.P3ProfGridL2
import AsymptoticStats.LogDetLoewner
import GaussianLean.Tapers.GridSpecCov
import GaussianLean.Traces.DesignInfoSet

/-!
# The far step for the profile likelihood on grids (unknown smoothness)

For the profile criterion `Lpr = Lreml + Dpr` the far region cannot be excluded with the REML far bound at a fixed
level, since `Dpr` is not bounded on the far part of the box when the smoothness is unknown. It is bounded by
`O(log 1/h)`, and the REML far bound holds at a level growing like `e^Λ Λ^{-(2d+2)}`, `Λ = log 1/h`
(`cor_far_grid_a_contrast`). Here:

* `gridSig_quad_le_of_foldE`: **Loewner bound** `Σ[g₀] ≤ λ Σ[g]` from `(g₀)_h ≤ λ g_h` on the cell `C_h`
  (folded densities; `eq:form`).
* `foldE_le_cell`: for `g₀`, `g` in the far class, on `C_h` (`0 < h ≤ 1`):
  `(g₀)_h ≤ (C₁/c)(1 + π/h)^{s⁺} g_h`, `C₁ = foldOneConst C s₀ d`, `s⁺ ≥ s` (`lem:fold`(1)).
* `MeanData.Dpr_le_of_quad`: `Σ(0,η₀) ≤ λ Σ(u,η)` gives `Dpr(u,η) ≤ (r₀/2) log λ`.
* `farLevel_of_farDensProb`: the density far bound at level `κₙ/2` gives the far bound at every level
  `Kₙ ≤ κₙ/2`.
* `eventually_lin_log_le`: `α + βΛ ≤ c e^Λ Λ^{-k}` eventually, as `Λ → ∞`.
* **`P3GridFarLinkN.farBound_prof`**: the far bound for any criterion `Lik ≤ Lreml + Dpr` (in particular the profile
  criterion) on `P3far M iβ Lh C₀ U H`, from the far link and contrasts/regressors `D` over the far-link
  covariance data.
* `P3_prof_expand_l2_H_asMax`: `P3_prof_expand_l2_H` for asymptotic maximisers.
* **`P3_thm_globalmle_prof_lan_dN`**: profile counterpart of `P3_thm_globalmle_reml_lan_dN`.

All general. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Loewner

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Loewner bound for grid covariances from the folded densities on the cell**: if `(g₀)_h ≤ λ g_h` on `C_h`, then
`xᵀΣ[g₀]x ≤ λ xᵀΣ[g]x` for every `x`. -/
theorem gridSig_quad_le_of_foldE (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) {h : ℝ} (hh : 0 < h)
    (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j) {n : ℕ} (m : Fin n → Fin d → ℤ) {g₀ g : (Fin d → ℝ) → ℝ}
    (hg₀ : FoldDens h g₀) (hg : FoldDens h g) {lam : ℝ}
    (hle : ∀ ω ∈ (Ch h : Set E), foldE h g₀ ω ≤ lam * foldE h g ω) (x : Fin n → ℝ) :
    x ⬝ᵥ gridSig B h m g₀ *ᵥ x ≤ lam * (x ⬝ᵥ gridSig B h m g *ᵥ x) := by
  have e₀ := specCov_grid_eq_covMat B hh hBdot m hg₀
  have e₁ := specCov_grid_eq_covMat B hh hBdot m hg
  simp only [gridSig]
  rw [← e₀, ← e₁]
  set w₀ := (Ch h : Set E).indicator (foldE h g₀)
  set w := (Ch h : Set E).indicator (foldE h g)
  have i₀ : Integrable w₀ volume := hg₀.integrableOn_foldE.integrable_indicator (measurableSet_Ch h)
  have i₁ : Integrable w volume := hg.integrableOn_foldE.integrable_indicator (measurableSet_Ch h)
  have hnn : ∀ ω, 0 ≤ lam * w ω - w₀ ω := by
    intro ω
    by_cases hω : ω ∈ (Ch h : Set E)
    · simp only [w, w₀, Set.indicator_of_mem hω]; linarith [hle ω hω]
    · simp [w, w₀, Set.indicator_of_notMem hω]
  have hpsd := specCov_posSemidef (μ := volume) (fun i => h • zE (m i)) hnn ((i₁.const_mul lam).sub i₀)
  rw [specCov_sub' _ (i₁.const_mul lam) i₀, specCov_const_mul] at hpsd
  have := hpsd.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  linarith

/-- **Ratio of folded densities on the cell**: for `g₀` with the far-class bounds `(c, C, s₀)` and `g` with lower bound
`c(1+|η|)^{-s}` (folding data `FoldDens`), `0 ≤ s ≤ s⁺`, `0 < h ≤ 1`: on `C_h`,
`(g₀)_h ≤ (C₁/c)(1 + π/h)^{s⁺} g_h`, `C₁ = foldOneConst C s₀ d`. -/
theorem foldE_le_cell {g₀ g : (Fin d → ℝ) → ℝ} {c C s₀ s sp h : ℝ} (hc : 0 < c)
    (hlo₀ : ∀ η, c * (1 + ‖η‖) ^ (-s₀) ≤ g₀ η) (hhi₀ : ∀ η, g₀ η ≤ C * (1 + ‖η‖) ^ (-s₀)) (hs₀ : (d : ℝ) < s₀)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ g η) (hg : FoldDens h g) (hs : 0 ≤ s) (hssp : s ≤ sp)
    (hh : 0 < h) (hh1 : h ≤ 1) (ω : E) (hω : ω ∈ (Ch h : Set E)) :
    foldE h g₀ ω ≤ foldOneConst C s₀ d / c * (1 + Real.pi / h) ^ sp * foldE h g ω := by
  have hs₀0 : 0 ≤ s₀ := le_trans (Nat.cast_nonneg d) hs₀.le
  have hup := (fold_one hc hlo₀ hhi₀ hs₀ hh hh1 (WithLp.ofLp ω)).2
  have hm1 := mEnv_le_one (h := h) hs₀0 (WithLp.ofLp ω)
  have hC1 : 0 ≤ foldOneConst C s₀ d := by
    have := (fold_one hc hlo₀ hhi₀ hs₀ hh hh1 (WithLp.ofLp ω)).1
    have hm0 := mEnv_nonneg h s₀ (WithLp.ofLp ω)
    unfold foldOneConst
    have hC : 0 ≤ C := by
      have a := (hlo₀ 0).trans (hhi₀ 0)
      have : 0 < (1 + ‖(0 : Fin d → ℝ)‖) ^ (-s₀) := Real.rpow_pos_of_pos (by simp) _
      nlinarith
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s₀) := tsum_nonneg fun q => Real.rpow_nonneg (norm_nonneg _) _
    have := Real.pi_pos
    positivity
  have h0 : foldE h g₀ ω ≤ foldOneConst C s₀ d := by
    show foldSum h g₀ (WithLp.ofLp ω) ≤ _
    calc _ ≤ foldOneConst C s₀ d * mEnv h s₀ (WithLp.ofLp ω) := hup
      _ ≤ foldOneConst C s₀ d * 1 := mul_le_mul_of_nonneg_left hm1 hC1
      _ = _ := mul_one _
  -- lower bound of `g_h` by the term `q = 0`
  have hterm : g (WithLp.ofLp ω) ≤ foldE h g ω := by
    show g (WithLp.ofLp ω) ≤ ∑' q : Fin d → ℤ, g (WithLp.ofLp ω + (2 * Real.pi / h) • intVec q)
    have := (hg.summable (WithLp.ofLp ω)).le_tsum 0 (fun j _ => hg.nonneg _)
    simpa [intVec] using this
  have hnorm : ‖WithLp.ofLp ω‖ ≤ Real.pi / h := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact hω i
  set R : ℝ := 1 + Real.pi / h with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ Real.pi / h := by positivity
                         linarith
  have hb1 : (0 : ℝ) < 1 + ‖WithLp.ofLp ω‖ := by positivity
  have hlow : c * R ^ (-sp) ≤ foldE h g ω := by
    calc c * R ^ (-sp) ≤ c * R ^ (-s) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) hc.le
      _ ≤ c * (1 + ‖WithLp.ofLp ω‖) ^ (-s) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb1 (by linarith) (by linarith)) hc.le
      _ ≤ g (WithLp.ofLp ω) := hlo _
      _ ≤ foldE h g ω := hterm
  have hRp : 0 < R ^ sp := Real.rpow_pos_of_pos (by linarith) _
  have hRn : R ^ (-sp) = (R ^ sp)⁻¹ := Real.rpow_neg (by linarith) _
  calc foldE h g₀ ω ≤ foldOneConst C s₀ d := h0
    _ = foldOneConst C s₀ d / c * R ^ sp * (c * R ^ (-sp)) := by
        rw [hRn]; field_simp
    _ ≤ foldOneConst C s₀ d / c * R ^ sp * foldE h g ω :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

end Loewner

section DprBound

/-- **`Dpr` from a one-sided Loewner bound**: if `xᵀΣₙ(0,η₀)x ≤ λ xᵀΣₙ(u,η)x` for all `x` (`λ > 0`), then
`Dprₙ(u,η) ≤ (r₀/2) log λ`. -/
theorem MeanData_Dpr_le_of_quad {q : ℕ} {N : Type*} {m : ℕ → ℕ} {r₀ : ℕ} (D : MLEJets.MeanE.MeanData m q N r₀)
    (n : ℕ) (u : Fin q → ℝ) (η : N) {lam : ℝ} (hlam : 0 < lam)
    (hq : ∀ x, x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ≤ lam * (x ⬝ᵥ D.C.Sig n u η *ᵥ x)) :
    D.Dpr n u η ≤ r₀ / 2 * Real.log lam := by
  have hS := D.C.Sig_pd n u η
  have hS₀ := D.C.Sig_pd n 0 D.C.η₀
  have hG : ∀ {S : Matrix (Fin (m n)) (Fin (m n)) ℝ}, S.PosDef → ((D.Mx n)ᵀ * S⁻¹ * D.Mx n).PosDef := fun hS => by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.inv.conjTranspose_mul_mul_same (D.M_inj n)
  have h1 := AsymptoticStats.det_congr_inv_le_of_quad hS₀ (hS.smul hlam) (fun x => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact hq x) (D.M_inj n)
  have e : (lam • D.C.Sig n u η)⁻¹ = lam⁻¹ • (D.C.Sig n u η)⁻¹ := by
    have := inv_smul' (A := D.C.Sig n u η) (Units.mk0 lam hlam.ne') (isUnit_iff_ne_zero.2 hS.det_pos.ne')
    rw [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at this
    exact this
  rw [e, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin] at h1
  have dG := (hG hS).det_pos
  have dG₀ := (hG hS₀).det_pos
  have := Real.log_le_log (mul_pos (pow_pos (inv_pos.2 hlam) r₀) dG) h1
  rw [Real.log_mul (pow_pos (inv_pos.2 hlam) r₀).ne' dG.ne', Real.log_pow, Real.log_inv] at this
  unfold MLEJets.MeanE.MeanData.Dpr
  nlinarith

end DprBound

section Level

variable {q r : ℕ}

/-- **The density far bound at every level `Kₙ ≤ κₙ/2`** (general; `p3FarBoundLik_of_farDensProb` with a moving
level). -/
theorem farLevel_of_farDensProb (M : P3Model q r) {Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ} {k : ℕ → ℕ}
    {N' : Type*} (C' : CovData k q N') (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (k n)))
    (hz : ∀ n, AEMeasurable (fun ω => WithLp.ofLp (z n ω)) (M.QM M.η0))
    (hlaw : ∀ n, (M.QM M.η0).map (fun ω => WithLp.ofLp (z n ω)) =
      (multivariateGaussian 0 (C'.Sig n 0 C'.η₀)).map WithLp.ofLp)
    (φ : ℕ → P3Vec q × P3Vec r → (Fin q → ℝ) × N')
    (hL : ∀ n p ω, Lik n p.1 p.2 ω = Real.log (mvGaussianPDFReal (C'.Sig n (φ n p).1 (φ n p).2) (z n ω) /
      mvGaussianPDFReal (C'.Sig n 0 C'.η₀) (z n ω)))
    {far : ℕ → Set (P3Vec q × P3Vec r)} {A : ℕ → Set ((Fin q → ℝ) × N')}
    (hA : ∀ n p, p ∈ far n → φ n p ∈ A n) {κ : ℕ → ℝ}
    (hD : Tendsto (fun n => farDensProb C' n (A n) (κ n / 2)) atTop (𝓝 0))
    (K : ℕ → ℝ) (hK : ∀ᶠ n in atTop, K n ≤ κ n / 2) :
    Tendsto (fun n => M.QM M.η0 {ω | ∃ p ∈ far n, -K n ≤ Lik n p.1 p.2 ω}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hK] with n hn
  have hS₀ := C'.Sig_pd n 0 C'.η₀
  rw [farDensProb, withDensity_gaussDens hS₀, ← hlaw n]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply (hz n) _)
  rintro ω ⟨p, hp, hLp⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  set y := z n ω with hy
  have h0 := mvGaussianPDFReal_pos hS₀ y
  have h1 := mvGaussianPDFReal_pos (C'.Sig_pd n (φ n p).1 (φ n p).2) y
  have hle : Real.exp (-(κ n / 2)) * mvGaussianPDFReal (C'.Sig n 0 C'.η₀) y ≤
      mvGaussianPDFReal (C'.Sig n (φ n p).1 (φ n p).2) y := by
    have hL' : -(κ n / 2) ≤ Lik n p.1 p.2 ω := by linarith
    have := Real.exp_le_exp.2 hL'
    rw [hL n p ω, Real.exp_log (div_pos h1 h0), le_div_iff₀ h0] at this
    exact this
  refine le_trans ?_ (le_iSup₂_of_le (φ n p) (hA n p hp) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [gaussDens_eq_mvGaussianPDFReal, WithLp.toLp_ofLp] using hle

/-- `α + βΛ ≤ c e^Λ Λ^{-k}` eventually along `Λₙ → ∞` (`c > 0`). -/
theorem eventually_lin_log_le {Λ : ℕ → ℝ} (hΛ : Tendsto Λ atTop atTop) {c : ℝ} (hc : 0 < c) (k α β : ℝ) :
    ∀ᶠ n in atTop, α + β * Λ n ≤ c * Real.exp (Λ n) * Λ n ^ (-k) := by
  have ht := (tendsto_exp_div_rpow_atTop (k + 1)).comp hΛ
  filter_upwards [hΛ.eventually_ge_atTop 1, ht.eventually_ge_atTop ((|α| + |β|) / c)] with n h1 h2
  simp only [Function.comp] at h2
  set x := Λ n with hx
  have hx0 : 0 < x := by linarith
  have hxk : 0 < x ^ (k + 1) := Real.rpow_pos_of_pos hx0 _
  have e : c * Real.exp x * x ^ (-k) = c * (Real.exp x / x ^ (k + 1)) * x := by
    rw [Real.rpow_neg hx0.le, Real.rpow_add hx0, Real.rpow_one]
    have : 0 < x ^ k := Real.rpow_pos_of_pos hx0 _
    field_simp
  rw [e]
  have h3 : |α| + |β| ≤ c * (Real.exp x / x ^ (k + 1)) := by
    rw [div_le_iff₀ hc] at h2; linarith
  have h4 : α + β * x ≤ (|α| + |β|) * x := by
    have := le_abs_self α
    have := le_abs_self β
    nlinarith [abs_nonneg α, abs_nonneg β]
  nlinarith

end Level

section FarProf

open Real P3Model

variable {q r : ℕ}

/-- **The far bound for the profile criterion from the far link** (unknown smoothness): if the criterion is at most
`Lreml + Dpr` (`Lpr = Lreml + Dpr`, `D` regressors/contrasts over the far-link covariance data `L.C`, the REML
criterion the contrast log-likelihood ratio), then under `AssABunif` and `bandK` its far bound holds on
`P3far M iβ Lh C₀ U H` for every `C₀ ≥ 1`. Proof: on the far region `Dpr ≤ (r₀/2) log λₙ`,
`λₙ = max(1, C₁/c)(1 + π/hₙ)^{s⁺}` (Loewner bound from the folded densities on the cell), so
`Dpr ≤ α + β log(1/hₙ)`; the REML far bound holds at every level `Kₙ ≤ κₙ/2`, and
`κₙ ≥ c₁ e^{Λₙ} Λₙ^{-(2d+2)}` (`cor_far_grid_a_contrast`) dominates `K + α + βΛₙ`. -/
theorem P3GridFarLinkN.farBound_prof {M : P3Model q r} {G : P3Grid M} {iβ : Fin q} {Lh : ℕ → ℝ}
    {U : ℕ → Set (P3Vec q)} {H : Set (P3Vec r)} {N' : Type*} (L : P3GridFarLinkN G iβ Lh U H N')
    {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hc : P3IsCovAt M Sig dSig)
    {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q N' r₀) (hDC : D.C = L.C)
    (hL : ∀ n p ω, M.Lreml n p.1 p.2 ω =
      Real.log (mvGaussianPDFReal (D.contrastCov.Sig n (L.φ n p).1 (L.φ n p).2)
          (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω))) /
        mvGaussianPDFReal (D.contrastCov.Sig n 0 D.contrastCov.η₀)
          (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))))
    {Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ}
    (hLik : ∀ n p ω, Lik n p.1 p.2 ω ≤ M.Lreml n p.1 p.2 ω + D.Dpr n (L.φ n p).1 (L.φ n p).2) :
    G.AssABunif → G.bandK → ∀ C0 : ℝ, 1 ≤ C0 → P3FarBoundLik M Lik (P3far M iβ Lh C0 U H) := by
  intro hAu hbK C0 hC0
  obtain ⟨c, Cc, Acl, sm, sp, Msc, sexp, F', hc0, hcC, hsm, hA, hMsc, hclass, hF, hscore⟩ := L.class_of hAu
  obtain ⟨cb, hcb, hband⟩ := L.band_of hbK
  set A : ℕ → Set ((Fin q → ℝ) × N') := fun n =>
    {θ | ∃ p ∈ P3far M iβ Lh C0 U H n, θ = L.φ n p} with hAdef
  obtain ⟨κ, hκ, ⟨c₁, hc₁, hκlow⟩, hD⟩ := FarGridA.cor_far_grid_a_contrast L.hd L.C D hDC L.B L.hBdot L.hh L.mdes
    L.hinj L.hDo L.hDne L.hdesign L.hRD L.hDb L.e L.f L.hSigGrid L.hFD L.hPU L.hRP L.hPb L.p₀ L.hp₀ L.he₀ hc0 hcC
    hsm hA sexp hclass L.hfpos L.hUc hF hMsc hscore L.iβ' hcb hband hC0 (A := A) (by
      rintro n θ ⟨p, hp, rfl⟩
      exact L.far_of C0 hC0 n p hp)
  have hlaw0 : ∀ n, (M.QM M.η0).map (M.data n) = (multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀)).map WithLp.ofLp := by
    intro n
    have hS0' : Sig n 0 = D.C.Sig n 0 D.C.η₀ := by rw [← hc.Sig_eq, L.hbase, hDC]
    rw [M.Q_data n M.η0, hc.Pn_eq, hS0']
  have hmA : ∀ n, Measurable (fun x : Fin (M.N n) → ℝ =>
      WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 x))) := fun n => by fun_prop
  have hlaw : ∀ n, (M.QM M.η0).map
      (fun ω => WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))) =
      (multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀)).map WithLp.ofLp := by
    intro n
    have e1 : (fun ω => WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))) =
        (fun x : Fin (M.N n) → ℝ => WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 x))) ∘
          M.data n := rfl
    rw [e1, ← AEMeasurable.map_map_of_aemeasurable (hmA n).aemeasurable (hc.data_meas n), hlaw0 n,
      Measure.map_map (hmA n) (by fun_prop)]
    have e2 : ((fun x : Fin (M.N n) → ℝ => WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 x))) ∘
        WithLp.ofLp) = WithLp.ofLp ∘ (AsymptoticStats.matCLM (D.A n)ᵀ) := by
      funext x; simp
    rw [e2, ← Measure.map_map (by fun_prop) (AsymptoticStats.matCLM (D.A n)ᵀ).continuous.measurable,
      AsymptoticStats.map_multivariateGaussian_rect _ _ (D.C.Sig_pd n 0 D.C.η₀).posSemidef, map_zero,
      transpose_transpose]
    rfl
  have hlev := farLevel_of_farDensProb M D.contrastCov
    (fun n ω => AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))
    (fun n => (hmA n).comp_aemeasurable (hc.data_meas n)) hlaw L.φ hL (A := A)
    (fun n p hp => ⟨p, hp, rfl⟩) hD
  -- constants
  obtain ⟨hsm₀, hsp₀, hs₀d, hlo₀, hhi₀, -⟩ := hclass L.p₀ L.hp₀
  set C₁ := foldOneConst Cc (sexp L.p₀) L.d with hC₁
  set a : ℝ := max 1 (C₁ / c) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha1
  have hsp0 : 0 ≤ sp := by
    have : (0 : ℝ) ≤ L.d := Nat.cast_nonneg _
    linarith
  set Λ : ℕ → ℝ := fun n => Real.log (1 / L.h n) with hΛdef
  have hΛ : Tendsto Λ atTop atTop := by
    refine (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp L.hh)).congr (fun n => ?_)
    simp [Λ, one_div]
  have hpos : ∀ᶠ n in atTop, 0 < L.h n := L.hh (self_mem_nhdsWithin)
  have hle1 : ∀ᶠ n in atTop, L.h n ≤ 1 :=
    (tendsto_nhds_of_tendsto_nhdsWithin L.hh).eventually (ge_mem_nhds one_pos)
  -- `Dpr = O(log 1/h)` on the far region
  have hDpr : ∀ᶠ n in atTop, ∀ p ∈ P3far M iβ Lh C0 U H n,
      D.Dpr n (L.φ n p).1 (L.φ n p).2 ≤ r₀ / 2 * (Real.log a + sp * (Real.log (1 + π) + Λ n)) := by
    filter_upwards [hpos, hle1] with n hn0 hn1 p hp
    obtain ⟨hPp, -⟩ := L.far_of C0 hC0 n p hp
    obtain ⟨hsmp, hspp, hsd, hlo, -, -⟩ := hclass _ (L.hPU hPp)
    set R : ℝ := 1 + π / L.h n with hR
    have hR1 : 1 ≤ R := by have : 0 ≤ π / L.h n := by positivity
                           linarith
    set lam : ℝ := a * R ^ sp with hlam
    have hlam0 : 0 < lam := mul_pos ha0 (Real.rpow_pos_of_pos (by linarith) _)
    have hq : ∀ x, x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ≤ lam * (x ⬝ᵥ D.C.Sig n (L.φ n p).1 (L.φ n p).2 *ᵥ x) := by
      intro x
      rw [hDC, L.hSigGrid n (0, L.C.η₀), L.hSigGrid n (L.φ n p)]
      refine gridSig_quad_le_of_foldE L.B hn0 L.hBdot (L.mdes n) (L.hFD n _) (L.hFD n _) (fun ω hω => ?_) x
      have hg := L.hFD n (L.φ n p)
      have h1 := foldE_le_cell (sp := sp) hc0 hlo₀ hhi₀ hs₀d hlo hg (le_trans (Nat.cast_nonneg _) hsd.le) (by linarith) hn0 hn1 ω hω
      rw [L.he₀]
      have hf0 : 0 ≤ foldE (L.h n) (L.f (L.e (L.φ n p))) ω := tsum_nonneg fun _ => hg.nonneg _
      have hRp : 0 ≤ R ^ sp := (Real.rpow_pos_of_pos (by linarith) _).le
      calc _ ≤ C₁ / c * R ^ sp * foldE (L.h n) (L.f (L.e (L.φ n p))) ω := h1
        _ ≤ a * R ^ sp * foldE (L.h n) (L.f (L.e (L.φ n p))) ω := by
            gcongr; exact le_max_right _ _
    have hb := MeanData_Dpr_le_of_quad D n _ _ hlam0 hq
    have hloglam : Real.log lam ≤ Real.log a + sp * (Real.log (1 + π) + Λ n) := by
      rw [hlam, Real.log_mul ha0.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
        Real.log_rpow (by linarith)]
      have hRle : R ≤ (1 + π) * (1 / L.h n) := by
        rw [hR]
        have : 1 ≤ 1 / L.h n := by rw [le_div_iff₀ hn0]; linarith
        have : π / L.h n = π * (1 / L.h n) := by ring
        nlinarith [Real.pi_pos]
      have := Real.log_le_log (by linarith) hRle
      rw [Real.log_mul (by positivity) (by positivity)] at this
      have : sp * Real.log R ≤ sp * (Real.log (1 + π) + Λ n) := mul_le_mul_of_nonneg_left this hsp0
      linarith
    calc _ ≤ r₀ / 2 * Real.log lam := hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hloglam (by positivity)
  intro K
  set Kn : ℕ → ℝ := fun n => K + r₀ / 2 * (Real.log a + sp * (Real.log (1 + π) + Λ n)) with hKn
  have hKev : ∀ᶠ n in atTop, Kn n ≤ κ n / 2 := by
    have := eventually_lin_log_le hΛ (half_pos hc₁) (2 * (L.d : ℝ) + 2)
      (K + r₀ / 2 * (Real.log a + sp * Real.log (1 + π))) (r₀ / 2 * sp)
    filter_upwards [this, hκlow] with n h1 h2
    simp only [one_mul] at h2
    simp only [hKn]
    have e : c₁ / 2 * Real.exp (Λ n) * Λ n ^ (-(2 * (L.d : ℝ) + 2)) =
        (c₁ * Real.exp (Real.log (1 / L.h n)) * Real.log (1 / L.h n) ^ (-(2 * (L.d : ℝ) + 2))) / 2 := by
      simp only [Λ]; ring
    rw [e] at h1
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlev Kn hKev)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hDpr] with n hn
  refine measure_mono ?_
  rintro ω ⟨p, hp, hle⟩
  refine ⟨p, hp, ?_⟩
  have h1 := hLik n p ω
  have h2 := hn p hp
  simp only [hKn]
  linarith

end FarProf


section ProfNear

open Real GaussianLean.L2Compression

variable {q r : ℕ} {X : Type*} [MeasurableSpace X] {M : P3Model q r}
  {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- `Lpr = Lreml + Dpr` for the P3 data (`P3RemlPath`). -/
lemma p3Lpr_eq {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀)
    (hLreml : P3RemlPath M D.C D.A D.A_inj) (n : ℕ) (u : P3Vec q) (η : P3Vec r) (ω : M.Ω) :
    p3Lpr D n u η ω = M.Lreml n u η ω + D.Dpr n u.ofLp η := by
  rw [p3Lpr, D.Lpr_eq, hLreml]; rfl

/-- The profile criterion vanishes at `(0, η₀)`. -/
lemma p3Lpr_base {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀)
    (hLreml : P3RemlPath M D.C D.A D.A_inj) (hη : D.C.η₀ = M.η0) (n : ℕ) (ω : M.Ω) :
    p3Lpr D n 0 M.η0 ω = 0 := by
  rw [p3Lpr_eq D hLreml, lreml_base hLreml hη n ω, ← hη]
  simp [MLEJets.MeanE.MeanData.Dpr]

/-- Lower tightness of the profile criterion at `(0, η₀)`. -/
lemma lowerTight_p3Lpr {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀)
    (hLreml : P3RemlPath M D.C D.A D.A_inj) (hη : D.C.η₀ = M.η0) :
    P3LowerTight (M.QM M.η0) (fun n ω => p3Lpr D n 0 M.η0 ω) := by
  intro ε hε
  refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
  have : {ω | p3Lpr D n 0 M.η0 ω < -1} = ∅ := by
    ext ω; simp [p3Lpr_base D hLreml hη n ω]
  simp [this]

/-- **`P3_prof_expand_l2_H` for asymptotic maximisers**: the same conclusion for every asymptotic maximiser of the
profile criterion over `Uₙ × H₁` (same proof; the asymptotic maximisers of `Lpr` are those of `Lreml + D'`, `D'`
the admissible version of `Dpr`). -/
theorem P3_prof_expand_l2_H_asMax {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀)
    (hCv : P3CovLik M D.C) (hM : P3RepMatchesL2 M nobs D.C R V) (hA : P3AllMatchesL2 M D.C R)
    (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R) (hLreml : P3RemlPath M D.C D.A D.A_inj)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    {η₁ : P3Vec r} (hη₁ : η₁ ∈ H1)
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov D.C D.A D.A_inj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov D.C D.A D.A_inj).Sig n 0 D.C.η₀)))
    (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r) (hmax : M.IsAsMax (p3Lpr D) U H1 uh eh) :
    M.Expand uh M.η0 := by
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo D.C D.A n D.C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto D.C D.A_inj D.card hop i j).congr fun n => by rw [hCv.Γ_eq n]
  have hLpr := p3Lpr_eq D hLreml
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, -, -, h5, hE, hN, -, -⟩ := id hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, hmix, hder⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  obtain ⟨D', hD', hDev⟩ := D.dAdm_Dpr_ev_l2 hM.whitens hM.η₀_eq hc₁ hspec hE' hbdd hMenv
    (ball_toLp_preimage hP.calU_ball) hU
  obtain ⟨Cd, hCd⟩ := hD'.1
  have hDb : ∀ n, ∀ u ∈ U n, ∀ η ∈ H1, |D' n u.ofLp η| ≤ Cd := fun n u hu η hη =>
    hCd n u.ofLp (by simpa using hu) η (hP.H1_sub hη)
  have hm : M.IsAsMax (fun n u η ω => M.Lreml n u η ω + D' n u.ofLp η) U H1 uh eh := by
    unfold P3Model.IsAsMax
    refine hmax.congr' (hDev.mono fun n hn => ?_)
    simp only [hLpr, hn]
  obtain ⟨hd3A, hZA, hrateA⟩ := p3Reml_inputs_l2_D hCv hM hA hR hS D.A D.A_inj D.card hLreml hAll hη₁
    (by rw [← hCv.η₀_eq]; exact hcontig) hDb hm
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  exact MLEJets.MeanE.expand_euclid_D (M.QM M.η0) M.η0 hP.H1_sub hAll.1.U_ball hD' hm hd3A hZA hrateA
    (Eventually.of_forall fun n => MLEJets.RemlFin.contrInfo_isSymm D.C D.A n D.C.η₀)
    (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hΓA (hCv.convP_remlScore_sub D.A_inj D.card hop)

end ProfNear

section GlobalProf

open P3Model P3Grid

variable {q r d : ℕ} {M : P3Model q r} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:globalmle` for the profile likelihood (no nuisance) on grids** (profile counterpart of
`P3_thm_globalmle_reml_lan_dN`): the near-region inputs, the `L²` links and `L2RemlSide`, regressors/contrasts `D`
over the model's covariance data with the REML path, envelopes uniformly small, and the **profile far bound**
(`P3GridFarLinkN.farBound_prof`). Every exact maximiser of the profile criterion over `Uₙ` satisfies
`ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `ûₙ ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_globalmle_prof_lan_dN (hcA : P3IsCovAt M Sig dSig) {r₀ : ℕ}
    (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀) (hCv : P3CovLik M D.C) (nobs : ℕ → ℝ) {X : Type*}
    [MeasurableSpace X] {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hM : P3RepMatchesL2 M nobs D.C R V) (hA : P3AllMatchesL2 M D.C R) (hR : P3RegMatchesL2 M R)
    (hS : L2RemlSide R) (hLreml : P3RemlPath M D.C D.A D.A_inj)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : M.Local nobs) (hF5 : M.HypF5)
    (hclt : TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ))
    (hP : M.HypP calU U {M.η0} {M.η0})
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * 1) calU) {M.η0})
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh 1 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh 1 U))
    (hfarP : P3FarBoundLik M (p3Lpr D) (P3far M iβ Lh 1 U {M.η0}))
    (hAu : G.AssABunif) (hKiii : G.AssKiii) :
    ∀ uh eh, M.IsMax (p3Lpr D) U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  intro uh eh hmax
  have hall := allHyp_near_one hcA LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec hAu hKiii
    (Or.inl rfl) subset_rfl isClosed_singleton ⟨M.η0, rfl⟩
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ ({M.η0} : Set (P3Vec r)),
      (u, η) ∈ P3far M iβ Lh 1 U {M.η0} n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hη⟩
    by_contra hc'
    exact hnu ⟨hu, lt_of_not_ge hc'⟩
  have h0' : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := max_in_near_lik M hcov h0' rfl hfarP (lowerTight_p3Lpr D hLreml hCv.η₀_eq) (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  have hm := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  have hexp : M.Expand uh M.η0 := P3_prof_expand_l2_H_asMax D hCv hM hA hR hS hLreml hMenv hall
    (show M.η0 ∈ ({M.η0} : Set (P3Vec r)) from rfl) (by rw [hCv.η₀_eq]; exact AsymptoticStats.Contig.refl _)
    uh eh hm
  exact ⟨hexp, fun hm' => M.asN_of_expand hexp hclt hΓn hΓ hm'⟩

end GlobalProf

end MLEJets.Bridge
