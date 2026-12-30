import MLEJets.Bridge.GridMaternNuisBand
import MLEJets.Bridge.GridCentFarLink
import MLEJets.Bridge.ComposePart3FarLinkN
/-!
# The `band_of` shape of the uniform-range band separation (towards `P3GridFarLinkN` over `H`, Matérn)

Paper: `source/part3.tex` `thm:jointbeta` (l. 747–752, proof l. 787–789), `ex:globalmatern` (ii).

* **`ncentBandK_box_nuis_zero`**: `ncentBandK_box_nuis` read at the shift `a = 0` of the infimum: the unshifted
  form `c·min((β-β₀)²,1) ≤ hᵈ ∫_band min(x², 1)` required by the `band_of` field of `P3GridFarLinkN`, with one
  constant for all ranges `0 < a ≤ Amax` and all `ϑ ∈ Θ ⊆ nBox`.
* **`nL_grad_unif`**: `|∇_ω log f_{ϑ,a}| ≤ C w₁(ω)`, one `C` for all `a ≥ am > 0` and `ϑ ∈ nBox`.
* **`nL_inFarClass_unif`**: `f_{ϑ,a} ∈ 𝒢(c, C, A, 2β)` (`InFarClass`, the far-region class of `sec:far-brackets`)
  with one `(c, C, A)` for all `a ∈ [am, aM]` and `ϑ ∈ nBox` (`d < 2βl`): the `InFarClass` part of the `class_of`
  field of a far link `P3GridFarLinkN ... H` with the range in `H` (`thm:jointbeta` proof, l. 787–789).
* **`nlogR_score`**: in raw coordinates `v = (τ, β, a)`, `log f_v(ω) = τ - β log(a + |ω|²)` has its `v`-derivative
  bounded by `M(1 + log(1+|ω|))` uniformly on `{am ≤ a ≤ aM, |β| ≤ B}`: the score part of `class_of`.
* **`nR_class_of`**: the full conclusion of the `class_of` field of `P3GridFarLinkN` (`q' = 3`, raw coordinates
  `(τ, β, a)`), for any `f` equal to `exp(τ - β log(a+|ω|²))` on `U' ⊆ nRBox = (τl,τu) × (βl,βu) × [am,aM]`.
* **`nR_band_of`**: the conclusion of the `band_of` field in the same raw coordinates (`iβ' = 1`,
  `p₀ = (τ₀, β₀, a₀)`), for `f` as above on `P ⊆ nRBox` and at `p₀`.
* **`nfClip`, `nfClip_class`, `nfClip_foldDens`, `nfarCov`**: the clipped raw density (`exp(τ - β log(a+|ω|²))` on
  `nRBox`, the truth `p₀` off it), its class bounds at every `v`, and the far covariance data
  `Σₙ(v, η) = Σ_{hₙ}[f_{e(v,η)}]` over `(Fin 2 → ℝ) × P3Vec 1` for any coordinate map `e` (fields `C`, `f`,
  `hSigGrid` (by `rfl`), `hFD` of a far link over `H`).
* **`nFarLink`**: a `P3GridFarLinkN G iβ Lh U H (P3Vec 1)` for any model `M` (parameters `P3Vec 2 × P3Vec 1`) and
  grid `G`, from the Matérn far data above; the remaining inputs are the model-side ones only: a coordinate map
  `φ` with `Σₙ^M = Σₙ^{nfarCov} ∘ φₙ` (`hφ`, `hbase`) and the far-region inclusion `far_of`.

No `sorry`, no `axiom`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge

variable {d : ℕ}

/-- **Band separation, unshifted, uniform in the range**: `ncentBandK_box_nuis` at the shift `0`. -/
theorem ncentBandK_box_nuis_zero (hd : 1 ≤ d) {e₀ : P3Vec 1} (ha₀ : 0 < e₀.ofLp 0) {Amax : ℝ}
    (hA₀ : e₀.ofLp 0 ≤ Amax) {τ₀ β₀ τl τu βl βu : ℝ}
    (hβl : (d : ℝ) < 2 * βl) (hlo : βl < β₀) (hhi : β₀ < βu) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (htend : Tendsto h atTop (𝓝 0)) {Θ : Set (Jet 0)} (hΘU : Θ ⊆ nBox τl τu βl βu) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Θ, ∀ e : P3Vec 1, 0 < e.ofLp 0 → e.ofLp 0 ≤ Amax →
      1 / Real.log (1 / h n) ≤ |x.2.2 - β₀| →
      c * min ((x.2.2 - β₀) ^ 2) 1 ≤ h n ^ d * ∫ ω in (GaussianLean.closedAnnulus (π / (4 * h n))
        (π / (2 * h n)) : Set (EuclideanSpace ℝ (Fin d))), min ((GaussianLean.TaperGrid.logRatioFold (h n)
          (fun ξ => Real.exp (nL (d := d) e x ξ)) (fun ξ => Real.exp (nL (d := d) e₀ (nX0 τ₀ β₀) ξ)) ω) ^ 2) 1 := by
  obtain ⟨c, hc, hev⟩ := ncentBandK_box_nuis hd ha₀ hA₀ hβl hlo hhi hh htend hΘU
  refine ⟨c, hc, hev.mono fun n hn x hx e he1 he2 hfar => ?_⟩
  refine (hn x hx e he1 he2 hfar).trans ?_
  have hbdd : BddBelow (Set.range fun a : ℝ => h n ^ d * ∫ ω in (GaussianLean.closedAnnulus (π / (4 * h n))
        (π / (2 * h n)) : Set (EuclideanSpace ℝ (Fin d))), min ((GaussianLean.TaperGrid.logRatioFold (h n)
          (fun ξ => Real.exp (nL (d := d) e x ξ)) (fun ξ => Real.exp (nL (d := d) e₀ (nX0 τ₀ β₀) ξ)) ω - a) ^ 2) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact mul_nonneg (pow_nonneg (hh n).le _) (integral_nonneg fun ω => le_min (sq_nonneg _) zero_le_one)
  have := ciInf_le hbdd 0
  simpa only [sub_zero] using this


/-- **Uniform `ω`-gradient bound**: `|∇_ω log f_{ϑ,a}(ω)| ≤ C w₁(ω)` for all `a ≥ am > 0`, `ϑ ∈ nBox`. -/
theorem nL_grad_unif {τl τu βl βu am : ℝ} (ham : 0 < am) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : P3Vec 1, am ≤ e.ofLp 0 → ∀ x ∈ nBox τl τu βl βu, ∀ ω : Fin d → ℝ,
      gradNorm (nL (d := d) e x) ω ≤ C * Partials19b.wEnv 1 ω := by
  set K₀ := 2 * (1 + 1 / am)
  refine ⟨2 * (|βl| + |βu|) * K₀, by positivity, fun e he x hx ω => ?_⟩
  set a := e.ofLp 0 with hadef
  have hn := nsq_nonneg ω
  have hp : 0 < a + nsq ω := by linarith
  have hpm : 0 < am + nsq ω := by linarith
  have hs := eNorm_nonneg ω
  have e1 : Partials19b.eNorm ω * (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 1 ω :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ hpm (by linarith)) hs).trans (mul_inv_le_wEnv_one ham ω)
  have hb : |x.2.2| ≤ |βl| + |βu| := nBox_b hx
  have hD : HasDerivAt (fun r => x.1 - x.2.2 * Real.log (a + r)) (-(x.2.2 * (1 / (a + nsq ω)))) (nsq ω) := by
    have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').const_mul x.2.2 |>.const_sub x.1
    simpa using this
  have hfun : nL (d := d) e x = fun ω => (fun r => x.1 - x.2.2 * Real.log (a + r)) (nsq ω) := rfl
  rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
  rw [abs_neg, abs_mul, one_div, abs_of_pos (inv_pos.2 hp)]
  have h0 : 0 ≤ Partials19b.eNorm ω * (a + nsq ω)⁻¹ := by positivity
  have : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω = 2 * |x.2.2| * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) := by ring
  rw [this, mul_assoc (2 * (|βl| + |βu|))]
  exact mul_le_mul (by linarith) e1 h0 (by positivity)

/-- **The far-region class, uniform in the range**: one `(c, C, A)` with `f_{ϑ,a} ∈ 𝒢(c, C, A, 2β)` for all
`a ∈ [am, aM]` (`am > 0`) and `ϑ ∈ nBox τl τu βl βu` (`d < 2βl`). -/
theorem nL_inFarClass_unif {τl τu βl βu am aM : ℝ} (ham : 0 < am) (hamM : am ≤ aM)
    (hβl : (d : ℝ) < 2 * βl) :
    ∃ c Cc Acl : ℝ, 0 < c ∧ c ≤ Cc ∧ 0 ≤ Acl ∧ ∀ e : P3Vec 1, am ≤ e.ofLp 0 → e.ofLp 0 ≤ aM →
      ∀ x ∈ nBox τl τu βl βu, InFarClass c Cc Acl (2 * x.2.2) (fun ω => Real.exp (nL (d := d) e x ω)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβl0 : 0 < βl := by linarith
  obtain ⟨c, C, hc, hb⟩ := nL_ellip_unif (d := d) (τl := τl) (τu := τu) (βu := βu) ham hamM hβl0
  obtain ⟨Cg, hCg, hg⟩ := nL_grad_unif (d := d) (τl := τl) (τu := τu) (βl := βl) (βu := βu) ham
  set K := max 1 √(d : ℝ) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  set c' := c * K ^ (-(2 * |βu|)) with hc'def
  have hc' : 0 < c' := by positivity
  set A := √(d : ℝ) * Cg with hAdef
  have hA : 0 ≤ A := by positivity
  refine ⟨c', max C c', A * K, hc', le_max_right _ _, by positivity, fun e he1 he2 x hx => ?_⟩
  set a := e.ofLp 0 with hadef
  have ha : 0 < a := lt_of_lt_of_le ham he1
  have hβ1 : βl < x.2.2 := hx.2.2.1
  have hβ2 : x.2.2 < βu := hx.2.2.2
  have hs : (d : ℝ) < 2 * x.2.2 := by linarith
  have hpos : ∀ ω : Fin d → ℝ, a + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
  have hcd : ContDiff ℝ 1 (nL (d := d) e x) :=
    contDiff_const.sub (contDiff_const.mul ((contDiff_const.add contDiff_nsq).log hpos))
  have hcl := inFarClass_of_euclid (f := fun ω => Real.exp (nL (d := d) e x ω)) hc.le hA hs
    (fun η => by
      have := (hb e he1 he2 x hx η).1
      rw [eNorm_eq_norm_toLp, show -2 * x.2.2 = -(2 * x.2.2) by ring] at this
      exact this)
    (fun η => by
      have := (hb e he1 he2 x hx η).2
      rw [eNorm_eq_norm_toLp, show -2 * x.2.2 = -(2 * x.2.2) by ring] at this
      exact this)
    hcd.continuous.rexp.measurable
    (fun η => by simp only [nL, nsq_neg])
    (fun y => (Real.exp (nL (d := d) e x (WithLp.ofLp y)) • fderiv ℝ (nL (d := d) e x) (WithLp.ofLp y)).comp
      ofLpCLM)
    (fun y _ => (((hcd.differentiable one_ne_zero (WithLp.ofLp y)).hasFDerivAt).exp).comp y
      ofLpCLM.hasFDerivAt)
    (fun y _ => by
      set η := WithLp.ofLp y
      have hdx : DifferentiableAt ℝ (nL (d := d) e x) η := hcd.differentiable one_ne_zero η
      have h1 : ‖fderiv ℝ (nL (d := d) e x) η‖ ≤ A * (1 + ‖y‖)⁻¹ := by
        calc ‖fderiv ℝ (nL (d := d) e x) η‖ ≤ √(d : ℝ) * gradNorm (nL (d := d) e x) η :=
              norm_fderiv_le_sqrt_mul_gradNorm hdx
          _ ≤ √(d : ℝ) * (Cg * Partials19b.wEnv 1 η) := mul_le_mul_of_nonneg_left (hg e he1 x hx η) (Real.sqrt_nonneg _)
          _ = A * (1 + ‖y‖)⁻¹ := by
              rw [wEnv_one, eNorm_eq_norm_toLp, WithLp.toLp_ofLp]; ring
      calc ‖(Real.exp (nL (d := d) e x η) • fderiv ℝ (nL (d := d) e x) η).comp ofLpCLM‖
          ≤ ‖Real.exp (nL (d := d) e x η) • fderiv ℝ (nL (d := d) e x) η‖ *
              ‖(ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Real.exp (nL (d := d) e x η) • fderiv ℝ (nL (d := d) e x) η‖ * 1 :=
            mul_le_mul_of_nonneg_left norm_ofLpCLM_le (norm_nonneg _)
        _ = Real.exp (nL (d := d) e x η) * ‖fderiv ℝ (nL (d := d) e x) η‖ := by
            rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (nL (d := d) e x η) * (A * (1 + ‖y‖)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A * (1 + ‖y‖)⁻¹ * Real.exp (nL (d := d) e x η) := by ring)
  refine InFarClass.mono hcl ?_ (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1
    (by have := le_abs_self βu; linarith)) hc.le

/-- The raw-coordinate log density `(τ, β, a) ↦ τ - β log(a + |ω|²)` (Matérn with the range as a coordinate). -/
def nlogR (ω : Fin d → ℝ) (v : Fin 3 → ℝ) : ℝ := v 0 - v 1 * Real.log (v 2 + nsq ω)

/-- Its `v`-derivative. -/
def nlogR' (ω : Fin d → ℝ) (v : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 - Real.log (v 2 + nsq ω) • ContinuousLinearMap.proj 1 -
    (v 1 / (v 2 + nsq ω)) • ContinuousLinearMap.proj 2

theorem hasFDerivAt_nlogR (ω : Fin d → ℝ) {v : Fin 3 → ℝ} (hv : 0 < v 2) :
    HasFDerivAt (nlogR ω) (nlogR' ω v) v := by
  have hp : 0 < v 2 + nsq ω := by linarith [nsq_nonneg ω]
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) v
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) v
  have h2 := ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) v).add_const (nsq ω)).log hp.ne'
  refine (h0.sub (h1.mul h2)).congr_fderiv ?_
  ext i
  simp [nlogR']
  ring

/-- **The score bound in raw coordinates, uniform on `{am ≤ a ≤ aM, |β| ≤ B}`**. -/
theorem nlogR_score {am aM B : ℝ} (ham : 0 < am) (hamM : am ≤ aM) :
    ∃ Msc : ℝ, 0 ≤ Msc ∧ ∀ (ω : Fin d → ℝ) (v : Fin 3 → ℝ), am ≤ v 2 → v 2 ≤ aM → |v 1| ≤ B → ∀ i,
      |nlogR' ω v (Pi.single i 1)| ≤
        Msc * (1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)) := by
  refine ⟨1 + |Real.log am| + Real.log (aM + 1) + 2 + |B| / am, by
    have := Real.log_nonneg (show (1 : ℝ) ≤ aM + 1 by linarith)
    have := abs_nonneg (Real.log am); have : 0 ≤ |B| / am := by positivity
    linarith, fun ω v h1 h2 hB i => ?_⟩
  set t := ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hns : nsq ω = t ^ 2 := by rw [← eNorm_sq, eNorm_eq_norm_toLp]
  have hl0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hp : 0 < v 2 + nsq ω := by linarith [nsq_nonneg ω]
  have hBn : 0 ≤ |B| := abs_nonneg _
  have hlam : 0 ≤ Real.log (aM + 1) := Real.log_nonneg (by linarith)
  -- `|log(a + |ω|²)| ≤ |log am| + log(aM+1) + 2 log(1+t)`
  have hlog : |Real.log (v 2 + nsq ω)| ≤ |Real.log am| + Real.log (aM + 1) + 2 * Real.log (1 + t) := by
    rw [abs_le]; constructor
    · have : Real.log am ≤ Real.log (v 2 + nsq ω) :=
        Real.log_le_log ham (by linarith [nsq_nonneg ω])
      have := neg_abs_le (Real.log am); linarith
    · have hup : v 2 + nsq ω ≤ (aM + 1) * (1 + t) ^ 2 := by rw [hns]; nlinarith
      have := Real.log_le_log hp hup
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at this
      push_cast at this
      have := abs_nonneg (Real.log am); linarith
  have hfrac : |v 1 / (v 2 + nsq ω)| ≤ |B| / am := by
    rw [abs_div, abs_of_pos hp]
    exact div_le_div₀ hBn ((hB).trans (le_abs_self B)) ham (by linarith [nsq_nonneg ω])
  have hfrac0 : 0 ≤ |B| / am := by positivity
  have hX : 0 ≤ |Real.log am| + Real.log (aM + 1) := by have := abs_nonneg (Real.log am); linarith
  fin_cases i <;> simp [nlogR']
  · nlinarith
  · nlinarith
  · nlinarith

/-- The raw box `(τl,τu) × (βl,βu) × [am,aM]` in coordinates `(τ, β, a)`. -/
def nRBox (τl τu βl βu am aM : ℝ) : Set (Fin 3 → ℝ) :=
  {v | v 0 ∈ Set.Ioo τl τu ∧ v 1 ∈ Set.Ioo βl βu ∧ v 2 ∈ Set.Icc am aM}

lemma nlogR_eq_nL (ω : Fin d → ℝ) (v : Fin 3 → ℝ) :
    nlogR ω v = nL (d := d) (WithLp.toLp 2 (fun _ => v 2) : P3Vec 1) (v 0, 0, v 1) ω := rfl

/-- **The `class_of` conclusion of a far link over `Θ × H` for the Matérn model in raw coordinates `(τ, β, a)`**
(`thm:jointbeta` proof, l. 787–789: each `f_{ϑ,η}` lies in the class of `ass:K`(i) with common constants, and the
score in `(ϑ, η)` grows at most logarithmically). -/
theorem nR_class_of {τl τu βl βu am aM : ℝ} (ham : 0 < am) (hamM : am ≤ aM) (hβl : (d : ℝ) < 2 * βl)
    {U' : Set (Fin 3 → ℝ)} (hU' : U' ⊆ nRBox τl τu βl βu am aM) (f : (Fin 3 → ℝ) → (Fin d → ℝ) → ℝ)
    (hf : ∀ v ∈ U', ∀ ω, f v ω = Real.exp (nlogR ω v)) :
    ∃ (c Cc Acl sm sp Msc : ℝ) (sexp : (Fin 3 → ℝ) → ℝ)
      (F' : (Fin d → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ),
    0 < c ∧ c ≤ Cc ∧ (d : ℝ) < sm ∧ 0 ≤ Acl ∧ 0 ≤ Msc ∧
    (∀ p ∈ U', sm ≤ sexp p ∧ sexp p + 1 ≤ sp ∧ InFarClass c Cc Acl (sexp p) (f p)) ∧
    (∀ ω, ∀ x ∈ U', HasFDerivWithinAt (fun p => Real.log (f p ω)) (F' ω x) U' x) ∧
    (∀ ω, ∀ x ∈ U', ∀ a, |F' ω x (Pi.single a 1)| ≤
      Msc * (1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖))) := by
  obtain ⟨c, Cc, Acl, hc, hcC, hA, hcl⟩ := nL_inFarClass_unif (d := d) (τl := τl) (τu := τu) (βu := βu)
    ham hamM hβl
  obtain ⟨Msc, hMsc, hsc⟩ := nlogR_score (d := d) (B := |βl| + |βu|) ham hamM
  refine ⟨c, Cc, Acl, 2 * βl, 2 * |βu| + 1, Msc, fun v => 2 * v 1, nlogR', hc, hcC, hβl, hA, hMsc,
    fun v hv => ?_, fun ω v hv => ?_, fun ω v hv i => ?_⟩
  · obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hU' hv
    refine ⟨by linarith, by have := le_abs_self βu; linarith, ?_⟩
    have hfe : f v = fun ω => Real.exp (nL (d := d) (WithLp.toLp 2 (fun _ => v 2) : P3Vec 1) (v 0, 0, v 1) ω) :=
      funext fun ω => (hf v hv ω).trans (by rw [nlogR_eq_nL])
    rw [hfe]
    exact hcl _ h2 h2' (v 0, 0, v 1) ⟨⟨h0, h0'⟩, trivial, h1, h1'⟩
  · have h2 : 0 < v 2 := lt_of_lt_of_le ham (hU' hv).2.2.1
    refine (hasFDerivAt_nlogR ω h2).hasFDerivWithinAt.congr (fun w hw => ?_) ?_
    · rw [hf w hw, Real.log_exp]
    · rw [hf v hv, Real.log_exp]
  · obtain ⟨-, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hU' hv
    refine hsc ω v h2 h2' ?_ i
    have a1 := neg_abs_le βl; have a2 := le_abs_self βu; have a3 := abs_nonneg βl; have a4 := abs_nonneg βu
    rw [abs_le]; constructor <;> linarith

/-- **The `band_of` conclusion of a far link over `Θ × H` in raw coordinates `(τ, β, a)`** (`ex:globalmatern` (ii),
uniform in the range). -/
theorem nR_band_of (hd : 1 ≤ d) {τ₀ β₀ a₀ τl τu βl βu am aM : ℝ} (ha₀ : 0 < a₀) (hA₀ : a₀ ≤ aM)
    (hβl : (d : ℝ) < 2 * βl) (hlo : βl < β₀) (hhi : β₀ < βu) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (htend : Tendsto h atTop (𝓝 0)) (ham : 0 < am) {P : Set (Fin 3 → ℝ)} (hP : P ⊆ nRBox τl τu βl βu am aM)
    (f : (Fin 3 → ℝ) → (Fin d → ℝ) → ℝ) (hf : ∀ v ∈ P, ∀ ω, f v ω = Real.exp (nlogR ω v))
    {p₀ : Fin 3 → ℝ} (hp₀ : p₀ = ![τ₀, β₀, a₀]) (hf₀ : ∀ ω, f p₀ ω = Real.exp (nlogR ω p₀)) :
    ∃ cb : ℝ, 0 < cb ∧ ∀ᶠ n in atTop, ∀ p ∈ P, 1 / Real.log (1 / h n) ≤ |p 1 - p₀ 1| →
      cb * min ((p 1 - p₀ 1) ^ 2) 1 ≤ h n ^ d * ∫ ω in (closedAnnulus (π / (4 * h n)) (π / (2 * h n)) :
        Set (EuclideanSpace ℝ (Fin d))), min (logRatioFold (h n) (f p) (f p₀) ω ^ 2) 1 := by
  set e₀ : P3Vec 1 := WithLp.toLp 2 (fun _ => a₀)
  have he₀ : e₀.ofLp 0 = a₀ := rfl
  obtain ⟨c, hc, hev⟩ := ncentBandK_box_nuis_zero (d := d) hd (e₀ := e₀) (Amax := aM) (by rw [he₀]; exact ha₀)
    (by rw [he₀]; exact hA₀) (τ₀ := τ₀) hβl hlo hhi hh htend (subset_refl (nBox τl τu βl βu))
  refine ⟨c, hc, hev.mono fun n hn v hv hfar => ?_⟩
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hP hv
  have hb : p₀ 1 = β₀ := by simp [hp₀]
  rw [hb] at hfar ⊢
  have hfv : f v = fun ω => Real.exp (nL (d := d) (WithLp.toLp 2 (fun _ => v 2) : P3Vec 1) (v 0, 0, v 1) ω) :=
    funext fun ω => (hf v hv ω).trans (by rw [nlogR_eq_nL])
  have hfp : f p₀ = fun ω => Real.exp (nL (d := d) e₀ (nX0 τ₀ β₀) ω) :=
    funext fun ω => (hf₀ ω).trans (by rw [nlogR_eq_nL, hp₀]; rfl)
  rw [hfv, hfp]
  exact hn (v 0, 0, v 1) ⟨⟨h0, h0'⟩, trivial, h1, h1'⟩ _ (lt_of_lt_of_le ham h2) h2' hfar

open Classical in
/-- The clipped raw density: `exp(τ - β log(a+|ω|²))` on `nRBox`, the one at `p₀` off it. -/
def nfClip (τl τu βl βu am aM : ℝ) (p₀ v : Fin 3 → ℝ) (ω : Fin d → ℝ) : ℝ :=
  if v ∈ nRBox τl τu βl βu am aM then Real.exp (nlogR ω v) else Real.exp (nlogR ω p₀)

lemma nfClip_of_mem {τl τu βl βu am aM : ℝ} {p₀ v : Fin 3 → ℝ} (hv : v ∈ nRBox τl τu βl βu am aM) (ω : Fin d → ℝ) :
    nfClip τl τu βl βu am aM p₀ v ω = Real.exp (nlogR ω v) := by
  unfold nfClip; rw [ite_eq_left hv]

/-- **Class bounds of the clipped density at every `v`** (one `(c, C, A)`, `p₀ ∈ nRBox`). -/
theorem nfClip_class {τl τu βl βu am aM : ℝ} (ham : 0 < am) (hamM : am ≤ aM) (hβl : (d : ℝ) < 2 * βl)
    {p₀ : Fin 3 → ℝ} (hp₀ : p₀ ∈ nRBox τl τu βl βu am aM) :
    ∃ c Cc Acl : ℝ, 0 < c ∧ c ≤ Cc ∧ 0 ≤ Acl ∧ ∀ v : Fin 3 → ℝ, ∃ s : ℝ,
      InFarClass c Cc Acl s (nfClip (d := d) τl τu βl βu am aM p₀ v) := by
  obtain ⟨c, Cc, Acl, hc, hcC, hA, hcl⟩ := nL_inFarClass_unif (d := d) (τl := τl) (τu := τu) (βu := βu)
    ham hamM hβl
  refine ⟨c, Cc, Acl, hc, hcC, hA, fun v => ?_⟩
  have key : ∀ w ∈ nRBox τl τu βl βu am aM,
      InFarClass c Cc Acl (2 * w 1) (fun ω => Real.exp (nlogR (d := d) ω w)) := fun w hw => by
    have hx : ((w 0, 0, w 1) : Jet 0) ∈ nBox τl τu βl βu := ⟨hw.1, trivial, hw.2.1⟩
    exact hcl (WithLp.toLp 2 (fun _ => w 2)) hw.2.2.1 hw.2.2.2 (w 0, 0, w 1) hx
  by_cases hv : v ∈ nRBox τl τu βl βu am aM
  · refine ⟨2 * v 1, ?_⟩
    have : nfClip (d := d) τl τu βl βu am aM p₀ v = fun ω => Real.exp (nlogR ω v) := by
      funext ω; unfold nfClip; rw [ite_eq_left hv]
    rw [this]; exact key v hv
  · refine ⟨2 * p₀ 1, ?_⟩
    have : nfClip (d := d) τl τu βl βu am aM p₀ v = fun ω => Real.exp (nlogR ω p₀) := by
      funext ω; unfold nfClip; rw [ite_eq_right hv]
    rw [this]; exact key p₀ hp₀

/-- **Every clipped density is a folded density.** -/
theorem nfClip_foldDens {τl τu βl βu am aM : ℝ} (ham : 0 < am) (hamM : am ≤ aM) (hβl : (d : ℝ) < 2 * βl)
    {p₀ : Fin 3 → ℝ} (hp₀ : p₀ ∈ nRBox τl τu βl βu am aM) (v : Fin 3 → ℝ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    FoldDens h (nfClip (d := d) τl τu βl βu am aM p₀ v) := by
  obtain ⟨c, Cc, Acl, hc, -, -, hcl⟩ := nfClip_class (d := d) ham hamM hβl hp₀
  obtain ⟨s, hs, hlo, hhi, hm, hev, -⟩ := hcl v
  exact foldDens_of_bounds hc hlo hhi hs hm hev hh hh1

open Microergodic.CompanionLoc in
/-- **The far covariance data of the Matérn model over `Θ × H`**: `Σₙ(v, η) = Σ_{hₙ}[f_{e(v,η)}]` on the grid
design `hₙm`, `f = nfClip` (the `C` field of a far link `P3GridFarLinkN … H (P3Vec 1)`). -/
def nfarCov {τl τu βl βu am aM : ℝ} (ham : 0 < am) (hamM : am ≤ aM) (hβl : (d : ℝ) < 2 * βl)
    {p₀ : Fin 3 → ℝ} (hp₀ : p₀ ∈ nRBox τl τu βl βu am aM) (e : (Fin 2 → ℝ) × P3Vec 1 → (Fin 3 → ℝ))
    (ηb : P3Vec 1) (N : ℕ → ℕ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hm : ∀ n, Function.Injective (m n)) :
    CovData N 2 (P3Vec 1) where
  Sig n v η := gridSig (dotB d) (h n) (m n) (nfClip τl τu βl βu am aM p₀ (e (v, η)))
  dSig _ _ _ := 0
  η₀ := ηb
  Sig_pd n v η := by
    obtain ⟨c, Cc, Acl, hc, -, -, hcl⟩ := nfClip_class (d := d) ham hamM hβl hp₀
    obtain ⟨s, hs, hlo, hhi, hmeas, hev, -⟩ := hcl (e (v, η))
    exact gridSig_posDef (dotB d) hc hs (hh n) (hh1 n) dotB_apply (hm n) hlo hhi hmeas hev
  dSig_symm _ _ _ := by simp

open Microergodic.CompanionLoc in
/-- **The far link over `Θ × H` for the Matérn model** (`P3GridFarLinkN` with nuisance type `P3Vec 1`): covariance
data `nfarCov`, raw coordinates `P = U' = Q ⊆ nRBox` (convex, bounded, `p₀ = (τ₀,β₀,a₀) ∈ Q`), `iβ' = 1`,
`f = nfClip`, the grid design `G_h = hℤ^d ∩ D`. The model-side inputs `φ`, `hφ`, `hbase`, `far_of` are hypotheses. -/
def nFarLink {M : P3Model 2 1} (G : P3Grid M) (iβ : Fin 2) (U : ℕ → Set (P3Vec 2)) (H : Set (P3Vec 1))
    (hd : 1 ≤ d) {τ₀ β₀ a₀ τl τu βl βu am aM : ℝ} (ham : 0 < am) (hamM : am ≤ aM) (ha₀ : 0 < a₀) (hA₀ : a₀ ≤ aM)
    (hβl : (d : ℝ) < 2 * βl) (hlo : βl < β₀) (hhi : β₀ < βu)
    {Q : Set (Fin 3 → ℝ)} (hQ : Q ⊆ nRBox τl τu βl βu am aM) (hQc : Convex ℝ Q) (hQb : Bornology.IsBounded Q)
    (hp₀Q : (![τ₀, β₀, a₀] : Fin 3 → ℝ) ∈ Q)
    (e : (Fin 2 → ℝ) × P3Vec 1 → (Fin 3 → ℝ)) (ηb : P3Vec 1) (he₀ : e (0, ηb) = ![τ₀, β₀, a₀])
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    (m : ∀ n, Fin (M.N n) → (Fin d → ℤ)) (hm : ∀ n, Function.Injective (m n))
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (φ : ℕ → P3Vec 2 × P3Vec 1 → (Fin 2 → ℝ) × P3Vec 1)
    (hφ : ∀ n p, M.Sig n p.1 p.2 = (nfarCov ham hamM hβl (hQ hp₀Q) e ηb M.N h hh hh1 m hm).Sig n
      (φ n p).1 (φ n p).2)
    (hbase : ∀ n, M.Sig n 0 M.η0 = (nfarCov ham hamM hβl (hQ hp₀Q) e ηb M.N h hh hh1 m hm).Sig n 0 ηb)
    (far_of : ∀ C0 : ℝ, 1 ≤ C0 → ∀ n, ∀ p ∈ P3far M iβ (fun n => Real.log (1 / h n)) C0 U H n,
      e (φ n p) ∈ Q ∧ C0 / Real.log (1 / h n) ≤ |e (φ n p) 1 - (![τ₀, β₀, a₀] : Fin 3 → ℝ) 1|) :
    P3GridFarLinkN G iβ (fun n => Real.log (1 / h n)) U H (P3Vec 1) where
  C := nfarCov ham hamM hβl (hQ hp₀Q) e ηb M.N h hh hh1 m hm
  φ := φ
  hφ := hφ
  hbase := hbase
  d := d
  hd := hd
  B := dotB d
  hBdot := dotB_apply
  h := h
  hh := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hh)
  hLh := fun _ => rfl
  mdes := m
  hinj := hm
  Do := interior Dd
  hDo := isOpen_interior
  hDne := hDint
  hdesign := fun n z hz => (hgrid n z).1 (interior_subset hz)
  RD := max hDd.exists_norm_le.choose 0
  hRD := le_max_right _ _
  hDb := fun n i => (hDd.exists_norm_le.choose_spec _ ((hgrid n _).2 ⟨i, rfl⟩)).trans (le_max_left _ _)
  q' := 3
  e := e
  f := nfClip τl τu βl βu am aM ![τ₀, β₀, a₀]
  hSigGrid := fun _ _ => rfl
  hFD := fun n _ => nfClip_foldDens ham hamM hβl (hQ hp₀Q) _ (hh n) (hh1 n)
  P := Q
  U' := Q
  hPU := subset_rfl
  hUc := hQc
  RP := max hQb.exists_norm_le.choose 0
  hRP := le_max_right _ _
  hPb := fun v hv => (hQb.exists_norm_le.choose_spec _ hv).trans (le_max_left _ _)
  p₀ := ![τ₀, β₀, a₀]
  hp₀ := hp₀Q
  he₀ := he₀
  hfpos := fun v ω => by unfold nfClip; split_ifs <;> exact Real.exp_pos _
  iβ' := 1
  class_of := fun _ => nR_class_of ham hamM hβl hQ _ (fun v hv ω => nfClip_of_mem (hQ hv) ω)
  band_of := fun _ => nR_band_of hd ha₀ hA₀ hβl hlo hhi hh htend ham hQ _
    (fun v hv ω => nfClip_of_mem (hQ hv) ω) rfl (fun ω => nfClip_of_mem (hQ hp₀Q) ω)
  far_of := far_of

end MLEJets.Bridge.MaternNuisD3
