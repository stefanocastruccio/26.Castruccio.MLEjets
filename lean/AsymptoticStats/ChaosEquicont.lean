import AsymptoticStats.MorreyHolder

/-!
# Asymptotic equicontinuity in probability of whitened Gaussian chaos fields

For `y ~ N(0,Σ)`, `BΣBᵀ = I`, a field `w ↦ ½((By)ᵀM(w)(By) - tr M(w)) + c(w)` that is `C¹` within a convex set `K`
(`MatC1On`) has the derivative field `whQuadDer B (M' w) (c' w) y`, whose direction `v` is again a whitened chaos with
matrix `dirMat (M' w) v`. Its `s`-th moments integrated over `K` are bounded by the moment proxies `chaosMom` of the
directional matrices (hypercontractivity, `lintegral_sum_enorm_whitenedQuad_rpow_le`), so by Markov's inequality and
Morrey's inequality in Hölder form (`asymEquicontInProb_of_morrey_tight`) a sequence of such fields whose directional
moments are bounded uniformly on `K` is asymptotically equicontinuous in probability on `K`. Only first derivatives
are used.

## Main results

* `whQuadDer`, `whQuadDer_apply`, `MatC1On.hasFDerivWithinAt_whitenedQuad`, `MatC1On.continuousOn_whQuadDer`;
* `exists_lintegral_setLIntegral_whQuadDer_le`: a measurable majorant `G(y)` of `∫_K ‖∂_w X(y,w)‖^s` with
  `E G ≤ C ∫_K ∑ᵢ chaosMom s (∂_{bᵢ}M) (∂_{bᵢ}c)`;
* `asymEquicontInProb_whitenedQuad`: the sequence version (data `yₙ` with law `N(0,Σₙ)` on any probability space);
* `AsymEquicontInProb.congr_ae`: transfer along a.s. equal paths.

All class 1 (no `sorry`, no `axiom`).
-/

open MeasureTheory Set Filter Module Matrix ProbabilityTheory GaussianLean
open scoped ENNReal Topology

namespace AsymptoticStats

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The derivative field of `w ↦ ½((By)ᵀM(w)(By) - tr M(w)) + c(w)` for entry derivatives `M'` and `c'`. -/
noncomputable def whQuadDer (B : Matrix (Fin m) (Fin m) ℝ) (M' : Fin m → Fin m → E →L[ℝ] ℝ) (c' : E →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : E →L[ℝ] ℝ :=
  (∑ a, ∑ b, ((1 / 2) * ((B *ᵥ y.ofLp) a * (B *ᵥ y.ofLp) b - if a = b then 1 else 0)) • M' a b) + c'

/-- Each direction of the derivative field is a whitened chaos with matrix `dirMat M' v`. -/
lemma whQuadDer_apply (B : Matrix (Fin m) (Fin m) ℝ) (M' : Fin m → Fin m → E →L[ℝ] ℝ) (c' : E →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (v : E) :
    whQuadDer B M' c' y v = (1 / 2) * (quadForm (Bᵀ * dirMat M' v * B) y - (dirMat M' v).trace) + c' v := by
  rw [half_quadForm_sub_trace_eq]
  simp [whQuadDer, dirMat]

variable {K : Set E} {M : E → Matrix (Fin m) (Fin m) ℝ} {M' : E → Fin m → Fin m → E →L[ℝ] ℝ} {c : E → ℝ}
  {c' : E → E →L[ℝ] ℝ}

/-- The whitened chaos field has derivative `whQuadDer` within `K`. -/
lemma MatC1On.hasFDerivWithinAt_whitenedQuad (h : MatC1On K M M' c c') (B : Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {w : E} (hw : w ∈ K) :
    HasFDerivWithinAt (fun w => (1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w)
      (whQuadDer B (M' w) (c' w) y) K w := by
  set coef : Fin m → Fin m → ℝ := fun a b =>
    (1 / 2) * ((B *ᵥ y.ofLp) a * (B *ᵥ y.ofLp) b - if a = b then 1 else 0) with hcoef
  have e : (fun w => (1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w) =
      fun w => (∑ a, ∑ b, coef a b * M w a b) + c w :=
    funext fun w => by rw [half_quadForm_sub_trace_eq]
  have hf : HasFDerivWithinAt (fun w => (∑ a, ∑ b, coef a b * M w a b) + c w)
      ((∑ a, ∑ b, coef a b • M' w a b) + c' w) K w :=
    (HasFDerivWithinAt.fun_sum fun a _ => HasFDerivWithinAt.fun_sum fun b _ =>
      (h.deriv_mat a b w hw).const_mul (coef a b)).add (h.deriv_const w hw)
  rw [e]
  exact hf

/-- The derivative field is continuous on `K`. -/
lemma MatC1On.continuousOn_whQuadDer (h : MatC1On K M M' c c') (B : Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ContinuousOn (fun w => whQuadDer B (M' w) (c' w) y) K := by
  unfold whQuadDer
  exact (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
    (h.cont_mat a b).const_smul ((1 / 2) * ((B *ᵥ y.ofLp) a * (B *ᵥ y.ofLp) b - if a = b then 1 else 0))).add
    h.cont_const

end Deriv

section Moment

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {m : ℕ} {ι : Type*} [Fintype ι]

/-- The constant `C_b^s |ι|^{s-1} whMomConst s` of the integrated derivative moment bound. -/
noncomputable def whDerConst (bE : Module.Basis ι ℝ E) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (basisConst bE) ^ s * ((Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s)

lemma whDerConst_ne_top (bE : Module.Basis ι ℝ E) {s : ℝ} (hs : 1 ≤ s) : whDerConst bE s ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _))
      (whMomConst_ne_top hs))

/-- **Integrated derivative moments of a whitened chaos field**: a measurable majorant `G` of
`y ↦ ∫_K ‖∂_w X(y,w)‖^s dμ` with `∫ G dN(0,Σ) ≤ C ∫_K ∑ᵢ chaosMom s (dirMat M'(w) bᵢ) (c'(w) bᵢ) dμ`. -/
theorem exists_lintegral_setLIntegral_whQuadDer_le (μ : Measure E) [SFinite μ] (bE : Module.Basis ι ℝ E)
    {Sg B : Matrix (Fin m) (Fin m) ℝ} (hSg : Sg.PosSemidef) (hB : B * Sg * Bᵀ = 1)
    {M : E → Matrix (Fin m) (Fin m) ℝ} {M' : E → Fin m → Fin m → E →L[ℝ] ℝ} {c : E → ℝ}
    {c' : E → E →L[ℝ] ℝ} {K : Set E} (hKm : MeasurableSet K) (hreg : MatC1On K M M' c c') {s : ℝ}
    (hs1 : 1 ≤ s) :
    ∃ G : EuclideanSpace ℝ (Fin m) → ℝ≥0∞, Measurable G ∧
      (∀ y, ∫⁻ w in K, ‖whQuadDer B (M' w) (c' w) y‖ₑ ^ s ∂μ ≤ G y) ∧
      ∫⁻ y, G y ∂multivariateGaussian 0 Sg ≤
        whDerConst bE s * ∫⁻ w in K, ∑ i, chaosMom s (dirMat (M' w) (bE i)) (c' w (bE i)) ∂μ := by
  classical
  have hs0 : 0 ≤ s := by linarith
  set Mdt : ι → E → Matrix (Fin m) (Fin m) ℝ := fun i w => if w ∈ K then dirMat (M' w) (bE i) else 0 with hMdt
  set cdt : ι → E → ℝ := fun i w => if w ∈ K then c' w (bE i) else 0 with hcdt
  set Db : EuclideanSpace ℝ (Fin m) → E → ℝ≥0∞ := fun y w => ENNReal.ofReal (basisConst bE) *
    ∑ i, ‖(1 / 2) * (quadForm (Bᵀ * Mdt i w * B) y - (Mdt i w).trace) + cdt i w‖ₑ with hDbdef
  have hDb : ∀ y, ∀ w ∈ K, ‖whQuadDer B (M' w) (c' w) y‖ₑ ≤ Db y w := by
    intro y w hw
    refine (enorm_le_basisConst_mul_sum bE _).trans (le_of_eq ?_)
    simp only [Db]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [whQuadDer_apply]
    simp only [Mdt, cdt, hw, ↓reduceIte]
  have hDbm : Measurable (Function.uncurry Db) := by
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
    refine (measurable_whitenedQuad_param (M := Mdt i) (c := cdt i) (fun a b => ?_) ?_ B).eNorm
    · have : (fun w => Mdt i w a b) = fun w => if w ∈ K then M' w a b (bE i) else 0 := by
        funext w; by_cases hw : w ∈ K <;> simp [Mdt, dirMat, hw]
      rw [this]
      exact measurable_ite_of_continuousOn ((hreg.cont_mat a b).clm_apply continuousOn_const) hKm
    · exact measurable_ite_of_continuousOn (hreg.cont_const.clm_apply continuousOn_const) hKm
  have hDbs : Measurable fun p : EuclideanSpace ℝ (Fin m) × E => Db p.1 p.2 ^ s :=
    hDbm.pow_const s
  refine ⟨fun y => ∫⁻ w in K, Db y w ^ s ∂μ, hDbs.lintegral_prod_right', fun y => ?_, ?_⟩
  · exact setLIntegral_mono' hKm fun w hw => ENNReal.rpow_le_rpow (hDb y w hw) hs0
  · rw [lintegral_lintegral_swap hDbs.aemeasurable]
    rw [← lintegral_const_mul' _ _ (whDerConst_ne_top bE hs1)]
    refine setLIntegral_mono' hKm fun w hw => ?_
    have hrw : ∀ y, Db y w ^ s = ENNReal.ofReal (basisConst bE) ^ s * (∑ i,
        ‖(1 / 2) * (quadForm (Bᵀ * dirMat (M' w) (bE i) * B) y - (dirMat (M' w) (bE i)).trace) +
          c' w (bE i)‖ₑ) ^ s := fun y => by
      simp only [Db, Mdt, cdt, hw, ↓reduceIte]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0]
    simp only [hrw]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top)]
    calc _ ≤ ENNReal.ofReal (basisConst bE) ^ s * ((Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s *
          ∑ i, chaosMom s (dirMat (M' w) (bE i)) (c' w (bE i))) := by
          gcongr
          exact lintegral_sum_enorm_whitenedQuad_rpow_le hSg hB (fun i => hreg.dirMat_symm hw (bE i)) _ hs1
      _ = _ := by simp only [whDerConst]; ring

end Moment

section Sequence

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- **Asymptotic equicontinuity in probability of whitened Gaussian chaos fields** (first derivatives only): data
`yₙ` with law `N(0,Σₙ)`, `BₙΣₙBₙᵀ = I`, fields `Xₙ(w) = ½((Bₙyₙ)ᵀMₙ(w)(Bₙyₙ) - tr Mₙ(w)) + cₙ(w)` that are `C¹`
within a convex compact `K` with nonempty interior (eventually), and directional moments
`chaosMom s (∂_{bᵢ}Mₙ(w)) (∂_{bᵢ}cₙ(w)) ≤ C_g` on `K` for one `s > max 1 dim E` (eventually; e.g.
`tr (∂_{bᵢ}Mₙ)² ≤ C` and `|∂_{bᵢ}cₙ| ≤ C`). Then `Xₙ` is asymptotically equicontinuous in probability on `K`. -/
theorem asymEquicontInProb_whitenedQuad {P : ∀ n, Measure (Ω n)} {k : ℕ → ℕ}
    {y : ∀ n, Ω n → EuclideanSpace ℝ (Fin (k n))} (hy : ∀ n, AEMeasurable (y n) (P n))
    {Sg B : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ} (hlaw : ∀ n, (P n).map (y n) = multivariateGaussian 0 (Sg n))
    (hSg : ∀ n, (Sg n).PosSemidef) (hB : ∀ n, B n * Sg n * (B n)ᵀ = 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (bE : Module.Basis ι ℝ E) {K : Set E} (hK : Convex ℝ K)
    (hKc : IsCompact K) (hKi : (interior K).Nonempty)
    {M : ∀ n, E → Matrix (Fin (k n)) (Fin (k n)) ℝ} {M' : ∀ n, E → Fin (k n) → Fin (k n) → E →L[ℝ] ℝ}
    {c : ℕ → E → ℝ} {c' : ℕ → E → E →L[ℝ] ℝ} (hC1 : ∀ᶠ n in atTop, MatC1On K (M n) (M' n) (c n) (c' n))
    {s : ℝ} (hs1 : 1 < s) (hsk : (finrank ℝ E : ℝ) < s) {Cg : ℝ≥0∞} (hCg : Cg ≠ ⊤)
    (hbd : ∀ᶠ n in atTop, ∀ w ∈ K, ∀ i, chaosMom s (dirMat (M' n w) (bE i)) (c' n w (bE i)) ≤ Cg) :
    AsymEquicontInProb P
      (fun n w ω => (1 / 2) * (quadForm ((B n)ᵀ * M n w * B n) (y n ω) - (M n w).trace) + c n w) K := by
  classical
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKt : μ K ≠ ⊤ := hKc.measure_lt_top.ne
  set A : ℝ≥0∞ := whDerConst bE s * (μ K * ((Fintype.card ι : ℝ≥0∞) * Cg)) with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top (whDerConst_ne_top bE hs1.le)
    (ENNReal.mul_ne_top hKt (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hCg))
  refine asymEquicontInProb_of_morrey_tight μ (D := fun n ω w => whQuadDer (B n) (M' n w) (c' n w) (y n ω))
    hK hKc hKi ?_ ?_ hs1 hsk ?_
  · filter_upwards [hC1] with n hn ω w hw
    exact hn.hasFDerivWithinAt_whitenedQuad (B n) (y n ω) hw
  · filter_upwards [hC1] with n hn ω
    exact hn.continuousOn_whQuadDer (B n) (y n ω)
  intro γ hγ
  by_cases hγt : γ = ⊤
  · exact ⟨0, Eventually.of_forall fun n => hγt ▸ le_top⟩
  refine ⟨(A / γ).toReal + 1, ?_⟩
  have hAγ : A / γ ≠ ⊤ := ENNReal.div_ne_top hAt hγ.ne'
  have hBe : ENNReal.ofReal ((A / γ).toReal + 1) = A / γ + 1 := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hAγ, ENNReal.ofReal_one]
  filter_upwards [hC1, hbd] with n hn hbn
  obtain ⟨G, hGm, hGle, hGint⟩ := exists_lintegral_setLIntegral_whQuadDer_le μ bE (hSg n) (hB n) hKm hn hs1.le
  have hint : ∫⁻ w in K, ∑ i, chaosMom s (dirMat (M' n w) (bE i)) (c' n w (bE i)) ∂μ ≤
      μ K * ((Fintype.card ι : ℝ≥0∞) * Cg) := by
    calc _ ≤ ∫⁻ _ in K, (Fintype.card ι : ℝ≥0∞) * Cg ∂μ := by
          refine setLIntegral_mono' hKm fun w hw => ?_
          calc _ ≤ ∑ _i : ι, Cg := Finset.sum_le_sum fun i _ => hbn w hw i
            _ = _ := by simp
      _ = _ := by rw [setLIntegral_const, mul_comm]
  have hGA : ∫⁻ y, G y ∂multivariateGaussian 0 (Sg n) ≤ A :=
    hGint.trans (mul_le_mul_right hint _)
  have hcomp : ∫⁻ ω, G (y n ω) ∂P n = ∫⁻ y, G y ∂multivariateGaussian 0 (Sg n) := by
    rw [← hlaw n, lintegral_map' hGm.aemeasurable (hy n)]
  have hne0 : A / γ + 1 ≠ 0 := by simp
  have hnet : A / γ + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hAγ, ENNReal.one_ne_top⟩
  calc P n {ω | ENNReal.ofReal ((A / γ).toReal + 1) < ∫⁻ z in K, ‖whQuadDer (B n) (M' n z) (c' n z) (y n ω)‖ₑ ^ s ∂μ}
      ≤ P n {ω | A / γ + 1 ≤ G (y n ω)} := measure_mono fun ω hω => by
        simp only [mem_ofPred_eq, hBe] at hω ⊢
        exact hω.le.trans (hGle _)
    _ ≤ (∫⁻ ω, G (y n ω) ∂P n) / (A / γ + 1) :=
        meas_ge_le_lintegral_div (hGm.comp_aemeasurable (hy n)) hne0 hnet
    _ ≤ A / (A / γ) := by
        rw [hcomp]
        exact ENNReal.div_le_div hGA le_self_add
    _ ≤ γ := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [ENNReal.mul_div_cancel hγ.ne' hγt]

/-- `AsymEquicontInProb` transfers along a.s. equality of the paths on `H`. -/
theorem AsymEquicontInProb.congr_ae {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, E → Ω n → ℝ} {H : Set E}
    (h : AsymEquicontInProb P X H) (hae : ∀ n, ∀ᵐ ω ∂P n, ∀ η ∈ H, Y n η ω = X n η ω) :
    AsymEquicontInProb P Y H := by
  intro ε hε γ hγ
  obtain ⟨δ, hδ, hev⟩ := h ε hε γ hγ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono_ae ?_) hn
  filter_upwards [hae n] with ω hω hY
  obtain ⟨η, hη, η', hη', hd, hle⟩ := hY
  exact ⟨η, hη, η', hη', hd, by rwa [hω η hη, hω η' hη'] at hle⟩

end Sequence

end AsymptoticStats
