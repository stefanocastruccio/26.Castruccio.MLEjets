import MLEJets.Bridge.P1CorVerifyPeriodicLin
import MLEJets.Bridge.P1CorVerifyPeriodicShell
import MLEJets.Bridge.P1CorVerifyPeriodicDom
import GaussianLean.Matrices.TraceInvLimit
import GaussianLean.Lattice.RiemannCells

/-!
# `prop:gdpattern`, the limits of the alias sums and the dominated convergence

Paper: `supp/part1.tex`, proof of `prop:gdpattern`. Everything is written at `h = 1` by the substitution `ω = w/h`.

* `G_scale_56n`: `G_h[f](w/h) = G_1[f(·/h)](w)`;
* **`G_tendsto_56n`**: convergence of the alias sums at `w ≠ 0` in the cell, from pointwise convergence off the origin and
  the domination `B|ξ|^{-S}`, `S > d`;
* **`trI_prod_le_56n`**: the compression bound `|tr(G⁻¹M_aG⁻¹M_b)| ≤ p S_aS_b`;
* `trace_im_56n`: the traces are real;
* **`integral_trI_tendsto_56n`**: the limit of `∫_{C_Λ}` of the normalised integrand.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Periodic

open Real MeasureTheory Matrix Set GaussianLean Filter Topology
open scoped ComplexOrder Pointwise

variable {d p : ℕ}

/-- The Euclidean modulus on `ℝ^d`. -/
def nE (ξ : Fin d → ℝ) : ℝ := ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖

lemma nE_nonneg (ξ : Fin d → ℝ) : 0 ≤ nE ξ := norm_nonneg _

lemma nE_pos {ξ : Fin d → ℝ} (h : ξ ≠ 0) : 0 < nE ξ := by
  unfold nE; rw [norm_pos_iff]; intro h'; exact h (by simpa using congrArg WithLp.ofLp h')

lemma nE_smul {c : ℝ} (hc : 0 ≤ c) (ξ : Fin d → ℝ) : nE (c • ξ) = c * nE ξ := by
  unfold nE; rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc]

lemma norm_le_nE (ξ : Fin d → ℝ) : ‖ξ‖ ≤ nE ξ := by
  simpa [nE] using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))

lemma continuous_nE : Continuous (nE : (Fin d → ℝ) → ℝ) := (PiLp.continuous_toLp 2 _).norm

namespace PerPattern

variable (P : PerPattern d p)

lemma als_scale_56n {h : ℝ} (hh : 0 < h) (w : Fin d → ℝ) (k : Fin d → ℤ) :
    P.als h (h⁻¹ • w) k = h⁻¹ • P.als 1 w k := by
  unfold als; rw [smul_add, smul_smul]; congr 2; field_simp

/-- **Substitution** `ω = w/h` in the alias sums. -/
lemma G_scale_56n {h : ℝ} (hh : 0 < h) (f : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) :
    P.G h f (h⁻¹ • w) = P.G 1 (fun ξ => f (h⁻¹ • ξ)) w := by
  ext r s
  simp only [G, of_apply]
  refine tsum_congr fun k => ?_
  rw [P.als_scale_56n hh, smul_dotProduct, dotProduct_smul, smul_smul, inv_mul_cancel₀ hh.ne', one_smul, one_smul]

lemma G_smul_56n (h c : ℝ) (f : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) :
    P.G h (fun ξ => c * f ξ) w = (c : ℂ) • P.G h f w := by
  ext r s
  simp only [G, of_apply, Matrix.smul_apply, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  push_cast; ring

lemma nE_le_als {w : Fin d → ℝ} (hw : w ∈ P.cell 1) (k : Fin d → ℤ) : nE w ≤ nE (P.als 1 w k) := P.norm_le_als hw k

lemma als_ne_zero_56n {w : Fin d → ℝ} (hw : w ∈ P.cell 1) (hw0 : w ≠ 0) (k : Fin d → ℤ) : P.als 1 w k ≠ 0 := fun h0 => by
  have h1 := P.nE_le_als hw k
  rw [h0] at h1
  have h2 := nE_pos hw0
  have : nE (0 : Fin d → ℝ) = 0 := by simp [nE]
  linarith

/-- `Σ_q |w_q|^{-S} < ∞` for `S > d`, `w ≠ 0` in the cell. -/
lemma summable_als_rpow_56n {S : ℝ} (hS : (d : ℝ) < S) {w : Fin d → ℝ} (hw : w ∈ P.cell 1) (hw0 : w ≠ 0) :
    Summable fun k => nE (P.als 1 w k) ^ (-S) := by
  have ha := nE_pos hw0
  set A : ℝ := 1 + (nE w)⁻¹ with hA
  have hA0 : 0 < A := by positivity
  have hS0 : 0 ≤ S := (Nat.cast_nonneg d).trans hS.le
  have key := P.summable_als (g := fun ξ => max (nE ξ) (nE w) ^ (-S)) (Bc := A ^ S) one_pos hS (fun ξ => by
    have hm : 0 < max (nE ξ) (nE w) := lt_max_of_lt_right ha
    rw [abs_of_nonneg (Real.rpow_nonneg hm.le _)]
    have h1 : 1 + ‖ξ‖ ≤ A * max (nE ξ) (nE w) := by
      have e1 : (1 : ℝ) ≤ (nE w)⁻¹ * max (nE ξ) (nE w) := by
        rw [inv_mul_eq_div, le_div_iff₀ ha, one_mul]; exact le_max_right _ _
      have e2 := (norm_le_nE ξ).trans (le_max_left (nE ξ) (nE w))
      rw [hA, add_mul, one_mul]; linarith
    have h2 : (A * max (nE ξ) (nE w)) ^ (-S) ≤ (1 + ‖ξ‖) ^ (-S) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [Real.mul_rpow hA0.le hm.le] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hA0.le S)
    rwa [← mul_assoc, ← Real.rpow_add hA0, add_neg_cancel, Real.rpow_zero, one_mul] at h3) w
  refine key.congr fun k => ?_
  rw [max_eq_left (P.nE_le_als hw k)]

/-- **Convergence of the alias sums.** -/
theorem G_tendsto_56n {S B : ℝ} (hS : (d : ℝ) < S) {φ : ℝ → (Fin d → ℝ) → ℝ} {φ₀ : (Fin d → ℝ) → ℝ}
    (hlim : ∀ ξ, ξ ≠ 0 → Tendsto (fun h => φ h ξ) (𝓝[>] 0) (𝓝 (φ₀ ξ)))
    (hB : ∀ h : ℝ, 0 < h → ∀ ξ, ξ ≠ 0 → |φ h ξ| ≤ B * nE ξ ^ (-S))
    {w : Fin d → ℝ} (hw : w ∈ P.cell 1) (hw0 : w ≠ 0) :
    Tendsto (fun h => P.G 1 (φ h) w) (𝓝[>] 0) (𝓝 (P.G 1 φ₀ w)) := by
  refine tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun s => ?_
  simp only [G, of_apply]
  refine tendsto_tsum_of_dominated_convergence ((P.summable_als_rpow_56n hS hw hw0).mul_left B) (fun k => ?_) ?_
  · exact ((Complex.continuous_ofReal.tendsto _).comp (hlim _ (P.als_ne_zero_56n hw hw0 k))).mul_const _
  · filter_upwards [self_mem_nhdsWithin] with h hh k
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hB h hh _ (P.als_ne_zero_56n hw hw0 k)

/-- **The compression bound**: `|tr(G⁻¹M_aG⁻¹M_b)| ≤ p S_aS_b` if `|g_a| ≤ S_af`, `|g_b| ≤ S_bf` on every alias. -/
theorem trI_prod_le_56n {h Sa Sb : ℝ} (hSa : 0 < Sa) (hSb : 0 < Sb) {f ga gb : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hf : Summable fun k => f (P.als h ω k)) (hga : Summable fun k => ga (P.als h ω k))
    (hgb : Summable fun k => gb (P.als h ω k))
    (hgaf : ∀ k, |ga (P.als h ω k)| ≤ Sa * f (P.als h ω k))
    (hgbf : ∀ k, |gb (P.als h ω k)| ≤ Sb * f (P.als h ω k)) (hpd : (P.G h f ω).PosDef) :
    |P.trI h f ga gb ω| ≤ p * (Sa * Sb) := by
  have hn : ∀ {S : ℝ}, 0 < S → ∀ {g : (Fin d → ℝ) → ℝ}, (∀ k, |g (P.als h ω k)| ≤ S * f (P.als h ω k)) →
      ∀ k, |S⁻¹ * g (P.als h ω k)| ≤ 1 * f (P.als h ω k) := fun {S} hS {g} hg k => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hS), one_mul, inv_mul_le_iff₀ hS]; exact hg k
  have key := P.trace_G_ab_le (ga := fun ξ => Sa⁻¹ * ga ξ) (gb := fun ξ => Sb⁻¹ * gb ξ) hf (hga.mul_left _)
    (hgb.mul_left _) (hn hSa hgaf) (hn hSb hgbf) hpd
  rw [P.G_smul_56n, P.G_smul_56n] at key
  have e : ((P.G h f ω)⁻¹ * ((Sa⁻¹ : ℝ) : ℂ) • P.G h ga ω * (P.G h f ω)⁻¹ * ((Sb⁻¹ : ℝ) : ℂ) • P.G h gb ω).trace.re =
      Sa⁻¹ * Sb⁻¹ * P.trI h f ga gb ω := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, trI, mul_comm Sb⁻¹]
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < Sa⁻¹ * Sb⁻¹), ← mul_inv, inv_mul_le_iff₀ (by positivity)] at key
  calc _ ≤ Sa * Sb * (↑p * (1 ^ 2 + 1 ^ 2) / 2) := key
    _ = _ := by ring

/-- The traces `tr(G⁻¹M_aG⁻¹M_b)` are real. -/
lemma trace_im_56n (h : ℝ) (f ga gb : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    ((P.G h f ω)⁻¹ * P.G h ga ω * (P.G h f ω)⁻¹ * P.G h gb ω).trace.im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have h1 := (P.G_isHermitian h f ω).inv
  have h2 := P.G_isHermitian h ga ω
  have h3 := P.G_isHermitian h gb ω
  have e : star ((P.G h f ω)⁻¹ * P.G h ga ω * (P.G h f ω)⁻¹ * P.G h gb ω).trace =
      (P.G h gb ω * ((P.G h f ω)⁻¹ * (P.G h ga ω * (P.G h f ω)⁻¹))).trace := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, h1.eq, h2.eq, h3.eq]
  refine e.trans ?_
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `|w|^{-g}` is integrable on the cell for `g < d`. -/
lemma integrableOn_cell_rpow_56n (hd : 0 < d) {g : ℝ} (hg : g < d) :
    IntegrableOn (fun w : Fin d → ℝ => nE w ^ (-g)) (P.cell 1) := by
  obtain ⟨R, -, hR⟩ := P.exists_cell_radius
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (s := Metric.closedBall 0 (R / 1))).2 (integrableOn_rpow_neg_norm hd hg (R / 1))
  refine h1.mono_set fun w hw => ?_
  have := hR 1 one_pos w hw
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact this

lemma ae_ne_zero_56n (hd : 0 < d) : ∀ᵐ w : Fin d → ℝ, w ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact Measure.ae_ne _ _

/-- **Dominated convergence on the cell** `C_Λ`, with integrability of the limit. -/
theorem integral_trI_tendsto_56n (hd : 0 < d) (hD : P.Distinct) {S ga gb B Ca Cb : ℝ} (hS : (d : ℝ) < S)
    (hga : 0 ≤ ga) (hgb : 0 ≤ gb) (hg : ga + gb < d) (hCa : 0 < Ca) (hCb : 0 < Cb)
    {φ ψa ψb : ℝ → (Fin d → ℝ) → ℝ} {φ₀ ψa₀ ψb₀ : (Fin d → ℝ) → ℝ}
    (hφm : ∀ h, Measurable (φ h)) (hψam : ∀ h, Measurable (ψa h)) (hψbm : ∀ h, Measurable (ψb h))
    (hφp : ∀ h : ℝ, 0 < h → ∀ ξ, 0 < φ h ξ) (hφ₀p : ∀ ξ, ξ ≠ 0 → 0 < φ₀ ξ)
    (hlφ : ∀ ξ, ξ ≠ 0 → Tendsto (fun h => φ h ξ) (𝓝[>] 0) (𝓝 (φ₀ ξ)))
    (hla : ∀ ξ, ξ ≠ 0 → Tendsto (fun h => ψa h ξ) (𝓝[>] 0) (𝓝 (ψa₀ ξ)))
    (hlb : ∀ ξ, ξ ≠ 0 → Tendsto (fun h => ψb h ξ) (𝓝[>] 0) (𝓝 (ψb₀ ξ)))
    (hBφ : ∀ h : ℝ, 0 < h → ∀ ξ, ξ ≠ 0 → φ h ξ ≤ B * nE ξ ^ (-S))
    (hBa : ∀ h : ℝ, 0 < h → ∀ ξ, ξ ≠ 0 → |ψa h ξ| ≤ Ca * nE ξ ^ (-ga) * φ h ξ)
    (hBb : ∀ h : ℝ, 0 < h → ∀ ξ, ξ ≠ 0 → |ψb h ξ| ≤ Cb * nE ξ ^ (-gb) * φ h ξ) :
    IntegrableOn (P.trI 1 φ₀ ψa₀ ψb₀) (P.cell 1) ∧
    Tendsto (fun h => ∫ w in P.cell 1, P.trI 1 (φ h) (ψa h) (ψb h) w) (𝓝[>] 0)
      (𝓝 (∫ w in P.cell 1, P.trI 1 φ₀ ψa₀ ψb₀ w)) := by
  have hbig : ∀ {γ C : ℝ}, 0 ≤ γ → 0 < C → ∀ {ψ : ℝ → (Fin d → ℝ) → ℝ},
      (∀ h : ℝ, 0 < h → ∀ ξ, ξ ≠ 0 → |ψ h ξ| ≤ C * nE ξ ^ (-γ) * φ h ξ) →
      ∀ h : ℝ, 0 < h → ∀ ξ, ξ ≠ 0 → |ψ h ξ| ≤ C * B * nE ξ ^ (-(S + γ)) := fun {γ C} hγ hC {ψ} hψ h hh ξ hξ => by
    refine (hψ h hh ξ hξ).trans ?_
    have := mul_le_mul_of_nonneg_left (hBφ h hh ξ hξ) (by have := nE_nonneg ξ; positivity : 0 ≤ C * nE ξ ^ (-γ))
    refine this.trans_eq ?_
    rw [neg_add, Real.rpow_add (nE_pos hξ)]; ring
  have hBφ' : ∀ h : ℝ, 0 < h → ∀ ξ, ξ ≠ 0 → |φ h ξ| ≤ B * nE ξ ^ (-S) := fun h hh ξ hξ => by
    rw [abs_of_pos (hφp h hh ξ)]; exact hBφ h hh ξ hξ
  have hsum : ∀ {T C : ℝ}, (d : ℝ) < T → ∀ {χ : (Fin d → ℝ) → ℝ}, (∀ ξ, ξ ≠ 0 → |χ ξ| ≤ C * nE ξ ^ (-T)) →
      ∀ {w}, w ∈ P.cell 1 → w ≠ 0 → Summable fun k => χ (P.als 1 w k) := fun {T C} hT {χ} hχ {w} hw hw0 =>
    Summable.of_norm_bounded ((P.summable_als_rpow_56n hT hw hw0).mul_left C) fun k => by
      rw [Real.norm_eq_abs]; exact hχ _ (P.als_ne_zero_56n hw hw0 k)
  -- the pointwise limit
  have hpt : ∀ w ∈ P.cell 1, w ≠ 0 → Tendsto (fun h => P.trI 1 (φ h) (ψa h) (ψb h) w) (𝓝[>] 0)
      (𝓝 (P.trI 1 φ₀ ψa₀ ψb₀ w)) := by
    intro w hw hw0
    have hφ₀b : ∀ ξ, ξ ≠ 0 → |φ₀ ξ| ≤ B * nE ξ ^ (-S) := fun ξ hξ =>
      le_of_tendsto (hlφ ξ hξ).abs (eventually_nhdsWithin_of_forall fun h hh => hBφ' h hh ξ hξ)
    have hpd : (P.G 1 φ₀ w).PosDef := P.G_posDef hD one_ne_zero (hsum hS hφ₀b hw hw0)
      fun k => hφ₀p _ (P.als_ne_zero_56n hw hw0 k)
    have hdet : (P.G 1 φ₀ w).det ≠ 0 := hpd.isUnit.map Matrix.detMonoidHom |>.ne_zero
    exact (Complex.continuous_re.tendsto _).comp (tendsto_trace_inv_mul (P.G_tendsto_56n hS hlφ hBφ' hw hw0)
      (P.G_tendsto_56n (by linarith) hla (hbig hga hCa hBa) hw hw0)
      (P.G_tendsto_56n (by linarith) hlb (hbig hgb hCb hBb) hw hw0) hdet)
  -- the domination
  have hdom : ∀ h : ℝ, 0 < h → ∀ w ∈ P.cell 1, w ≠ 0 →
      |P.trI 1 (φ h) (ψa h) (ψb h) w| ≤ p * (Ca * Cb) * nE w ^ (-(ga + gb)) := by
    intro h hh w hw hw0
    have hw1 := nE_pos hw0
    have hs := hsum hS (hBφ' h hh) hw hw0
    have hle : ∀ {γ C : ℝ}, 0 ≤ γ → 0 < C → ∀ {ψ : ℝ → (Fin d → ℝ) → ℝ},
        (∀ h : ℝ, 0 < h → ∀ ξ, ξ ≠ 0 → |ψ h ξ| ≤ C * nE ξ ^ (-γ) * φ h ξ) →
        ∀ k, |ψ h (P.als 1 w k)| ≤ C * nE w ^ (-γ) * φ h (P.als 1 w k) := fun {γ C} hγ hC {ψ} hψ k => by
      refine (hψ h hh _ (P.als_ne_zero_56n hw hw0 k)).trans (mul_le_mul_of_nonneg_right ?_ (hφp h hh _).le)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hw1 (P.nE_le_als hw k) (by linarith)) hC.le
    have := P.trI_prod_le_56n (Sa := Ca * nE w ^ (-ga)) (Sb := Cb * nE w ^ (-gb)) (by positivity) (by positivity) hs
      (hsum (by linarith) (hbig hga hCa hBa h hh) hw hw0) (hsum (by linarith) (hbig hgb hCb hBb h hh) hw hw0)
      (hle hga hCa hBa) (hle hgb hCb hBb) (P.G_posDef hD one_ne_zero hs fun k => hφp h hh _)
    refine this.trans_eq ?_
    rw [neg_add, Real.rpow_add hw1]; ring
  have hint : IntegrableOn (fun w : Fin d → ℝ => p * (Ca * Cb) * nE w ^ (-(ga + gb))) (P.cell 1) :=
    (P.integrableOn_cell_rpow_56n hd hg).const_mul _
  have hm : ∀ h, AEStronglyMeasurable (P.trI 1 (φ h) (ψa h) (ψb h)) (volume.restrict (P.cell 1)) := fun h =>
    (P.measurable_trI 1 (hφm h) (hψam h) (hψbm h)).aestronglyMeasurable
  have hlimae : ∀ᵐ w ∂(volume.restrict (P.cell 1)), Tendsto (fun h => P.trI 1 (φ h) (ψa h) (ψb h) w) (𝓝[>] 0)
      (𝓝 (P.trI 1 φ₀ ψa₀ ψb₀ w)) := by
    filter_upwards [ae_restrict_mem (P.cell_measurable 1), ae_restrict_of_ae (ae_ne_zero_56n hd)] with w hw hw0
    exact hpt w hw hw0
  refine ⟨?_, ?_⟩
  · refine hint.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hlimae) ?_
    filter_upwards [ae_restrict_mem (P.cell_measurable 1), ae_restrict_of_ae (ae_ne_zero_56n hd)] with w hw hw0
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hpt w hw hw0).abs (eventually_nhdsWithin_of_forall fun h hh => hdom h hh w hw hw0)
  · refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) ?_ hint hlimae
    refine eventually_nhdsWithin_of_forall fun h hh => ?_
    filter_upwards [ae_restrict_mem (P.cell_measurable 1), ae_restrict_of_ae (ae_ne_zero_56n hd)] with w hw hw0
    rw [Real.norm_eq_abs]; exact hdom h hh w hw hw0

/-- `∫_{C_{h,Λ}} F(ω)dω = h^{-d}∫_{C_Λ} F(w/h)dw`. -/
lemma setIntegral_cell_scale_56n {h : ℝ} (hh : 0 < h) (F : (Fin d → ℝ) → ℝ) :
    ∫ ω in P.cell h, F ω = h⁻¹ ^ d * ∫ w in P.cell 1, F (h⁻¹ • w) := by
  have hc := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Fin d → ℝ))) F (P.cell 1) (inv_pos.2 hh)
  have hs : h⁻¹ • P.cell 1 = P.cell h := by
    ext ω
    rw [Set.mem_inv_smul_set_iff₀ hh.ne', P.mem_cell_iff_smul hh]
  rw [hs, Module.finrank_fin_fun, smul_eq_mul] at hc
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end PerPattern

end MLEJets.Periodic
