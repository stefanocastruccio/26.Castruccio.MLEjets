import GaussianLean.Traces.DesignInfoSet

/-!
# Rate of the efficient-information increments (`prop:random`)

Setting of `GaussianLean.Traces.DesignInfoSet` (`DesignHyp μ f s B`).

* `abs_integral_mul_gramDens_le`: `|∫ g k_Tf dμ| ≤ ∫⁻ |g| d(μ.withDensity k_Tf)` (from the Bochner to the
  `lintegral` form of the design measure `μ_T = k_Tf dμ`);
* `phiFin_eq_integral`, `traceFin_eq_integral`: `Φ = ∫ s² dμ_T`, `tr Σ⁻¹Σ̇ = ∫ s dμ_T`;
* `phiFin_shift_add`: `Φ_{s-c} + Φ_{s+c} = 2Φ_s + 2c²k` (`(s-c)² + (s+c)² = 2s² + 2c²`, `tr Σ⁻¹Σ = k`);
* `effFin_sub_rate`, `effSet_sub_rate`: for a sub-design, `ΔZ^eff ≤ 2ΔΦ + 2c'²(m - k)` with `c' = tr(Σ'⁻¹Σ̇')/k`
  the minimiser of the sub-design (the step `‖S_vr‖² ≤ 2‖S_jr‖² + 2c'²` of the proof of `prop:random`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open Matrix MeasureTheory
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

/-- `|∫ g k_Tf dμ| ≤ ∫⁻ |g| dμ_T` with `μ_T = μ.withDensity (k_Tf)`. -/
theorem abs_integral_mul_gramDens_le {n : ℕ} (x : Fin n → V) {f g : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : Integrable f μ) (hfm : Measurable f) (hgm : Measurable g) :
    ENNReal.ofReal |∫ ω, g ω * gramDens μ x f ω ∂μ| ≤
      ∫⁻ ω, ENNReal.ofReal |g ω| ∂(μ.withDensity fun ω => ENNReal.ofReal (gramDens μ x f ω)) := by
  have hk0 := gramDens_nonneg (μ := μ) x hf0 hf
  have hkm := measurable_gramDens (μ := μ) x hfm
  rw [lintegral_withDensity_eq_lintegral_mul _ hkm.ennreal_ofReal hgm.abs.ennreal_ofReal]
  have e : (fun ω => ENNReal.ofReal (gramDens μ x f ω)) * (fun ω => ENNReal.ofReal |g ω|) =
      fun ω => ENNReal.ofReal ‖g ω * gramDens μ x f ω‖ := by
    funext ω
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 ω)]
    rw [← ENNReal.ofReal_mul (hk0 ω), mul_comm]
  rw [e]
  refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)).trans ?_
  have hm : AEStronglyMeasurable (fun ω => |g ω * gramDens μ x f ω|) μ :=
    (hgm.mul hkm).abs.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => abs_nonneg _) hm]
  simp only [Real.norm_eq_abs]
  exact ENNReal.ofReal_toReal_le

variable {f s : V → ℝ} {B : ℝ}

lemma phiFin_eq_integral (H : DesignHyp μ f s B) {k : ℕ} (x : Fin k → V) :
    phiFin μ f s x = ∫ ω, s ω ^ 2 * gramDens μ x f ω ∂μ :=
  (integral_mul_gramDens x H.int_ssf).symm

lemma traceFin_eq_integral (H : DesignHyp μ f s B) {k : ℕ} (x : Fin k → V) :
    traceFin μ f s x = ∫ ω, s ω * gramDens μ x f ω ∂μ :=
  (integral_mul_gramDens x H.int_sf).symm

/-- `Φ_{s-c} + Φ_{s+c} = 2Φ_s + 2c²k`. -/
theorem phiFin_shift_add (H : DesignHyp μ f s B) {k : ℕ} (x : Fin k → V) (hx : Function.Injective x) (c : ℝ) :
    phiFin μ f (fun ω => s ω - c) x + phiFin μ f (fun ω => s ω - -c) x =
      2 * phiFin μ f s x + 2 * c ^ 2 * k := by
  have hdet : IsUnit (specCov μ x f).det := isUnit_iff_ne_zero.2 (H.posDef x hx).det_pos.ne'
  have i1 := (H.shift c).int_ssf
  have i2 := (H.shift (-c)).int_ssf
  have i3 := H.int_ssf
  have e : specCov μ x (fun ω => (s ω - c) ^ 2 * f ω) =
      (2 : ℝ) • specCov μ x (fun ω => s ω ^ 2 * f ω) - (-(2 * c ^ 2)) • specCov μ x f -
        specCov μ x (fun ω => (s ω - -c) ^ 2 * f ω) := by
    have i4 : Integrable (fun ω => 2 * (s ω ^ 2 * f ω) - -(2 * c ^ 2) * f ω) μ :=
      (i3.const_mul 2).sub (H.int_cf _)
    rw [← specCov_const_mul, ← specCov_const_mul, ← specCov_sub' x (i3.const_mul 2) (H.int_cf _),
      ← specCov_sub' x i4 i2]
    congr 1; funext ω; ring
  simp only [phiFin, e, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Matrix.nonsing_inv_mul _ hdet,
    trace_one, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Rate of the efficient increments**: for a sub-design `x ∘ e`, with `c'` the minimiser of the sub-design,
`Z^eff(x) - Z^eff(x∘e) ≤ 2(Φ(x) - Φ(x∘e)) + 2c'²(m - k)`. -/
theorem effFin_sub_rate (H : DesignHyp μ f s B) {m k : ℕ} (x : Fin m → V) (hx : Function.Injective x)
    (e : Fin k → Fin m) (he : Function.Injective e) :
    effFin μ f s x - effFin μ f s (x ∘ e) ≤
      2 * (phiFin μ f s x - phiFin μ f s (x ∘ e)) + 2 * (traceFin μ f s (x ∘ e) / k) ^ 2 * (m - k) := by
  set c' := traceFin μ f s (x ∘ e) / k
  have h1 := (effFin_sub H x hx e he).2.1
  have h2 := (infoFin_sub (H.shift (-c')) x hx e he).2.2.1
  have a1 := phiFin_shift_add H x hx c'
  have a2 := phiFin_shift_add H (x ∘ e) (hx.comp he) c'
  linarith

/-- Set form of `effFin_sub_rate`: for `S ⊆ T`, with `c' = tr(Σ_S⁻¹Σ̇_S)/|S|`,
`Z^eff(T) - Z^eff(S) ≤ 2(Φ(T) - Φ(S)) + 2c'²(|T| - |S|)`. -/
theorem effSet_sub_rate (H : DesignHyp μ f s B) {S T : Finset V} (hST : S ⊆ T) :
    effSet μ f s T - effSet μ f s S ≤ 2 * (phiSet μ f s T - phiSet μ f s S) +
      2 * (traceFin μ f s (enumF S) / S.card) ^ 2 * (T.card - S.card) := by
  set e : Fin S.card → Fin T.card := fun i => T.equivFin ⟨enumF S i, hST (enumF_mem S i)⟩
  have hce : enumF T ∘ e = enumF S := funext fun i => by simp [e, enumF]
  have hei : Function.Injective e := fun i j h => by
    have := congrArg (enumF T) h
    simp only [e, enumF, Equiv.symm_apply_apply] at this
    exact enumF_injective S this
  have h := effFin_sub_rate H (enumF T) (enumF_injective T) e hei
  rw [hce] at h
  exact h

end GaussianLean
