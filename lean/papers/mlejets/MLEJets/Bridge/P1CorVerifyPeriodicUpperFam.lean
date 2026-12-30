import MLEJets.Bridge.P1CorVerifyPeriodicUpper
import MLEJets.Bridge.P1CorVerifyPeriodicShell
import MLEJets.Bridge.P1CorVerifyPeriodicGram

/-!
# `cor:verify`(b), periodic designs, part 9: the upper half of `thm:gdperiodic` for the family

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *upper bound* (l.458-466) and *excluded frequencies*
(l.480-483):
`½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ (1+ε)vᵀĨ^per_hv + ½C₀p∫_{C_{h,Λ}∩B(0,ρ)}(C_ℓm̄_v)²`, `Σ̇ = Σ_av_a∂_aΣ`.

General (namespace `MLEJets.Periodic.PerPattern`):
* **`integrableOn_cell_of_le`**: `F` is integrable on the cell when `|F(ω)| ≤ Σ_q|f(ω_q)|` with `f ∈ L¹`
  (`∫⁻_C Σ_q|f(ω_q)| = ∫⁻|f|`, `lintegral_eq_vor`);
* `abs_bil_G_cf_le`: `|Re(c_j^*G_h[f]c_k)| ≤ Σ_q|f(ω_q)|`; `measurable_bil`, `measurable_cf`.

Paper-specific (`P1ScoreFamily`):
* `integrable_R`, `f0R_ofLp_integrable`, `f0R_even`, `f0R_ratio` (the ratio bound in Euclidean form, from
  `f0R_le_poly`);
* **`upper_half`**: the upper half of `thm:gdperiodic` in the form
  `tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ C₀p∫_{C∩B(0,ρ)}(C_ℓm̄_v)² + (1+ε)|D̄|(2π)^{-d}∫_C Re tr{(G_h⁻¹M_h)²}`, for distinct design
  points in a bounded `D`, under the slow variation of `f₀` (`ass:f`(ii));
* **`upper_half_Iper`**: the same with `∫_C Re tr{(G_h⁻¹M_h)²} = 2(2π)^d/|D̄|·vᵀĨ^per_hv` (`quad_Iper_cell`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Filter Topology Matrix Set GaussianLean
open scoped ENNReal ComplexOrder

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma measurable_bil {α : Type*} [MeasurableSpace α] {X : α → Matrix (Fin p) (Fin p) ℂ} {u v : α → Fin p → ℂ}
    (hX : Measurable X) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun ω => bil (X ω) (u ω) (v ω) := by
  have hXe : ∀ r s, Measurable fun ω => X ω r s := fun r s =>
    measurable_pi_iff.1 (measurable_pi_iff.1 hX r) s
  have hue : ∀ r, Measurable fun ω => u ω r := fun r => measurable_pi_iff.1 hu r
  have hve : ∀ r, Measurable fun ω => v ω r := fun r => measurable_pi_iff.1 hv r
  unfold bil
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
  refine Complex.measurable_re.comp ?_
  refine Finset.measurable_sum _ fun r _ => ?_
  refine (Complex.continuous_conj.measurable.comp (hue r)).mul ?_
  exact Finset.measurable_sum _ fun s _ => (hXe r s).mul (hve s)

namespace PerPattern

variable (P : PerPattern d p)

lemma measurable_cf (h : ℝ) (r : Fin p) (lam : Fin d → ℤ) : Measurable fun ω => P.cf h r lam ω := by
  classical
  refine measurable_pi_iff.2 fun s => ?_
  by_cases hs : s = r
  · subst hs
    simp only [cf, Pi.single_eq_same]
    exact (Continuous.measurable (by fun_prop))
  · simp only [cf, Pi.single_apply, hs, ite_false]
    exact measurable_const

/-- **Integrability on the cell from the alias-sum bound**: `|F(ω)| ≤ Σ_q|f(ω_q)|` on the cell with `f ∈ L¹`. -/
theorem integrableOn_cell_of_le {h : ℝ} (hh : h ≠ 0) {F f : (Fin d → ℝ) → ℝ}
    (hFm : AEStronglyMeasurable F (volume.restrict (P.cell h))) (hf : Integrable f)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|)
    (hle : ∀ ω ∈ P.cell h, |F ω| ≤ ∑' k, |f (P.als h ω k)|) : IntegrableOn F (P.cell h) := by
  refine ⟨hFm, ?_⟩
  have hvor := Voronoi.lintegral_eq_vor (P.cellA h) (P.cellA_det hh) hf.1.eNorm
  rw [← P.cell_eq_vor] at hvor
  simp only [← P.als_eq_lv] at hvor
  unfold HasFiniteIntegral
  calc ∫⁻ ω in P.cell h, ‖F ω‖ₑ ≤ ∫⁻ ω in P.cell h, ∑' k, ‖f (P.als h ω k)‖ₑ := by
        refine setLIntegral_mono' (P.cell_measurable h) fun ω hω => ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
        calc ENNReal.ofReal |F ω| ≤ ENNReal.ofReal (∑' k, |f (P.als h ω k)|) :=
              ENNReal.ofReal_le_ofReal (hle ω hω)
          _ = ∑' k, ENNReal.ofReal |f (P.als h ω k)| :=
              ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hs ω)
          _ = _ := by simp only [← Real.norm_eq_abs, ofReal_norm]
    _ = ∫⁻ ω, ‖f ω‖ₑ := hvor.symm
    _ < ⊤ := hf.2

/-- `|Re(c_j^*G_h[f]c_k)| ≤ Σ_q|f(ω_q)|`. -/
lemma abs_bil_G_cf_le {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => |f (P.als h ω k)|) (r s : Fin p) (lam mu : Fin d → ℤ) :
    |bil (P.G h f ω) (P.cf h r lam ω) (P.cf h s mu ω)| ≤ ∑' k, |f (P.als h ω k)| := by
  rw [P.bil_G_cf hh hs]
  have hb : ∀ k, ‖Real.cos (P.als h ω k ⬝ᵥ (P.tpt h r lam - P.tpt h s mu)) * f (P.als h ω k)‖ ≤
      |f (P.als h ω k)| := fun k => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsn : Summable fun k => ‖Real.cos (P.als h ω k ⬝ᵥ (P.tpt h r lam - P.tpt h s mu)) *
      f (P.als h ω k)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hs)

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic Module
open scoped ENNReal ComplexOrder

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma integrable_R {g : (Fin d → ℝ) → ℝ} {B : ℝ} (hgm : Measurable g)
    (hg : ∀ ξ, |g ξ| ≤ B * (1 + ‖ξ‖) ^ (-P.s)) : Integrable g := by
  have hi : Integrable fun ξ : Fin d → ℝ => (1 + ‖ξ‖) ^ (-P.s) :=
    integrable_one_add_norm (by simpa using P.s_gt)
  refine (hi.const_mul B).mono' hgm.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs]; exact hg ξ

lemma integrable_cos_R {g : (Fin d → ℝ) → ℝ} (hgi : Integrable g) (y : Fin d → ℝ) :
    Integrable fun v => Real.cos (v ⬝ᵥ y) * g v := by
  refine hgi.norm.mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((Real.continuous_cos.comp (continuous_id.dotProduct continuous_const)).measurable.aestronglyMeasurable).mul
      hgi.1
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma f0R_ofLp_integrable : Integrable fun x : E => P.f0R (WithLp.ofLp x) := by
  simpa [f0R] using P.integrable_exp P.θ0 P.η0

lemma measurable_f0R_ofLp : Measurable fun x : E => P.f0R (WithLp.ofLp x) :=
  P.measurable_f0R.comp (by fun_prop : Continuous fun x : E => WithLp.ofLp x).measurable

/-- The ratio bound of `f₀` in Euclidean form: `f₀(ω) ≤ (C₀/c₀)(1+|ζ|)^s f₀(ω-ζ)`. -/
lemma f0R_ratio (ω ζ : E) :
    P.f0R (WithLp.ofLp ω) ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ P.s * P.f0R (WithLp.ofLp (ω - ζ)) := by
  have := P.f0R_le_poly (WithLp.ofLp ω) (WithLp.ofLp (ω - ζ))
  simpa [WithLp.ofLp_sub] using this

lemma measurable_gv (v : Fin q → ℝ) : Measurable (P.gv v) := by
  unfold gv
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul (P.measurable_g0R a)

set_option maxHeartbeats 1000000 in
/-- **The upper half of `thm:gdperiodic`** (l.458-466 with the excluded frequencies l.480-483): there is `C₀` such
that for every `ε > 0` there are `ρ`, `R` with, for `0 < h ≤ 1`, `R < π/(h‖Bᵀ‖_F)`, any distinct design points
`t_j = h(x_{r_j} + Bλ_j) ∈ D` and any `v`,
`tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ C₀p∫_{C_{h,Λ}∩B(0,ρ)}(C_ℓm̄_v)² + (1+ε)|D̄|(2π)^{-d}∫_{C_{h,Λ}} Re tr{(G_h⁻¹M_h)²}`,
`Σ = Σ[f₀]`, `Σ̇ = Σ[s_vf₀]`, `M_h = G_h[s_vf₀]`, under the slow variation of `f₀` (`ass:f`(ii)). -/
theorem upper_half (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E} (hDb : Bornology.IsBounded Dd)
    (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ))) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε > 0, ∃ ρ R : ℝ, 0 ≤ R ∧ ∀ h, 0 < h → h ≤ 1 → R < π / (h * √(frob Pat.Bᵀ)) →
      ∀ {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ j, (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E) ∈ Dd) →
      Function.Injective (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) → ∀ v : Fin q → ℝ,
      ((specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          (fun ω => P.gv v (WithLp.ofLp ω)) *
        (specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          (fun ω => P.gv v (WithLp.ofLp ω))).trace ≤
        C₀ * (p * ∫ ω in {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} ∩ Pat.cell h,
          (P.Cℓ * P.mbar v ω) ^ 2) +
        (1 + ε) * ((volume (closure Dd)).toReal / (2 * π) ^ d) *
          ∫ ω in Pat.cell h, Pat.trI h P.f0R (P.gv v) (P.gv v) ω := by
  have hCF : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_nonneg P.c0_pos.le
  obtain ⟨C₀, hC₀, Hall⟩ := Pat.cf_christoffel_all hDb hD0 (P.C0 / P.c0) P.s hCF
  refine ⟨C₀, hC₀, fun ε hε => ?_⟩
  obtain ⟨ρ, R, hR, Hfar⟩ := Pat.cf_christoffel_far hDb hD0 _ P.s hCF P.f0R P.f0R_pos P.measurable_f0R_ofLp
    P.f0R_ratio hslow P.f0R_ofLp_integrable P.f0R_even ε hε
  simp only [finrank_euclideanSpace_fin] at Hfar
  refine ⟨ρ, R, hR, fun h hh hh1 hRh n r lam hDx hinj v => ?_⟩
  set x : Fin n → E := fun j => WithLp.toLp 2 (Pat.tpt h (r j) (lam j))
  set A : Set (Fin d → ℝ) := {ω | ‖(WithLp.toLp 2 ω : E)‖ < ρ}
  have hA : MeasurableSet A :=
    measurableSet_lt (Continuous.measurable (by fun_prop)) measurable_const
  have hcm := Pat.cell_measurable h
  have hsf : ∀ ω, Summable fun k => P.f0R (Pat.als h ω k) := fun ω => Pat.summable_als hh P.s_gt P.f0R_le ω
  have hsfa : ∀ ω, Summable fun k => |P.f0R (Pat.als h ω k)| := fun ω =>
    Pat.summable_als hh P.s_gt (g := fun ξ => |P.f0R ξ|) (fun ξ => by rw [abs_abs]; exact P.f0R_le ξ) ω
  have hsg : ∀ ω, Summable fun k => P.gv v (Pat.als h ω k) := fun ω => Pat.summable_als hh P.s_gt (P.gv_le v) ω
  have hsga : ∀ ω, Summable fun k => |P.gv v (Pat.als h ω k)| := fun ω =>
    Pat.summable_als hh P.s_gt (g := fun ξ => |P.gv v ξ|) (fun ξ => by rw [abs_abs]; exact P.gv_le v ξ) ω
  have hfR : Integrable P.f0R := P.integrable_R P.measurable_f0R P.f0R_le
  have hgR : Integrable (P.gv v) := P.integrable_R (P.measurable_gv v) (P.gv_le v)
  have hGpd : ∀ ω, (Pat.G h P.f0R ω).PosDef := fun ω =>
    Pat.G_posDef hD hh.ne' (hsf ω) fun _ => P.f0R_pos _
  have hSpd := specCov_posDef hinj P.f0R_ofLp_integrable fun ω => P.f0R_pos _
  -- the bound of `m̄_v` on the (compact) cell
  have hcpt : IsCompact (Pat.cell h) :=
    Metric.isCompact_of_isClosed_isBounded (Pat.cell_closed h) (Pat.cell_bounded hh)
  obtain ⟨Mb, hMb⟩ := hcpt.exists_bound_of_continuousOn
    ((continuous_const.mul (P.continuous_mbar v)).continuousOn (s := Pat.cell h))
  have hTle : ∀ ω ∈ Pat.cell h, ((Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.gv v) ω * (Pat.G h P.f0R ω)⁻¹ *
      Pat.G h (P.gv v) ω).trace.re ≤ p * Mb ^ 2 := by
    intro ω hω
    refine (Pat.trace_G_sq_le' (S := P.Cℓ * P.mbar v ω) (f := P.f0R) (g := P.gv v) hD hh.ne'
      (fun _ => P.f0R_pos _) (hsf ω) (hsg ω) (P.gv_abs_le_cell Pat hω v)).trans ?_
    have := hMb ω hω
    rw [Real.norm_eq_abs] at this
    have h2 : (P.Cℓ * P.mbar v ω) ^ 2 ≤ Mb ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hTnn : ∀ ω, 0 ≤ ((Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.gv v) ω * (Pat.G h P.f0R ω)⁻¹ *
      Pat.G h (P.gv v) ω).trace.re := fun ω => Pat.trace_G_sq_nonneg (hGpd ω)
  have hTI : IntegrableOn (Pat.trI h P.f0R (P.gv v) (P.gv v)) (Pat.cell h) :=
    Pat.integrableOn_trI hD hh.ne' P.measurable_f0R (P.measurable_gv v) (P.measurable_gv v)
      (fun _ => P.f0R_pos _) (fun ω _ => hsf ω) (fun ω _ => hsg ω) (fun ω _ => hsg ω)
      (fun ω hω k => P.gv_abs_le_cell Pat hω v k) (fun ω hω k => P.gv_abs_le_cell Pat hω v k)
      (((continuous_const.mul (P.continuous_mbar v)).pow 2).add
        ((continuous_const.mul (P.continuous_mbar v)).pow 2) |>.continuousOn.integrableOn_compact hcpt)
  have hGm : Measurable fun ω => Pat.G h P.f0R ω := Pat.measurable_G h P.measurable_f0R
  have hMm : Measurable fun ω => Pat.G h (P.gv v) ω := Pat.measurable_G h (P.measurable_gv v)
  have hXm : Measurable fun ω => Pat.G h (P.gv v) ω * (Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.gv v) ω :=
    Measurable.matrix_mul' (Measurable.matrix_mul' hMm (measurable_matrix_inv.comp hGm)) hMm
  have hiG : ∀ j k, Integrable (fun ω => bil (Pat.G h P.f0R ω) (Pat.cf h (r j) (lam j) ω)
      (Pat.cf h (r k) (lam k) ω)) (volume.restrict (Pat.cell h)) := fun j k =>
    Pat.integrableOn_cell_of_le hh.ne'
      (measurable_bil hGm (Pat.measurable_cf h _ _) (Pat.measurable_cf h _ _)).aestronglyMeasurable hfR hsfa
      fun ω _ => Pat.abs_bil_G_cf_le hh.ne' (hsfa ω) _ _ _ _
  have hiM : ∀ j k, Integrable (fun ω => bil (Pat.G h (P.gv v) ω) (Pat.cf h (r j) (lam j) ω)
      (Pat.cf h (r k) (lam k) ω)) (volume.restrict (Pat.cell h)) := fun j k =>
    Pat.integrableOn_cell_of_le hh.ne'
      (measurable_bil hMm (Pat.measurable_cf h _ _) (Pat.measurable_cf h _ _)).aestronglyMeasurable hgR hsga
      fun ω _ => Pat.abs_bil_G_cf_le hh.ne' (hsga ω) _ _ _ _
  set K : ℝ := p * Mb ^ 2
  have hK : 0 ≤ K := by positivity
  have hiX : ∀ j k, Integrable (fun ω => bil (Pat.G h (P.gv v) ω * (Pat.G h P.f0R ω)⁻¹ * Pat.G h (P.gv v) ω)
      (Pat.cf h (r j) (lam j) ω) (Pat.cf h (r k) (lam k) ω)) (volume.restrict (Pat.cell h)) := by
    intro j k
    refine Pat.integrableOn_cell_of_le hh.ne' (f := fun ξ => K * P.f0R ξ)
      (measurable_bil hXm (Pat.measurable_cf h _ _) (Pat.measurable_cf h _ _)).aestronglyMeasurable
      (hfR.const_mul K) (fun ω => ?_) fun ω hω => ?_
    · simp only [abs_mul, abs_of_nonneg hK]; exact (hsfa ω).mul_left K
    · simp only [abs_mul, abs_of_nonneg hK]
      rw [tsum_mul_left]
      refine (abs_bil_MGM_le (hGpd ω) (Pat.G_isHermitian h _ ω) _ _).trans ?_
      have b1 := Pat.abs_bil_G_cf_le hh.ne' (hsfa ω) (r j) (r j) (lam j) (lam j)
      have b2 := Pat.abs_bil_G_cf_le hh.ne' (hsfa ω) (r k) (r k) (lam k) (lam k)
      have t1 := hTle ω hω
      have t0 := hTnn ω
      have s0 : 0 ≤ ∑' k, |P.f0R (Pat.als h ω k)| := tsum_nonneg fun _ => abs_nonneg _
      have e1 := le_abs_self (bil (Pat.G h P.f0R ω) (Pat.cf h (r j) (lam j) ω) (Pat.cf h (r j) (lam j) ω))
      have e2 := le_abs_self (bil (Pat.G h P.f0R ω) (Pat.cf h (r k) (lam k) ω) (Pat.cf h (r k) (lam k) ω))
      have hsum : bil (Pat.G h P.f0R ω) (Pat.cf h (r j) (lam j) ω) (Pat.cf h (r j) (lam j) ω) +
          bil (Pat.G h P.f0R ω) (Pat.cf h (r k) (lam k) ω) (Pat.cf h (r k) (lam k) ω) ≤
          2 * ∑' k, |P.f0R (Pat.als h ω k)| := by linarith
      calc _ ≤ K * (2 * ∑' k, |P.f0R (Pat.als h ω k)|) / 2 := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            have g1 : 0 ≤ bil (Pat.G h P.f0R ω) (Pat.cf h (r j) (lam j) ω) (Pat.cf h (r j) (lam j) ω) :=
              (Complex.nonneg_iff.1 ((hGpd ω).posSemidef.dotProduct_mulVec_nonneg _)).1
            have g2 : 0 ≤ bil (Pat.G h P.f0R ω) (Pat.cf h (r k) (lam k) ω) (Pat.cf h (r k) (lam k) ω) :=
              (Complex.nonneg_iff.1 ((hGpd ω).posSemidef.dotProduct_mulVec_nonneg _)).1
            exact mul_le_mul t1 hsum (by linarith) hK
        _ = _ := by ring
  have key := trace_le_split (volume.restrict (Pat.cell h)) (fun ω => Pat.G h P.f0R ω)
    (fun ω => Pat.G h (P.gv v) ω) (fun j ω => Pat.cf h (r j) (lam j) ω)
    (specCov volume x fun ω => P.f0R (WithLp.ofLp ω)) (specCov volume x fun ω => P.gv v (WithLp.ofLp ω))
    (fun ω => Pat.G_isHermitian h _ ω) (ae_of_all _ hGpd) (fun ω => Pat.G_isHermitian h _ ω)
    (fun j k => Pat.specCov_cell hh.ne' r lam (integrable_cos_R hfR) hsfa j k)
    (fun j k => Pat.specCov_cell hh.ne' r lam (integrable_cos_R hgR) hsga j k)
    hSpd.posSemidef (isUnit_iff_ne_zero.2 hSpd.det_pos.ne') (specCov_symm x _) hiG hiM hiX hTI hA hC₀
    (by positivity)
    (ae_restrict_of_forall_mem hcm fun ω _ _ y u =>
      Hall P.f0R P.f0R_pos P.measurable_f0R_ofLp P.f0R_ratio P.f0R_ofLp_integrable P.f0R_even h hh hh1 r lam
        hDx ω (hsf ω) y u)
    (ae_restrict_of_forall_mem hcm fun ω hω hωA y u =>
      Hfar h hh hh1 hRh r lam hDx ω hω (not_lt.1 hωA) (hsf ω) y u)
  refine key.trans (add_le_add ?_ ?_)
  · rw [Measure.restrict_restrict hA]
    exact mul_le_mul_of_nonneg_left (P.excluded_freq Pat hD hh v inter_subset_right (hA.inter hcm)) hC₀
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_le_integral hTI (ae_restrict_of_forall_mem hcm fun ω _ => hTnn ω)

/-- **The upper half of `thm:gdperiodic` in Whittle form**:
`½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ (1+ε)vᵀĨ^per_hv + ½C₀p∫_{C_{h,Λ}∩B(0,ρ)}(C_ℓm̄_v)²`, `|D| = |D̄|` in `Ĩ^per`. -/
theorem upper_half_Iper (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E} (hDb : Bornology.IsBounded Dd)
    (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ))) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε > 0, ∃ ρ R : ℝ, 0 ≤ R ∧ ∀ h, 0 < h → h ≤ 1 → R < π / (h * √(frob Pat.Bᵀ)) →
      ∀ {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ j, (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E) ∈ Dd) →
      Function.Injective (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) → ∀ v : Fin q → ℝ,
      ((specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          (fun ω => P.gv v (WithLp.ofLp ω)) *
        (specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          (fun ω => P.gv v (WithLp.ofLp ω))).trace / 2 ≤
        (1 + ε) * ∑ a, ∑ b, v a * v b * Pat.Iper (volume (closure Dd)).toReal h P.f0R P.g0R a b +
        C₀ * p / 2 * ∫ ω in {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} ∩ Pat.cell h,
          (P.Cℓ * P.mbar v ω) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := P.upper_half Pat hD hDb hD0 hslow
  refine ⟨C₀, hC₀, fun ε hε => ?_⟩
  obtain ⟨ρ, R, hR, H'⟩ := H ε hε
  refine ⟨ρ, R, hR, fun h hh hh1 hRh n r lam hDx hinj v => ?_⟩
  have h1 := H' h hh hh1 hRh r lam hDx hinj v
  rw [P.quad_Iper_cell Pat hD hh v]
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have e : (1 + ε) * ((volume (closure Dd)).toReal / (2 * π) ^ d) *
      ∫ ω in Pat.cell h, Pat.trI h P.f0R (P.gv v) (P.gv v) ω =
      2 * ((1 + ε) * ((volume (closure Dd)).toReal / (2 * ((2 * π) ^ d)) *
        ∫ ω in Pat.cell h, Pat.trI h P.f0R (P.gv v) (P.gv v) ω)) := by
    field_simp
  rw [e] at h1
  linarith

end MLEJets.Bridge.P1ScoreFamily
