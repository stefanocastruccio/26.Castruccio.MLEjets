import MLEJets.Bridge.P3PcInfoLowerEnv

/-!
# Part 3 (grids): `lem:pc-K`, the lower bound for `s = r_u` (the former named input `P3PcKLower`)

`p3PcKLower_grid`: the proof of `lem:pc-K` up to `prop:kl-ID`, i.e. `lem:pc-lower` (`pc_lower_construction1`,
Construction 1 on the grid design `G_h = hℤ^d ∩ D`) applied with `s = r_u` and `v = u`, after the parameter choice
(taper with `eff(χ) ≥ 1 - ε/3`, `η = ε/3`, `δ`, `R`, `ρ`, `M = d`). For a family of symbols `r_u` with
`Σ_u - Σ_0 = Σ[r_uF_h]` on `Uₙ`, `|r_u| ≤ C₂m̄_u`, `|∇r_u| ≤ C₂m̄_um₁` on `{ω ∈ C_h : |ω| ≥ 1}`, `|r_u| ≤ C`, and
`∫_{C_h∩B(0,A)}(r_u² + m̄_u²) ≤ C_A` for every `A` (the hypotheses of `lem:pc-K`):
`(1-ε)c_D∫_{C_h}r_u² - ε|u|² - C_ε ≤ tr((Σ₀⁻¹Σ_u - I)²)` uniformly on `Uₙ`, for every `ε > 0`.
The general-envelope version of `p3PcInfoLowerE_of_grid` with a nonlinear symbol family.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix Module
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower

set_option linter.unusedSectionVars false

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma sum_ofLp_sq (u : P3Vec q) : ∑ a, (WithLp.ofLp u a) ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]

/-- `tr((Σ₀⁻¹Σ_u - I)²) = tr(Σ₀⁻¹Σ'Σ₀⁻¹Σ')` when `Σ_u - Σ₀ = Σ'` and `Σ₀` is invertible. -/
lemma p3TrE_eq_of_sub {N : ℕ → ℕ} {Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ} {n : ℕ} {u : P3Vec q}
    {S' : Matrix (Fin (N n)) (Fin (N n)) ℝ} (hS : Sig n u - Sig n 0 = S') (hdet : IsUnit (Sig n 0).det) :
    p3TrE Sig n u = ((Sig n 0)⁻¹ * S' * (Sig n 0)⁻¹ * S').trace := by
  have h1 : (Sig n 0)⁻¹ * Sig n u - 1 = (Sig n 0)⁻¹ * S' := by
    rw [← hS, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet]
  unfold p3TrE
  rw [h1, Matrix.mul_assoc ((Sig n 0)⁻¹ * S')]

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-K`, lower bound** (`lem:pc-lower` with `s = r_u`, `v = u`, after the parameter choice). -/
theorem p3PcKLower_grid {N : ℕ → ℕ} {h : ℕ → ℝ} {s : ℕ → P3Vec q → E → ℝ}
    {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Δ : ℕ → Fin q → ℝ}
    {Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ} {U : ℕ → Set (P3Vec q)}
    (Fh : ℝ → E → ℝ) {β Cf c0 CI Cg : ℝ} (hFG : GridHyp Fh β Cf c0 CI) (hgr : GridGrad Fh Cg)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hm : ∀ n, Function.Injective (m n))
    {D : Set E} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D) (hD0 : volume D ≠ 0)
    (hDf : volume (frontier D) = 0)
    (hcov : ∀ n (k : Fin d → ℤ), h n • zE k ∈ D → ∃ j, m n j = k)
    (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0))
    (hSig0 : ∀ n, Sig n 0 = specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (Fh (h n))))
    (hSigu : ∀ᶠ n in atTop, ∀ u ∈ U n, Sig n u - Sig n 0 = specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (fun ω => s n u ω * Fh (h n) ω)))
    (hΔ : ∀ n a, 0 ≤ Δ n a) (hMe0 : ∀ n a ω, 0 ≤ Me n a ω) (hMec : ∀ n a, Continuous (Me n a))
    {K Sinf : ℝ} (hK : 0 ≤ K)
    (hsm : ∀ᶠ n in atTop, ∀ u ∈ U n, Measurable (s n u))
    (hse : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω, s n u (-ω) = s n u ω)
    (hsb : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω,
      |s n u ω| ≤ K * envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) ω)
    (hsinf : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω, |s n u ω| ≤ Sinf)
    (s' : ℕ → P3Vec q → E → E →L[ℝ] ℝ)
    (hsd : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (s n u) (s' n u y) {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n u y‖ ≤ K * envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) y * mEnv (h n) 1 (WithLp.ofLp y))
    (hball : ∀ A : ℝ, ∃ CA : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n,
      ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 A,
        (s n u ω ^ 2 + envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) ω ^ 2) ≤ CA)
    {A : ℝ} (hA : 0 ≤ A)
    (henv : ∀ a, GridEnvSys (d := d) h (fun n => Me n a) (fun n => Δ n a) A) :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n,
      (1 - ε) * ((volume (closure D)).toReal / (2 * π) ^ d) * (∫ ω in (Ch (h n) : Set E), s n u ω ^ 2)
        - ε * ‖u‖ ^ 2 - C ≤ p3TrE Sig n u := by
  intro ε hε
  set e : ℝ := min ε 1 / 3 with he_def
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 3 := by have := min_le_right ε 1; rw [he_def]; linarith
  have heε : 3 * e ≤ ε := by have := min_le_left ε 1; rw [he_def]; linarith
  have hDfin : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  obtain ⟨χ, hχ, hts, -, -, hne, heff⟩ := exists_isTaper_eff_ge hDm hDfin hD0 hDf he0
  obtain ⟨a0, L, hL, hDL⟩ := exists_cube_superset hDb
  have hsupp : Function.support χ ⊆ cube a0 L :=
    (subset_tsupport χ).trans (hts.trans (interior_subset.trans hDL))
  have hI2 := integral_taper_pow_pos hχ hne (p := 2) (by norm_num) (by decide)
  have hI4 := integral_taper_pow_pos hχ hne (p := 4) (by norm_num) (by decide)
  set g0 := L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 with hg0def
  have hg0 : 0 < g0 := by positivity
  set cD := (volume (closure D)).toReal / (2 * π) ^ d with hcD
  have hcD0 : 0 ≤ cD := by positivity
  set K0 := ((2 * π / L) ^ d)⁻¹ * g0⁻¹ with hK0def
  have hvD : 0 < (volume D).toReal := ENNReal.toReal_pos hD0 hDfin
  have hK0 : K0 = cD * GaussianLean.eff χ D volume := by
    rw [hK0def, hcD, volume_closure_eq_of_frontier hDf, hg0def, GaussianLean.eff]
    field_simp
    rw [div_pow]; field_simp
  have hK00 : 0 ≤ K0 := by positivity
  set B := K0 + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨Cδ, hCδ, H1⟩ := pc_lower_construction1 hFG hgr hχ hne a0 hL hsupp hA hh htend
    (Me := fun a n => Me n a) (Δ := fun a n => Δ n a) henv
    (fun a n x => hMe0 n a x) (fun a n => hMec n a) (fun a n => hΔ n a) hK
  set δ := min (1 / 4) (ε / (3 * B * (Cδ + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : B * (Cδ * δ) ≤ ε / 3 := by
    have h1 : δ ≤ ε / (3 * B * (Cδ + 1)) := min_le_right _ _
    have h2 : B * (Cδ * δ) ≤ B * ((Cδ + 1) * (ε / (3 * B * (Cδ + 1)))) := by
      gcongr; nlinarith
    calc B * (Cδ * δ) ≤ B * ((Cδ + 1) * (ε / (3 * B * (Cδ + 1)))) := h2
      _ = ε / 3 := by field_simp
  obtain ⟨Cτ, hCτ, H2⟩ := H1 δ hδ0 hδ4
  obtain ⟨CM, hCM, H3⟩ := H2 (d : ℝ) (Nat.cast_nonneg d)
  set t := ε * e / (3 * B * (Cτ + 1)) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨Ct, hCt, htau⟩ := tauT_le hχ (A + 2 * β) 1 zero_le_one
  set R := max 1 (Ct / √t) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hτ : tauT χ (A + 2 * β) R ^ 2 ≤ t := by
    have hst : 0 < √t := Real.sqrt_pos.2 ht0
    have h1 := htau R (by linarith)
    rw [Real.rpow_neg_one] at h1
    have hRt : Ct ≤ √t * R := by
      have := le_max_right 1 (Ct / √t)
      rw [← hRdef] at this
      rw [div_le_iff₀ hst] at this; linarith
    have h2 : tauT χ (A + 2 * β) R ≤ √t := by
      refine h1.trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; nlinarith
    have h0 := tauT_nonneg χ (A + 2 * β) R
    calc tauT χ (A + 2 * β) R ^ 2 ≤ √t ^ 2 := pow_le_pow_left₀ h0 h2 2
      _ = t := Real.sq_sqrt ht0.le
  have hτε : B * (Cτ * e⁻¹ * tauT χ (A + 2 * β) R ^ 2) ≤ ε / 3 := by
    have h1 : B * (Cτ * e⁻¹ * tauT χ (A + 2 * β) R ^ 2) ≤ B * ((Cτ + 1) * e⁻¹ * t) := by
      have := tauT_nonneg χ (A + 2 * β) R
      gcongr
      · linarith
    calc B * (Cτ * e⁻¹ * tauT χ (A + 2 * β) R ^ 2) ≤ B * ((Cτ + 1) * e⁻¹ * t) := h1
      _ = ε / 3 := by rw [ht]; field_simp
  obtain ⟨ρ0, εn, hεn, H4⟩ := H3 R e (g0 * e) hR1 he0 (by linarith) (by positivity)
  set aL := 2 * π / L with haL
  have haL0 : 0 < aL := by positivity
  set ρ := max ρ0 (max (2 * R) (2 * (√(d : ℝ) * aL))) with hρ
  obtain ⟨CA, hCA⟩ := hball (ρ + √(d : ℝ) * aL)
  set K1 := K0 * (1 + g0 * e / g0)⁻¹ with hK1
  have hK1e : K1 = K0 * (1 + e)⁻¹ := by rw [hK1, mul_div_cancel_left₀ _ hg0.ne']
  have hK10 : 0 ≤ K1 := by rw [hK1e]; positivity
  have hK1B : K1 ≤ B := by
    rw [hK1e, hB]
    have : (1 + e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  refine ⟨K1 * ((1 + K ^ 2) * |CA|) + K1 * (e⁻¹ * (3 * (aL ^ d * (2 * π / aL + 3) ^ d * (CM * Sinf) ^ 2))),
    ?_⟩
  filter_upwards [H4, hεn.eventually (ge_mem_nhds (by positivity : 0 < ε / (3 * B))),
    htend.eventually (ge_mem_nhds one_pos), hSigu, hsm, hse, hsb, hsinf, hsd, hsdb, hCA]
    with n hn hεn' hn1 hSn hsmn hsen hsbn hsinfn hsdn hsdbn hCAn u hu
  have hhn := hh n
  have hDR := hFG.ratio _ hhn hn1
  have hFi : IntegrableOn (Fh (h n)) (Ch (h n)) := integrableOn_F hDR _
  have hJ : ∀ k, k ∉ designOf (m n) → χ (h n • zE k) = 0 := by
    intro k hk
    by_contra hne0
    have hmem : h n • zE k ∈ D := interior_subset (hts (subset_tsupport χ hne0))
    obtain ⟨j, hj⟩ := hcov n k hmem
    exact hk (hj ▸ Finset.mem_image_of_mem (m n) (Finset.mem_univ j))
  have key := hn ρ (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (designOf (m n)) hJ (WithLp.ofLp u) (s n u) (s' n u)
    Sinf (hsmn u hu) (hsbn u hu) (hsinfn u hu) (hsdn u hu) (hsdbn u hu)
  -- the trace identification
  have hpd := specCov_grid_posDef hhn hDR.pos hFi (hm n)
  have hdet : IsUnit (specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (Fh (h n)))).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  have hsF : IntegrableOn (fun ω => s n u ω * Fh (h n) ω) (Ch (h n)) :=
    hFi.bdd_mul (c := Sinf) (hsmn u hu).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hsinfn u hu ω)
  have htr := re_trace_gridCovC_eq_specCov hFi hsF (hFe _)
    (fun ω => by simp only [hsen u hu, hFe]) (hm n) hdet
  have hT : p3TrE Sig n u = ((gridCovC (h n) (Fh (h n)) (designOf (m n)))⁻¹ *
      gridCovC (h n) (fun ω => s n u ω * Fh (h n) ω) (designOf (m n)) *
      (gridCovC (h n) (Fh (h n)) (designOf (m n)))⁻¹ *
      gridCovC (h n) (fun ω => s n u ω * Fh (h n) ω) (designOf (m n))).trace.re := by
    rw [htr, ← hSig0 n]
    exact p3TrE_eq_of_sub (hSn u hu) (by rw [hSig0 n]; exact hdet)
  rw [← hT, sum_ofLp_sq] at key
  -- the aliasing term
  have hδ1 : 0 ≤ 1 - δ := by linarith
  set Tn := (1 - δ) * π / h n with hTn
  have hTn0 : 0 ≤ Tn := by positivity
  have hcard := card_boxIdx_le (d := d) (ρ := ρ) haL0 hTn0
  have hhd : h n ^ (d : ℝ) = h n ^ d := Real.rpow_natCast _ _
  have hhd1 : h n ^ d ≤ 1 := pow_le_one₀ hhn.le hn1
  have hc2 : ((boxIdx d aL ρ Tn).card : ℝ) * (h n ^ d) ^ 2 ≤ (2 * π / aL + 3) ^ d := by
    have hTh : (2 * (Tn / aL) + 3) * h n ≤ 2 * π / aL + 3 := by
      have e1 : Tn * h n = (1 - δ) * π := by rw [hTn]; field_simp
      have e2 : (2 * (Tn / aL) + 3) * h n = 2 * (Tn * h n) / aL + 3 * h n := by ring
      rw [e2, e1]
      have : 2 * ((1 - δ) * π) / aL ≤ 2 * π / aL := by
        gcongr; nlinarith [pi_pos]
      linarith
    have hpow : ((2 * (Tn / aL) + 3) * h n) ^ d ≤ (2 * π / aL + 3) ^ d :=
      pow_le_pow_left₀ (by positivity) hTh d
    have hh0 : 0 ≤ h n ^ d := by positivity
    calc ((boxIdx d aL ρ Tn).card : ℝ) * (h n ^ d) ^ 2
        ≤ (2 * (Tn / aL) + 3) ^ d * (h n ^ d) ^ 2 := by gcongr
      _ = ((2 * (Tn / aL) + 3) * h n) ^ d * h n ^ d := by rw [mul_pow]; ring
      _ ≤ (2 * π / aL + 3) ^ d * 1 := mul_le_mul hpow hhd1 hh0 (by positivity)
      _ = _ := mul_one _
  set Z := e⁻¹ * (3 * (aL ^ d * ((boxIdx d aL ρ Tn).card : ℝ) * (CM * Sinf * h n ^ (d : ℝ)) ^ 2)) with hZ
  have hZb : Z ≤ e⁻¹ * (3 * (aL ^ d * (2 * π / aL + 3) ^ d * (CM * Sinf) ^ 2)) := by
    have e1 : Z = e⁻¹ * (3 * (aL ^ d * (CM * Sinf) ^ 2)) *
        (((boxIdx d aL ρ Tn).card : ℝ) * (h n ^ d) ^ 2) := by rw [hZ, hhd]; ring
    rw [e1]
    have : 0 ≤ e⁻¹ * (3 * (aL ^ d * (CM * Sinf) ^ 2)) := by positivity
    calc _ ≤ e⁻¹ * (3 * (aL ^ d * (CM * Sinf) ^ 2)) * (2 * π / aL + 3) ^ d :=
          mul_le_mul_of_nonneg_left hc2 this
      _ = _ := by ring
  -- the leading coefficient
  set W := ∫ ω in (Ch (h n) : Set E), s n u ω ^ 2 with hWdef
  have hW0 : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
  have hinv : 1 - e ≤ (1 + e)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
  have hcoef : (1 - ε) * cD ≤ K1 * (1 - e) := by
    have heff0 : 0 ≤ GaussianLean.eff χ D volume := by linarith
    have p1 : (1 - e) * (1 - e) ≤ GaussianLean.eff χ D volume * (1 + e)⁻¹ :=
      mul_le_mul heff hinv (by linarith) heff0
    have p2 : (1 - e) * (1 - e) * (1 - e) ≤ GaussianLean.eff χ D volume * (1 + e)⁻¹ * (1 - e) :=
      mul_le_mul_of_nonneg_right p1 (by linarith)
    have p3 : 1 - ε ≤ (1 - e) * (1 - e) * (1 - e) := by
      nlinarith [mul_nonneg (mul_nonneg he0.le he0.le) (by linarith : (0 : ℝ) ≤ 3 - e)]
    have e1 : K1 * (1 - e) = cD * (GaussianLean.eff χ D volume * (1 + e)⁻¹ * (1 - e)) := by
      rw [hK1e, hK0]; ring
    rw [e1, mul_comm (1 - ε)]
    exact mul_le_mul_of_nonneg_left (p3.trans p2) hcD0
  have hX : K1 * (Cδ * δ + Cτ * e⁻¹ * tauT χ (A + 2 * β) R ^ 2 + εn n) ≤ ε := by
    have a1 : K1 * (Cδ * δ) ≤ B * (Cδ * δ) := mul_le_mul_of_nonneg_right hK1B (by positivity)
    have a2 : K1 * (Cτ * e⁻¹ * tauT χ (A + 2 * β) R ^ 2) ≤ B * (Cτ * e⁻¹ * tauT χ (A + 2 * β) R ^ 2) :=
      mul_le_mul_of_nonneg_right hK1B (by positivity)
    have a3 : K1 * εn n ≤ ε / 3 := by
      calc K1 * εn n ≤ K1 * (ε / (3 * B)) := mul_le_mul_of_nonneg_left hεn' hK10
        _ ≤ B * (ε / (3 * B)) := mul_le_mul_of_nonneg_right hK1B (by positivity)
        _ = ε / 3 := by field_simp
    nlinarith
  have hSu : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hXS := mul_le_mul_of_nonneg_right hX hSu
  have hcW := mul_le_mul_of_nonneg_right hcoef hW0
  have hBl := (hCAn u hu).trans (le_abs_self CA)
  have hK2 : 0 ≤ 1 + K ^ 2 := by positivity
  have hY := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBl hK2) hK10
  have hZ' := mul_le_mul_of_nonneg_left hZb hK10
  have hfin : (1 - ε) * cD * W - ε * ‖u‖ ^ 2 - (K1 * ((1 + K ^ 2) * |CA|) +
      K1 * (e⁻¹ * (3 * (aL ^ d * (2 * π / aL + 3) ^ d * (CM * Sinf) ^ 2)))) ≤ p3TrE Sig n u := by
    nlinarith
  exact hfin

end MLEJets.Bridge
