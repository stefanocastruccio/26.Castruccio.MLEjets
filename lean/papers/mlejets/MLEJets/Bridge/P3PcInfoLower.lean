import MLEJets.Bridge.P3PcInfoUpper
import GaussianLean.Lattice.GridGeometry
import MLEJets.GridTaper.PcLowerConstruction
import GaussianLean.Tapers.PlateauEfficiency
import GaussianLean.Tapers.GridCovarianceReal
import GaussianLean.Lattice.BoxIdxCard

/-!
# Part 3 (grids): the lower half of D7 (`P3PcInfoLower`) proved

Proof of `lem:pc-info`, lower bound: `lem:pc-lower` with `s = s_v`, `v = Δu` (`pc_lower_construction1`, Construction 1
on the grid design `G_h = hℤ^d ∩ D`), the taper with `eff(χ) ≥ 1 - ε` and `tsupport χ ⊆ D°`
(`exists_isTaper_eff_ge`), the real/complex trace identification (`re_trace_gridCovC_eq_specCov`) and the parameter
choice: `η = ε/3`, `η' = g₀ε/3` (so `(1+η'/g₀)⁻¹ ≥ 1 - ε/3`), `ν⁻¹g₀⁻¹ = c_D eff(χ)`, `δ` with `C_δδ` small, `R` with
`C_τη⁻¹τ'²_{R,A}` small, `ρ` fixed, `E_ρ ≤ C b²` and `‖s_v‖_∞ ≤ Kb`, `M = d` (the aliasing term
`#boxIdx · h^{2M} ≤ C`).

* `p3PcInfoLower_of_grid`: **the lower half of D7**, under (i)–(iv) of `sec:taper` (`GridHyp`, `GridGrad`) for `F_h`,
  even `F_h`, `s_a`, the grid design covering `hℤ^d ∩ D` (`D` measurable, bounded, `|D| > 0`, `|∂D| = 0`),
  `|s_a| ≤ Km_{γ_a}`, `|∇s_a| ≤ Km_{γ_a}m₁` on `{ω ∈ C_h : |ω| ≥ 1}` and the envelope systems `(m_{γ_a}, Δ_{aa})`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix Module
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower

set_option linter.unusedSectionVars false

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
/-- **Lower half of D7 proved** (`lem:pc-info`, lower bound). -/
theorem p3PcInfoLower_of_grid {N : ℕ → ℕ} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    {g : Fin q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {Δ : ℕ → Fin q → ℝ}
    {Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ} {dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (Fh : ℝ → E → ℝ) {β Cf c0 CI Cg : ℝ} (hFG : GridHyp Fh β Cf c0 CI) (hgr : GridGrad Fh Cg)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hm : ∀ n, Function.Injective (m n))
    {D : Set E} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D) (hD0 : volume D ≠ 0)
    (hDf : volume (frontier D) = 0)
    (hcov : ∀ n (k : Fin d → ℤ), h n • zE k ∈ D → ∃ j, m n j = k)
    (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0))
    (hSig : ∀ n, Sig n 0 = specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (Fh (h n))))
    (hdSig : ∀ n a, dSig n a = specCov volume (fun j => h n • zE (m n j))
      (fun ω => p3Sym h f g n a (WithLp.ofLp ω) * (Ch (h n) : Set E).indicator (Fh (h n)) ω))
    (hΔ : ∀ n a, 0 ≤ Δ n a) (hγ : ∀ a, 0 ≤ γ a) (hsm : ∀ n a, Measurable (p3Sym h f g n a))
    (hse : ∀ n a ω, p3Sym h f g n a (-ω) = p3Sym h f g n a ω)
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |p3Sym h f g n a ω| ≤ K * mEnv (h n) (γ a) ω)
    (s' : ℕ → Fin q → E → E →L[ℝ] ℝ)
    (hsd : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (fun ω : E => p3Sym h f g n a (WithLp.ofLp ω)) (s' n a y)
        {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n a y‖ ≤ K * mEnv (h n) (γ a) (WithLp.ofLp y) * mEnv (h n) 1 (WithLp.ofLp y))
    {A : ℝ} (hA : 0 ≤ A)
    (henv : ∀ a, GridEnvSys (d := d) h (fun n => mEnv (h n) (γ a)) (fun n => Δ n a) A) :
    P3PcInfoLower h f g γ Δ Sig dSig ((volume (closure D)).toReal / (2 * π) ^ d) := by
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
  have hvD : 0 < (volume D).toReal := ENNReal.toReal_pos hD0 hDfin
  set K0 := ((2 * π / L) ^ d)⁻¹ * g0⁻¹ with hK0def
  have hK0 : K0 = cD * GaussianLean.eff χ D volume := by
    rw [hK0def, hcD, volume_closure_eq_of_frontier hDf, hg0def, GaussianLean.eff]
    field_simp
    rw [div_pow]; field_simp
  have hK00 : 0 ≤ K0 := by positivity
  set B := K0 + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨Cδ, hCδ, H1⟩ := pc_lower_construction1 hFG hgr hχ hne a0 hL hsupp hA hh htend
    (Me := fun a n => mEnv (h n) (γ a)) (Δ := fun a n => Δ n a) henv
    (fun a n x => mEnv_nonneg _ _ _) (fun a n => continuous_mEnv _ _) (fun a n => hΔ n a) hK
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
  -- choice of `R`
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
  set VB := (volume (Metric.ball (0 : E) (ρ + √(d : ℝ) * aL))).toReal with hVB
  have hVB0 : 0 ≤ VB := ENNReal.toReal_nonneg
  set K1 := K0 * (1 + g0 * e / g0)⁻¹ with hK1
  have hK1e : K1 = K0 * (1 + e)⁻¹ := by rw [hK1, mul_div_cancel_left₀ _ hg0.ne']
  have hK10 : 0 ≤ K1 := by rw [hK1e]; positivity
  have hK1B : K1 ≤ B := by
    rw [hK1e, hB]
    have : (1 + e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  refine ⟨K1 * ((1 + K ^ 2) * (VB * (K ^ 2 + 1)) + e⁻¹ * (3 * (aL ^ d * (2 * π / aL + 3) ^ d * (CM * K) ^ 2))),
    ?_⟩
  filter_upwards [H4, hεn.eventually (ge_mem_nhds (by positivity : 0 < ε / (3 * B))),
    htend.eventually (ge_mem_nhds one_pos)] with n hn hεn' hn1 u b hb
  have hhn := hh n
  set FC : E → ℝ := (Ch (h n) : Set E).indicator (Fh (h n)) with hFC
  set v : Fin q → ℝ := fun a => Δ n a * u a with hv
  set sv : E → ℝ := fun ω => ∑ a, v a * p3Sym h f g n a (WithLp.ofLp ω) with hsv
  have hDR := hFG.ratio _ hhn hn1
  have hFi : IntegrableOn (Fh (h n)) (Ch (h n)) := integrableOn_F hDR _
  have hFCi : Integrable FC := (integrable_indicator_iff (measurableSet_Ch _)).2 hFi
  have hsam : ∀ a, Measurable fun ω : E => p3Sym h f g n a (WithLp.ofLp ω) :=
    fun a => (hsm n a).comp (PiLp.continuous_ofLp 2 _).measurable
  have hsvm : Measurable sv := Finset.measurable_sum _ fun a _ => (hsam a).const_mul _
  have hva : ∀ a, |v a| = |u a| * Δ n a := fun a => by
    simp only [v, abs_mul, abs_of_nonneg (hΔ n a)]; ring
  have henvb : ∀ ω : E, envBar (fun a => mEnv (h n) (γ a)) (fun a => Δ n a) u ω ≤ b := fun ω => hb _
  have hb0 : 0 ≤ b :=
    (envBar_nonneg (fun a x => mEnv_nonneg _ _ _) (fun a => hΔ n a) u 0).trans (henvb 0)
  have hsvenv : ∀ ω, |sv ω| ≤ K * envBar (fun a => mEnv (h n) (γ a)) (fun a => Δ n a) u ω := by
    intro ω
    calc |sv ω| ≤ ∑ a, |v a * p3Sym h f g n a (WithLp.ofLp ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |u a| * (Δ n a * (K * mEnv (h n) (γ a) (WithLp.ofLp ω))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, hva, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsb n a _) (hΔ n a)) (abs_nonneg _)
      _ = K * envBar (fun a => mEnv (h n) (γ a)) (fun a => Δ n a) u ω := by
          rw [envBar, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have hsvinf : ∀ ω, |sv ω| ≤ K * b := fun ω => (hsvenv ω).trans (mul_le_mul_of_nonneg_left (henvb ω) hK)
  set S1 : Set E := {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖} with hS1
  have hsvd : ∀ y ∈ S1, HasFDerivWithinAt sv (∑ a, v a • s' n a y) S1 y := by
    intro y hy
    have := HasFDerivWithinAt.sum (u := Finset.univ) fun a _ => (hsd n a y hy).const_mul (v a)
    rwa [Finset.sum_fn] at this
  have hsvdb : ∀ y ∈ S1, ‖∑ a, v a • s' n a y‖ ≤
      K * envBar (fun a => mEnv (h n) (γ a)) (fun a => Δ n a) u y * mEnv (h n) 1 (WithLp.ofLp y) := by
    intro y hy
    calc ‖∑ a, v a • s' n a y‖ ≤ ∑ a, ‖v a • s' n a y‖ := norm_sum_le _ _
      _ ≤ ∑ a, |u a| * (Δ n a * (K * mEnv (h n) (γ a) (WithLp.ofLp y) * mEnv (h n) 1 (WithLp.ofLp y))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_smul, Real.norm_eq_abs, hva, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsdb n a y hy) (hΔ n a)) (abs_nonneg _)
      _ = _ := by
          rw [envBar, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  have hJ : ∀ k, k ∉ designOf (m n) → χ (h n • zE k) = 0 := by
    intro k hk
    by_contra hne0
    have hmem : h n • zE k ∈ D := interior_subset (hts (subset_tsupport χ hne0))
    obtain ⟨j, hj⟩ := hcov n k hmem
    exact hk (hj ▸ Finset.mem_image_of_mem (m n) (Finset.mem_univ j))
  have key := hn ρ (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (designOf (m n)) hJ u sv (fun y => ∑ a, v a • s' n a y)
    (K * b) hsvm hsvenv hsvinf hsvd hsvdb
  -- the trace identification
  have hpd := specCov_grid_posDef hhn hDR.pos hFi (hm n)
  have hdet : IsUnit (specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (Fh (h n)))).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  have hsvF : IntegrableOn (fun ω => sv ω * Fh (h n) ω) (Ch (h n)) :=
    hFi.bdd_mul (c := K * b) hsvm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hsvinf ω)
  have hsve : ∀ ω, sv (-ω) = sv ω := by intro ω; simp only [sv, WithLp.ofLp_neg, hse]
  have htr := re_trace_gridCovC_eq_specCov hFi hsvF (hFe _)
    (fun ω => by simp only [hsve, hFe]) (hm n) hdet
  have hind : (Ch (h n) : Set E).indicator (fun ω => sv ω * Fh (h n) ω) = fun ω => sv ω * FC ω := by
    funext ω; by_cases hω : ω ∈ (Ch (h n) : Set E) <;> simp [FC, hω]
  have hsa : ∀ a ω, |p3Sym h f g n a ω| ≤ K := fun a ω =>
    (hsb n a ω).trans (mul_le_of_le_one_right hK (mEnv_le_one (hγ a) ω))
  have hsaF : ∀ a (y : E), Integrable fun ω : E => Real.cos (inner ℝ ω y) *
      (p3Sym h f g n a (WithLp.ofLp ω) * FC ω) := by
    intro a y
    have h1 : Integrable fun ω => p3Sym h f g n a (WithLp.ofLp ω) * FC ω :=
      hFCi.bdd_mul (hsam a).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hsa a _)
    exact h1.bdd_mul (by fun_prop) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hlin : ∑ a, v a • dSig n a =
      specCov volume (fun j => h n • zE (m n j)) (fun ω => sv ω * FC ω) := by
    ext j k
    simp only [hdSig, Matrix.sum_apply, Matrix.smul_apply, specCov, of_apply, smul_eq_mul, sv]
    rw [Finset.sum_congr rfl fun c _ => (integral_const_mul (v c) _).symm, ← integral_finsetSum _
      fun a _ => (hsaF a _).const_mul _]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [FC, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring)
  have hT : p3TrV Sig dSig n v = ((gridCovC (h n) (Fh (h n)) (designOf (m n)))⁻¹ *
      gridCovC (h n) (fun ω => sv ω * Fh (h n) ω) (designOf (m n)) *
      (gridCovC (h n) (Fh (h n)) (designOf (m n)))⁻¹ *
      gridCovC (h n) (fun ω => sv ω * Fh (h n) ω) (designOf (m n))).trace.re := by
    unfold p3TrV; rw [hlin, hSig, htr, hind]
  have hW : ∫ ω in (Ch (h n) : Set E), sv ω ^ 2 = p3SymSq h f g n v := by
    rw [MLEJets.PcLower.Ch_eq_preimage hhn, p3SymSq]
    exact MLEJets.PcLower.setIntegral_ofLp (gridCube (d := d) (h n) 0) (fun y => (∑ a, v a * p3Sym h f g n a y) ^ 2)
  rw [← hT, hW] at key
  -- the ball term `E_ρ ≤ VB (K² + 1) b²`
  set Bl := ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 (ρ + √(d : ℝ) * aL),
    (sv ω ^ 2 + envBar (fun a => mEnv (h n) (γ a)) (fun a => Δ n a) u ω ^ 2) with hBl
  have hBlb : Bl ≤ VB * (K ^ 2 + 1) * b ^ 2 := by
    have hsub : (Ch (h n) : Set E) ∩ Metric.ball 0 (ρ + √(d : ℝ) * aL) ⊆ Metric.ball 0 (ρ + √(d : ℝ) * aL) :=
      Set.inter_subset_right
    have hfin : volume ((Ch (h n) : Set E) ∩ Metric.ball 0 (ρ + √(d : ℝ) * aL)) < ⊤ :=
      (measure_mono hsub).trans_lt measure_ball_lt_top
    have hpt : ∀ ω, ‖sv ω ^ 2 + envBar (fun a => mEnv (h n) (γ a)) (fun a => Δ n a) u ω ^ 2‖ ≤
        (K ^ 2 + 1) * b ^ 2 := by
      intro ω
      have e0 := envBar_nonneg (fun a x => mEnv_nonneg (h n) (γ a) x) (fun a => hΔ n a) u ω
      have e1 : sv ω ^ 2 ≤ (K * b) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsvinf ω) 2
      have e2 : envBar (fun a => mEnv (h n) (γ a)) (fun a => Δ n a) u ω ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ e0 (henvb ω) 2
      have e3 : (K * b) ^ 2 = K ^ 2 * b ^ 2 := mul_pow K b 2
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      linarith
    have h1 := norm_setIntegral_le_of_norm_le_const hfin (C := (K ^ 2 + 1) * b ^ 2)
      (f := fun ω => sv ω ^ 2 + envBar (fun a => mEnv (h n) (γ a)) (fun a => Δ n a) u ω ^ 2)
      (fun ω _ => hpt ω)
    have h2 : volume.real ((Ch (h n) : Set E) ∩ Metric.ball 0 (ρ + √(d : ℝ) * aL)) ≤ VB :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
    have h4 : Bl ≤ (K ^ 2 + 1) * b ^ 2 *
        volume.real ((Ch (h n) : Set E) ∩ Metric.ball 0 (ρ + √(d : ℝ) * aL)) :=
      (le_abs_self Bl).trans ((Real.norm_eq_abs Bl).symm.le.trans h1)
    have h3 : 0 ≤ (K ^ 2 + 1) * b ^ 2 := by positivity
    calc Bl ≤ _ := h4
      _ ≤ (K ^ 2 + 1) * b ^ 2 * VB := mul_le_mul_of_nonneg_left h2 h3
      _ = VB * (K ^ 2 + 1) * b ^ 2 := by ring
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
  set Z := e⁻¹ * (3 * (aL ^ d * ((boxIdx d aL ρ Tn).card : ℝ) * (CM * (K * b) * h n ^ (d : ℝ)) ^ 2)) with hZ
  have hZb : Z ≤ e⁻¹ * (3 * (aL ^ d * (2 * π / aL + 3) ^ d * (CM * K) ^ 2)) * b ^ 2 := by
    have e1 : Z = e⁻¹ * (3 * (aL ^ d * (CM * K) ^ 2)) * b ^ 2 *
        (((boxIdx d aL ρ Tn).card : ℝ) * (h n ^ d) ^ 2) := by rw [hZ, hhd]; ring
    rw [e1]
    have : 0 ≤ e⁻¹ * (3 * (aL ^ d * (CM * K) ^ 2)) * b ^ 2 := by positivity
    calc _ ≤ e⁻¹ * (3 * (aL ^ d * (CM * K) ^ 2)) * b ^ 2 * (2 * π / aL + 3) ^ d :=
          mul_le_mul_of_nonneg_left hc2 this
      _ = _ := by ring
  -- the leading coefficient
  set W := p3SymSq h f g n v with hWdef
  have hW0 : 0 ≤ W := by rw [hWdef, p3SymSq]; exact integral_nonneg fun _ => sq_nonneg _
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
  have hSu : 0 ≤ ∑ a, u a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hXS := mul_le_mul_of_nonneg_right hX hSu
  have hcW := mul_le_mul_of_nonneg_right hcoef hW0
  have hY := mul_le_mul_of_nonneg_left hBlb hK10
  have hZ' := mul_le_mul_of_nonneg_left hZb hK10
  have hK2 : 0 ≤ 1 + K ^ 2 := by positivity
  have hY' := mul_le_mul_of_nonneg_left hY hK2
  nlinarith

end MLEJets.Bridge
