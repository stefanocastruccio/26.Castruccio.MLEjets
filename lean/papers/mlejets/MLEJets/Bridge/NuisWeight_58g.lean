import MLEJets.Bridge.NuisSeq_58a
import MLEJets.Bridge.GridCentNuisKappa50h
import MLEJets.Bridge.P3L2LocalGenEnv

/-!
# `lem:pc-nuis`(ii), the measure part: Christoffel weights and envelope integrals, uniformly in the base `η₁` (58g)

`chr_fold_58g`: `Π(x,x) ≤ C₀` for the whitened trigonometric basis of one folded density, from the two-sided power bounds only.
`NuisSeq_58a.chrW_le_58g`: one `C₀` for `nuisRep_58a T η₁`, all `n`, all `η₁ ∈ H'` with `‖η₁-η₀‖ ≤ D₀`.
`NuisSeq_58a.env_int_58g`: `∫ M_a² Π^{η₁} ≤ C` for all `n`, and `∫ M_a⁴ Π^{η₁} ≤ ε` for `n ≥ n₀`, `C`, `n₀` not depending on `η₁`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel MLEJets.Partials19b

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The Christoffel bound for one folded density** (`lem:christoffel`, first part): `C₀` depends on the density `f` through
`c, C, s` only, and on the bounded set `D` containing the design; `h ≤ 1`, any design in `D ∩ hℤ^d`, any whitening `B`. -/
theorem chr_fold_58g {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) {c C s : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hs : (d : ℝ) < s) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f : (Fin d → ℝ) → ℝ, Measurable f → (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) → (∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (N : ℕ) (m : Fin N → Fin d → ℤ), Function.Injective m → (∀ j, h • (zE (m j) : E) ∈ D) →
      Integrable (foldE (d := d) h f) (volume.restrict (Ch h)) →
      ∀ B : Matrix (Fin N) (Fin N) ℝ,
        B * specCov (volume.restrict (Ch h)) (fun j => h • (zE (m j) : E)) (foldE (d := d) h f) * Bᵀ = 1 →
        ∀ x, chrW (csBasis (foldE (d := d) h f) (fun j => h • (zE (m j) : E)) B) x ≤ C₀ := by
  obtain ⟨C₀, hC₀, hb⟩ := (christoffel_grid_periodic_unif hD hD0 (M := s) (Cg := 0)
    (div_nonneg (foldOneConst_nonneg (s := s) (d := d) hC) hc.le) le_rfl).1
  refine ⟨C₀, hC₀, fun f hf hlo hhi h hh hh1 N m hm hgrid hint B hB x => ?_⟩
  obtain ⟨ω, ε⟩ := x
  have hpos : ∀ ω : E, 0 < foldE h f ω := fun ω => foldSum_pos hc hlo hhi hs hh _
  have hmeas : Measurable (foldE (d := d) h f) := (measurable_foldSum hf h).comp (WithLp.measurable_ofLp _ _)
  set pt : Fin N → E := fun j => h • zE (m j)
  have hinj : Function.Injective pt := fun i j hij => by
    have h2 := smul_right_injective _ hh.ne' hij
    refine hm (funext fun k => ?_)
    have := congrArg (fun v : E => v k) h2
    simpa [zE] using this
  refine chrW_csBasis_le (fun ω => (hpos ω).le) hmeas hint _ _ hB ω ε fun a ha => ?_
  set T : Finset E := Finset.univ.image pt
  set a' : E → ℂ := fun t => ∑ s, if pt s = t then (a s : ℂ) else 0
  have hp : ∀ ω, trigPoly T a' ω = ∑ s, (a s : ℂ) * Complex.exp ((inner ℝ (pt s) ω : ℂ) * Complex.I) := by
    intro ω
    unfold trigPoly
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [a', hinj.eq_iff, wave]
  have hT : ∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨hgrid s, m s, (latticePt_eq_smul_zE _ _).symm⟩
  have hpc : Continuous fun ω => trigPoly T a' ω := by
    unfold trigPoly wave; fun_prop
  have hbd : ∀ ω, ‖‖trigPoly T a' ω‖ ^ 2‖ ≤ (∑ s, |a s|) ^ 2 := by
    intro ω
    rw [hp, norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hint' : Integrable (fun ω => foldE h f ω * ‖trigPoly T a' ω‖ ^ 2) (volume.restrict (Ch h)) :=
    hint.mul_bdd (hpc.norm.pow 2).aestronglyMeasurable (ae_of_all _ hbd)
  have hN : gridNorm (fun _ => foldE h f) h (trigPoly T a') ≤ ENNReal.ofReal 1 := by
    unfold gridNorm
    calc ∫⁻ ω in Ch h, ‖trigPoly T a' ω‖ₑ ^ 2 * ENNReal.ofReal (foldE h f ω)
        = ∫⁻ ω in Ch h, ENNReal.ofReal (foldE h f ω * ‖trigPoly T a' ω‖ ^ 2) := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_mul (hpos ω).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]
      _ = ENNReal.ofReal (∫ ω in Ch h, foldE h f ω * ‖trigPoly T a' ω‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun ω => mul_nonneg (hpos ω).le (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal 1 := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hp]; exact ha
  have := hb h hh hh1 (foldE h f) hpos hmeas (foldE_add_dual h f) (fun ω ζ => foldE_ratio hc hlo hhi hs hh hh1 ω ζ) T hT a' 1
    zero_le_one hN ω
  rw [← hp]
  simpa using this

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
  {ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : ℕ → Set (Fin q → ℝ)} {H H' : Set (P3Vec r)} {η₀ : P3Vec r}
  {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : ℕ → Fin q → ℝ} {A : ℝ} {φ₀ : P3Vec r → (Fin d → ℝ) → ℝ} {c C s : ℝ}

/-- `e^{-AD₀}f_{ϑ₀,η₀} ≤ f_{ϑ₀,η} ≤ e^{AD₀}f_{ϑ₀,η₀}` for `η ∈ H'`, `‖η-η₀‖ ≤ D₀` (H(i)). -/
theorem NuisSeq_58a.base_ratio_58g (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) {D₀ : ℝ} {e : P3Vec r} (he : e ∈ H')
    (hD : ‖e - η₀‖ ≤ D₀) (ξ : Fin d → ℝ) :
    Real.exp (-(A * D₀)) * φ₀ η₀ ξ ≤ φ₀ e ξ ∧ φ₀ e ξ ≤ Real.exp (A * D₀) * φ₀ η₀ ξ := by
  have hp : 0 < φ₀ η₀ ξ := by rw [← T.base 0 η₀ (T.stage 0).η0_mem' ξ]; exact Real.exp_pos _
  have hp' : 0 < φ₀ e ξ := by rw [← T.base 0 e he ξ]; exact Real.exp_pos _
  have h1 := ((T.stage 0).nearBase (T.zero_mem 0) he hD (fun ξ => by
    rw [← T.base 0 η₀ (T.stage 0).η0_mem' ξ]; exact Real.exp_pos _) (T.base_near 0)).ratio ξ
  rw [T.base 0 e he ξ, zero_mul, add_zero, zero_add, abs_le] at h1
  constructor
  · have h2 := Real.exp_le_exp.2 h1.1
    rwa [Real.exp_log (div_pos hp' hp), le_div_iff₀ hp] at h2
  · have h2 := Real.exp_le_exp.2 h1.2
    rwa [Real.exp_log (div_pos hp' hp), div_le_iff₀ hp] at h2

/-- **(2a) One Christoffel constant for all `n` and all base points `η₁ ∈ H'`, `‖η₁-η₀‖ ≤ D₀`.** -/
theorem NuisSeq_58a.chrW_le_58g (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) {D : Set E} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (hgrid : ∀ n j, h n • (zE (m n j) : E) ∈ D) (D₀ : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (C₁ : ℝ) (n : ℕ) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H'), ‖η₁ - η₀‖ ≤ D₀ →
      ∀ x, chrW ((T.nuisRep_58a hη₁ C₁).φ n) x ≤ C₀ := by
  obtain ⟨C₀, hC₀, hb⟩ := chr_fold_58g hD hD0 T.c_pos T.C_nonneg T.s_gt
  have hη₀ : ∀ n : ℕ, η₀ ∈ H' := fun n => (T.stage n).η0_mem'
  refine ⟨Real.exp (A * D₀) / Real.exp (-(A * D₀)) * C₀, by positivity, fun C₁ n η₁ hη₁ hηD x => ?_⟩
  have hf0 := T.foldDens_base n (hη₀ n)
  have hf1 := T.foldDens_base n hη₁
  have h0 := hb (φ₀ η₀) hf0.measurable T.lo T.hi (h n) (T.stage n).h_pos (T.stage n).h_le (N n) (m n) (T.inj n) (hgrid n)
    hf0.integrableOn_foldE _ (T.fac_whiten n (hη₀ n)) x
  have hr := fun ω : E => foldSum_ratio_bounds (h := h n) (Real.exp_pos (-(A * D₀))).le (fun v => hf0.nonneg v) (fun ω => hf0.summable ω)
    (fun v => T.base_ratio_58g hη₁ hηD v) (WithLp.ofLp ω)
  have h1 := chrW_csBasis_le_ratio (fun ω => T.fold_pos n (hη₀ n) (WithLp.ofLp ω)) (fun ω => T.fold_pos n hη₁ (WithLp.ofLp ω))
    (T.foldE_meas hf0) (T.foldE_meas hf1) hf0.integrableOn_foldE hf1.integrableOn_foldE (NuisSeq_58a.pts h m n) _ _
    (T.fac_whiten n (hη₀ n)) (T.fac_whiten n hη₁) (Real.exp_pos _) (Real.exp_pos _).le (fun ω => (hr ω).1) (fun ω => (hr ω).2) x
  exact h1.trans (mul_le_mul_of_nonneg_left h0 (by positivity))

lemma envM_meas_58g {h : ℝ} (hh : 0 < h) (g : Fin q → ℝ) (k : Fin q → ℕ) (a : Fin q) : Measurable (envM_58a (d := d) h g k a) :=
  (continuous_mEnv _ _).measurable.mul ((continuous_LambdaBar hh _).measurable.pow_const _)

lemma envM_bdd_58g {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {g : Fin q → ℝ} (hg : ∀ a, 0 ≤ g a) (k : Fin q → ℕ) (a : Fin q) :
    ∃ B, ∀ ω, envM_58a (d := d) h g k a ω ≤ B := by
  obtain ⟨B, hB⟩ := MLEJets.LambdaBar_bdd (d := d) hh hh1
  refine ⟨B ^ k a, fun ω => ?_⟩
  have h1 := one_le_LambdaBar h (dualLattice h) ω
  have h2 : LambdaBar h (dualLattice h) ω ^ k a ≤ B ^ k a := pow_le_pow_left₀ (by linarith) (hB ω) _
  have h3 : 0 ≤ LambdaBar h (dualLattice h) ω ^ k a := pow_nonneg (by linarith) _
  exact (mul_le_of_le_one_left h3 (mEnv_le_one (hg a) ω)).trans h2

/-- **(2b) The envelope integrals, uniformly in the base point**: for the envelope systems `(M^h_a, Δ_aa)` ((e2), (e3)),
`∫ M_a² Π^{η₁} dν ≤ C₂` for every `n`, and `∫ M_a⁴ Π^{η₁} dν ≤ ε` for `n ≥ n₀(ε)`; `C₂`, `n₀` do not depend on `η₁`. -/
theorem NuisSeq_58a.env_int_58g (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) {D : Set E} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (hgrid : ∀ n j, h n • (zE (m n j) : E) ∈ D) (D₀ C₁ : ℝ) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => envM_58a (h n) g k a) (fun n => δ n a) Aex) :
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (n : ℕ) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H'), ‖η₁ - η₀‖ ≤ D₀ → ∀ a,
      ∫ x, (T.nuisRep_58a hη₁ C₁).M n a x ^ 2 * chrW ((T.nuisRep_58a hη₁ C₁).φ n) x ∂(T.nuisRep_58a hη₁ C₁).ν n ≤ C₂) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ (η₁ : P3Vec r) (hη₁ : η₁ ∈ H'), ‖η₁ - η₀‖ ≤ D₀ → ∀ a,
      ∫ x, (T.nuisRep_58a hη₁ C₁).M n a x ^ 4 * chrW ((T.nuisRep_58a hη₁ C₁).φ n) x ∂(T.nuisRep_58a hη₁ C₁).ν n ≤ ε) ∧
    ∀ (n : ℕ) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H') (a : Fin q) (j : ℕ),
      Integrable (fun x => (T.nuisRep_58a hη₁ C₁).M n a x ^ j * chrW ((T.nuisRep_58a hη₁ C₁).φ n) x) ((T.nuisRep_58a hη₁ C₁).ν n) := by
  obtain ⟨C₀, hC₀, hchr⟩ := T.chrW_le_58g hD hD0 hgrid D₀
  -- the envelope as a function of `ω`
  set Me : ℕ → Fin q → (Fin d → ℝ) → ℝ := fun n a ω => C₁ * (δ n a * envM_58a (h n) g k a ω)
  have hMm : ∀ n a, Measurable (Me n a) := fun n a => ((envM_meas_58g (T.stage n).h_pos g k a).const_mul _).const_mul _
  have hMB : ∀ n a, ∃ B, 0 ≤ B ∧ ∀ ω, |Me n a ω| ≤ B := fun n a => by
    obtain ⟨B, hB⟩ := envM_bdd_58g (d := d) (T.stage n).h_pos (T.stage n).h_le (T.stage n).g_nonneg k a
    have hδ := (T.stage n).δ_nonneg a
    have h0 := envM_nonneg_58a (d := d) (h n) g k a
    refine ⟨|C₁| * (δ n a * B), mul_nonneg (abs_nonneg _) (mul_nonneg hδ ((h0 0).trans (hB 0))), fun ω => ?_⟩
    simp only [Me]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hδ (h0 ω))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB ω) hδ) (abs_nonneg _)
  choose B hB0 hB using hMB
  have hof : Measurable fun x : E × Fin 2 => (WithLp.ofLp x.1 : Fin d → ℝ) := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have hpw : ∀ n a (j : ℕ) ω, |Me n a ω ^ j| ≤ B n a ^ j := fun n a j ω => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB n a ω) j
  have hint : ∀ (n : ℕ) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H') (a : Fin q) (j : ℕ),
      Integrable (fun x => (T.nuisRep_58a hη₁ C₁).M n a x ^ j * chrW ((T.nuisRep_58a hη₁ C₁).φ n) x) ((T.nuisRep_58a hη₁ C₁).ν n) :=
    fun n η₁ hη₁ a j => integrable_bdd_mul_chrW ((T.nuisRep_58a hη₁ C₁).ortho n) (B := B n a ^ j)
      ⟨(((hMm n a).comp hof).pow_const j).aestronglyMeasurable, ae_of_all _ fun x => hpw n a j _⟩
  choose C2 hC2 using fun a => (hES a).e2
  have hC20 : ∀ a, 0 ≤ C2 a := fun a => le_trans (mul_nonneg (sq_nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun ω _ => sq_nonneg _)) (hC2 a 0)
  set C₂ := C₀ * (2 * (C₁ ^ 2 * ∑ a, C2 a))
  have hsum : 0 ≤ ∑ a, C2 a := Finset.sum_nonneg fun a _ => hC20 a
  have hC₂ : 0 ≤ C₂ := by positivity
  have h2 : ∀ (n : ℕ) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H'), ‖η₁ - η₀‖ ≤ D₀ → ∀ a,
      ∫ x, (T.nuisRep_58a hη₁ C₁).M n a x ^ 2 * chrW ((T.nuisRep_58a hη₁ C₁).φ n) x ∂(T.nuisRep_58a hη₁ C₁).ν n ≤ C₂ := by
    intro n η₁ hη₁ hηD a
    have hfin : IsFiniteMeasure (csMeas (volume.restrict (Ch (h n) : Set E))) := by
      have : IsFiniteMeasure (volume.restrict (Ch (h n) : Set E)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (volume_Ch_ne_top _).lt_top⟩
      unfold csMeas; infer_instance
    have hi2 : Integrable (fun x : E × Fin 2 => Me n a (WithLp.ofLp x.1) ^ 2) (csMeas (volume.restrict (Ch (h n) : Set E))) :=
      Integrable.of_bound (((hMm n a).comp hof).pow_const 2).aestronglyMeasurable (B n a ^ 2)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hpw n a 2 _)
    have hfst : ∫ x : E × Fin 2, Me n a (WithLp.ofLp x.1) ^ 2 ∂csMeas (volume.restrict (Ch (h n) : Set E)) =
        2 * (C₁ ^ 2 * (δ n a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, envM_58a (h n) g k a ω ^ 2)) := by
      refine (P3FoldCov.integral_csMeas_fst' (d := d) (T.stage n).h_pos (g := fun ω => Me n a ω ^ 2) ((hMm n a).pow_const 2)
        (hpw n a 2)).trans ?_
      simp only [Me, mul_pow]
      rw [integral_const_mul, integral_const_mul]
    calc _ ≤ ∫ x : E × Fin 2, C₀ * Me n a (WithLp.ofLp x.1) ^ 2 ∂csMeas (volume.restrict (Ch (h n) : Set E)) :=
          integral_mono (hint n η₁ hη₁ a 2) (hi2.const_mul C₀) fun x => by
            show Me n a (WithLp.ofLp x.1) ^ 2 * _ ≤ _
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hchr C₁ n η₁ hη₁ hηD x) (sq_nonneg _)
      _ = C₀ * (2 * (C₁ ^ 2 * (δ n a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, envM_58a (h n) g k a ω ^ 2))) := by
          rw [integral_const_mul, hfst]
      _ ≤ C₂ := by
          have h3 := (hC2 a n).trans (Finset.single_le_sum (f := C2) (fun b _ => hC20 b) (Finset.mem_univ a))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) zero_le_two) hC₀
  refine ⟨⟨C₂, hC₂, h2⟩, fun ε hε => ?_, hint⟩
  -- `∫M⁴Π ≤ sup M² ∫M²Π`
  set t := Real.sqrt (ε / (C₂ + 1)) / (|C₁| + 1)
  have ht : 0 < t := div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity)
  have hall : ∀ᶠ n in atTop, ∀ a, ∀ ω, δ n a * envM_58a (h n) g k a ω ≤ t := eventually_all.2 fun a => (hES a).e3b t ht
  filter_upwards [hall] with n hn η₁ hη₁ hηD a
  have hM2 : ∀ ω, Me n a ω ^ 2 ≤ ε / (C₂ + 1) := fun ω => by
    have h0 : 0 ≤ δ n a * envM_58a (h n) g k a ω := mul_nonneg ((T.stage n).δ_nonneg a) (envM_nonneg_58a _ _ _ _ _)
    have h1 : |Me n a ω| ≤ Real.sqrt (ε / (C₂ + 1)) := by
      simp only [Me]
      rw [abs_mul, abs_of_nonneg h0]
      calc |C₁| * _ ≤ (|C₁| + 1) * t := mul_le_mul (by linarith) (hn a ω) h0 (by positivity)
        _ = _ := mul_div_cancel₀ _ (by positivity)
    rw [← sq_abs]
    calc |Me n a ω| ^ 2 ≤ Real.sqrt (ε / (C₂ + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := Real.sq_sqrt (by positivity)
  calc _ ≤ ∫ x, ε / (C₂ + 1) * ((T.nuisRep_58a hη₁ C₁).M n a x ^ 2 * chrW ((T.nuisRep_58a hη₁ C₁).φ n) x) ∂(T.nuisRep_58a hη₁ C₁).ν n :=
        integral_mono (hint n η₁ hη₁ a 4) ((hint n η₁ hη₁ a 2).const_mul _) fun x => by
          show Me n a (WithLp.ofLp x.1) ^ 4 * _ ≤ ε / (C₂ + 1) * (Me n a (WithLp.ofLp x.1) ^ 2 * _)
          have hw := chrW_nonneg ((T.nuisRep_58a hη₁ C₁).φ n) x
          have h1 := mul_le_mul_of_nonneg_right (hM2 (WithLp.ofLp x.1)) (mul_nonneg (sq_nonneg (Me n a (WithLp.ofLp x.1))) hw)
          refine le_trans (le_of_eq ?_) h1
          ring
    _ = ε / (C₂ + 1) * _ := integral_const_mul _ _
    _ ≤ ε / (C₂ + 1) * C₂ := mul_le_mul_of_nonneg_left (h2 n η₁ hη₁ hηD a) (by positivity)
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end MLEJets.Bridge
