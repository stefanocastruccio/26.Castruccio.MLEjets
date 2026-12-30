import MLEJets.NlBetaQuGram2
import MLEJets.QuordersBetaUpper
import MLEJets.Bridge.P1CorVerifyDBessel

/-!
# `prop:quorders` with unknown smoothness: the diagonal upper bounds `I_{n,aa} ≤ C∫_{|ω|≤n^{1/d}}m_a²`

Paper: `supp/part1.tex` l.632-634 (proof of `prop:quorders`, *Assumption `ass:info`*): "`I_{n,aa} ≤ ½∫s_a²dμ_T ≤
C∫_{|ω|≤n^{1/d}}m_a²` (Lemma `gd-lem:bessel`(c), with Lemma `lem:gdhs`(d) for power envelopes and the moment bound
for `β`)", in the coordinates centred at `L = (1/d)log n` (`m_τ = 1`, `m_β = 1 + |log{(1+|ω|)n^{-1/d}}|`,
`m_a = w_{γ_a}`).

General:
* **`info_le_bessel_pow`**: for `f` positive, even, integrable, with the ratio bound `f(ω) ≤ C(1+|ζ|)^Mf(ω−ζ)`,
  every design of `n ≥ 1` distinct points in a bounded `D` and every measurable symbol `|s| ≤ C_sw_γ`:
  `½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ CC_s²∫_{|ω|<n^{1/d}}w_γ²` (`gd-lem:bessel`(c) and `lem:gdhs`(d); the argument of
  `P1ScoreFamily.Iθ_diag_le_Jm`, for any symbol).

Model (the noiseless `NlBetaFamily` model in centred coordinates, `Δ = 1`):
* `symb_single`: the symbol of the coordinate `a` is `s_a + 2Lₙ[a = β]`.
* `mfun`, `menvβ`: `m_a` and `∫_{|ω|<n^{1/d}}m_a²`.
* `info_diag_eq`: `I_{n,aa} = ½tr(Σ⁻¹Σ[s_af₀]Σ⁻¹Σ[s_af₀])` with the symbol of `a`.
* **`info_diag_le_menv`**: on designs of `n = Kₙ` distinct points of a bounded `D`, at least `c_sn^{-1/d}` apart,
  with `|Lₙ − (1/d)log n| ≤ B_L`, and power bounds `|s_a| ≤ C_ew_{γ_a}` for the coordinates other than `τ`, `β`:
  `I_{n,aa} ≤ C∫_{|ω|<n^{1/d}}m_a²` for every coordinate (`info_beta_le_sep` for `τ` and `β`, whose symbols are
  bounded by `Cm_β`; `info_le_bessel_pow` for the others).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Christoffel
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The Bessel bound for a symbol with a power envelope** (see the module docstring). -/
theorem info_le_bessel_pow (hd : 0 < d) {D : Set E} (hD : Bornology.IsBounded D) {f : E → ℝ}
    (hpos : ∀ ω, 0 < f ω) (heven : ∀ ω, f (-ω) = f ω) (hfm : Measurable f) (hfi : Integrable f) {CF M : ℝ}
    (hCF : 0 ≤ CF) (hratio : ∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (x : Fin n → E), Function.Injective x → (∀ j, x j ∈ D) → 1 ≤ n →
      ∀ (s : E → ℝ) (γ Cs : ℝ), 0 ≤ γ → Measurable s → (∀ ω, |s ω| ≤ Cs * wP γ ω) →
        (1 / 2 : ℝ) * ((specCov volume x f)⁻¹ * specCov volume x (fun ω => s ω * f ω) * (specCov volume x f)⁻¹ *
          specCov volume x (fun ω => s ω * f ω)).trace ≤
          C * Cs ^ 2 * ∫ ω in ball (0 : E) ((n : ℝ) ^ ((d : ℝ)⁻¹)), wP γ ω ^ 2 := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨C₀, -, hmain⟩ := Gdhs.gdhs_d_paper (d := d) hD CF M hCF
  set Mx : ENNReal := max (ENNReal.ofReal C₀) (volume (ball (0 : Freq d) 1))⁻¹ with hMx
  have hMx : Mx ≠ ⊤ := (max_lt ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.2 (measure_ball_pos _ _ one_pos))).ne
  refine ⟨Mx.toReal / 2 + 1, by positivity, fun {n} x hx hxD hn s γ Cs hγ hsm hs => ?_⟩
  obtain ⟨h1, -, -, -⟩ := hmain f hpos heven hfm hfi hratio x hx hxD hn
  have hCs0 : 0 ≤ Cs := by
    have := (abs_nonneg _).trans (hs 0)
    have h0 : 0 < wP γ (0 : E) := by unfold wP; positivity
    exact nonneg_of_mul_nonneg_left this h0
  set ψ : ℝ → ℝ := fun t => (1 + max t 0) ^ (-γ) with hψ
  have hψanti : Antitone ψ := fun s t hst => Real.rpow_le_rpow_of_nonpos (by positivity)
    (by have := max_le_max_right 0 hst; linarith) (by linarith)
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t => by positivity
  have hanti : Antitone fun t => ENNReal.ofReal (ψ t ^ 2) := fun s t hst =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hψ0 t) (hψanti hst) 2)
  have hb := h1 _ hanti
  rw [finrank_euclideanSpace_fin] at hb
  have hψm : ∀ ω : E, ψ ‖ω‖ = wP γ ω := fun ω => by
    simp only [ψ, wP, max_eq_left (norm_nonneg ω)]
  have hψ1 : ∀ t, ψ t ≤ 1 := fun t => Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [le_max_right t 0]) (by linarith)
  have hmm : Measurable fun ω : E => wP γ ω ^ 2 := ((continuous_wP γ).pow 2).measurable
  have hint : IntegrableOn (fun ω : E => wP γ ω ^ 2) (ball (0 : E) ((n : ℝ) ^ ((d : ℝ)⁻¹))) volume := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne hmm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [← hψm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hψ0 _) (hψ1 _)
  set J := ∫ ω in ball (0 : E) ((n : ℝ) ^ ((d : ℝ)⁻¹)), wP γ ω ^ 2
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_ball fun ω _ => sq_nonneg _
  have hJ : ∫⁻ ω in ball (0 : E) ((n : ℝ) ^ ((d : ℝ)⁻¹)), ENNReal.ofReal (ψ ‖ω‖ ^ 2) = ENNReal.ofReal J := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _)]
    simp_rw [hψm]
  rw [hJ] at hb
  set g : E → ℝ := gramDens volume x f with hg
  have hg0 : ∀ ω, 0 ≤ g ω := gramDens_nonneg x (fun ω => (hpos ω).le) hfi
  have hgm : Measurable g := measurable_gramDens x hfm
  have hsc : ∀ ω, s ω ^ 2 ≤ Cs ^ 2 * ψ ‖ω‖ ^ 2 := fun ω => by
    rw [← sq_abs, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [hψm]; exact hs ω
  have hsf : Integrable fun ω => s ω * f ω := by
    refine (hfi.const_mul Cs).mono' (hsm.mul hfm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos ω)]
    refine mul_le_mul_of_nonneg_right ((hs ω).trans ?_) (hpos ω).le
    rw [← hψm]; exact mul_le_of_le_one_right hCs0 (hψ1 _)
  have hssf : Integrable fun ω => s ω ^ 2 * f ω := by
    refine (hfi.const_mul (Cs ^ 2)).mono' ((hsm.pow_const 2).mul hfm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hpos ω).le)]
    refine mul_le_mul_of_nonneg_right ((hsc ω).trans ?_) (hpos ω).le
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hψ0 _) (hψ1 _))
  have hI := info_le_half_integral_gramDens (μ := volume) x (f := f) (s := s) (fun ω => (hpos ω).le) hfi hsf hssf
  have hlint : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2 * g ω) ≤ ENNReal.ofReal (Cs ^ 2) * (Mx * ENNReal.ofReal J) := by
    calc ∫⁻ ω, ENNReal.ofReal (s ω ^ 2 * g ω)
        ≤ ∫⁻ ω, ENNReal.ofReal (Cs ^ 2) * (ENNReal.ofReal (g ω) * ENNReal.ofReal (ψ ‖ω‖ ^ 2)) := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (hg0 ω), ← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [hsc ω, hg0 ω]
      _ = ENNReal.ofReal (Cs ^ 2) * ∫⁻ ω, ENNReal.ofReal (ψ ‖ω‖ ^ 2)
            ∂(volume.withDensity fun ω => ENNReal.ofReal (g ω)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_withDensity_eq_lintegral_mul (μ := volume) (f := fun ω => ENNReal.ofReal (g ω))
              (ENNReal.measurable_ofReal.comp hgm) (g := fun ω => ENNReal.ofReal (ψ ‖ω‖ ^ 2))
              (ENNReal.measurable_ofReal.comp ((hψanti.measurable.comp measurable_norm).pow_const 2))]
          rfl
      _ ≤ _ := by gcongr
  have hint2 : ∫ ω, s ω ^ 2 * g ω ≤ Cs ^ 2 * Mx.toReal * J := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hg0 ω))
      (((hsm.pow_const 2).mul hgm).aestronglyMeasurable)]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hMx ENNReal.ofReal_ne_top)) hlint).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal hJ0]
    ring
  refine hI.trans ?_
  have hM0 : 0 ≤ Mx.toReal := ENNReal.toReal_nonneg
  nlinarith [hint2, hJ0, mul_nonneg (sq_nonneg Cs) hM0, mul_nonneg (sq_nonneg Cs) hJ0]

/-- `|B(0, n^{1/d})| = n|B(0,1)|`. -/
lemma integral_ball_one (hd : 0 < d) {n : ℕ} :
    ∫ ω in ball (0 : E) ((n : ℝ) ^ ((d : ℝ)⁻¹)), (1 : ℝ) = n * volume.real (ball (0 : E) 1) := by
  haveI : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    MeasureTheory.Measure.addHaar_ball (volume : Measure E) (0 : E) (by positivity),
    finrank_euclideanSpace_fin, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _), Measure.real]

lemma one_le_mBeta (n d : ℝ) (ω : E) : 1 ≤ MLEJets.Part1Partials.mBeta n d ω := by
  unfold MLEJets.Part1Partials.mBeta; linarith [abs_nonneg (Real.log ((1 + ‖ω‖) * n ^ (-(1 / d))))]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The symbol of the coordinate `a` in centred coordinates: `s_a + 2Lₙ[a = β]`. -/
lemma symb_single (L : ℕ → ℝ) (n : ℕ) (a : Fin q) (ω : E) :
    P.symb L n (Pi.single a 1) ω = P.sc a ω + if a = P.iβ then 2 * L n else 0 := by
  simp only [symb]
  rw [uncentreCLM_apply, map_add, map_smul, smul_eq_mul]
  have := P.sc_τ ω
  simp only [sc] at this ⊢
  rw [this]
  by_cases h : a = P.iβ
  · subst h; simp
  · simp [h, Pi.single_apply, Ne.symm h]

/-- `m_a`: `1` for `τ`, `m_β = 1 + |log{(1+|ω|)n^{-1/d}}|` for `β`, `w_{γ_a}` otherwise (`n = Kₙ`). -/
def mfun (Kd : ℕ → ℕ) (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) (ω : E) : ℝ :=
  if a = P.iτ then 1 else if a = P.iβ then MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω else wP (γ a) ω

/-- `∫_{|ω|<n^{1/d}}m_a²`. -/
def menvβ (Kd : ℕ → ℕ) (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) : ℝ :=
  ∫ ω in ball (0 : E) ((Kd n : ℝ) ^ ((d : ℝ)⁻¹)), P.mfun Kd γ n a ω ^ 2

/-- The Fisher information about `ϑ` (centred coordinates, `Δ = 1`) of the noiseless data on the design. -/
def Iβ (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℝ :=
  ((P.p1CovC L Kd x (fun _ _ => 1)).toCovData hx (P.p1CovC_pos L Kd x _) (P.DrC L (fun _ _ => 1))).info n P.η0

/-- `I_{n,aa} = tr(Σ⁻¹Σ[s f₀]Σ⁻¹Σ[s f₀])/2`, `s = s_a + 2Lₙ[a = β]`. -/
theorem info_diag_eq (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n))
    (n : ℕ) (a : Fin q) :
    P.Iβ L Kd x hx n a a = ((specCov volume (x n) P.f0)⁻¹ *
      specCov volume (x n) (fun ω => (P.sc a ω + if a = P.iβ then 2 * L n else 0) * P.f0 ω) *
      (specCov volume (x n) P.f0)⁻¹ *
      specCov volume (x n) (fun ω => (P.sc a ω + if a = P.iβ then 2 * L n else 0) * P.f0 ω)).trace / 2 := by
  have h := Bridge.P1CovData.quad_info_eq_trace (C := P.p1CovC L Kd x (fun _ _ => 1)) hx (P.p1CovC_pos L Kd x _)
    (DrE := P.DrC L (fun _ _ => 1)) (P.DrC_int L _) n (Pi.single a 1)
  have hq : (Pi.single a (1 : ℝ) : Fin q → ℝ) ⬝ᵥ (P.Iβ L Kd x hx n *ᵥ Pi.single a 1) = P.Iβ L Kd x hx n a a := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hs : ∀ ω, Bridge.P1CovData.sv (P.DrC L (fun _ _ => 1)) n P.η0 (Pi.single a 1) ω =
      P.sc a ω + if a = P.iβ then 2 * L n else 0 := fun ω => by
    rw [P.sv_DrC]
    have : (fun b => (fun (_ : ℕ) (_ : Fin q) => (1 : ℝ)) n b * (Pi.single a (1 : ℝ) : Fin q → ℝ) b) =
        Pi.single a 1 := funext fun b => one_mul _
    rw [this, P.symb_single]
  have hxx : (P.p1CovC L Kd x (fun _ _ => 1)).x = x := rfl
  rw [← hq]
  refine h.trans ?_
  have hfun : (fun ω => Bridge.P1CovData.sv (P.DrC L (fun _ _ => 1)) n (P.p1CovC L Kd x (fun _ _ => 1)).η0
      (Pi.single a 1) ω * (P.p1CovC L Kd x (fun _ _ => 1)).f0 ω) =
      fun ω => (P.sc a ω + if a = P.iβ then 2 * L n else 0) * P.f0 ω := funext fun ω => by
    rw [p1CovC_η0, hs, p1CovC_f0]
  rw [hfun, hxx, p1CovC_f0]
  rfl

set_option maxHeartbeats 2000000 in
/-- **`I_{n,aa} ≤ C∫_{|ω|<n^{1/d}}m_a²` for every coordinate** (see the module docstring). -/
theorem info_diag_le_menv (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) {Ce : ℝ}
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ Kd n → ∀ a, P.Iβ L Kd x hx n a a ≤ C * P.menvβ Kd γ n a := by
  classical
  haveI : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hpos : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  obtain ⟨Cs, hCs0, Hs⟩ := Wendland.info_beta_le_sep (d := d) hd P.dim_lt P.c0_pos P.f0_meas P.lo P.hi P.f0_even
    hcs hD
  obtain ⟨Cb, hCb, Hb⟩ := info_le_bessel_pow hd hD hpos P.f0_even P.f0_meas P.f0_integrable
    (div_nonneg P.C0_pos.le P.c0_pos.le) P.ratio0
  set V1 := volume.real (ball (0 : E) 1)
  have hV1 : 0 < V1 := by
    simp only [V1, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  set Cβ := P.Cβ
  have hCβ : 0 ≤ Cβ := (abs_nonneg _).trans (P.score_β 0)
  set Cm := Cβ + 2 * BL + 2
  refine ⟨max (max (Cs / V1 + 1) (Cs * Cm ^ 2 / V1 + 1)) (Cb * max Ce 0 ^ 2 + 1), by positivity,
    fun n hn a => ?_⟩
  have hn1 : (1 : ℝ) ≤ Kd n := by exact_mod_cast hn
  have hsep' : ∀ j k, j ≠ k → cs * ((Kd n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k) := hsep n
  rw [P.info_diag_eq]
  have hball1 := integral_ball_one (d := d) hd (n := Kd n)
  by_cases haτ : a = P.iτ
  · -- `τ`: the symbol `1`
    subst haτ
    have hne : P.iτ ≠ P.iβ := P.τβ
    have hs1 : ∀ ω, P.sc P.iτ ω + (if P.iτ = P.iβ then 2 * L n else 0) = 1 := fun ω => by
      rw [ite_eq_right hne, P.sc_τ, add_zero]
    have H := Hs (Kd n) hn (x n) (hx n) (hxD n) hsep' (fun _ => 1) 1 measurable_const
      (fun ω => by rw [abs_one, one_mul]; exact one_le_mBeta _ _ _)
    have hm : P.menvβ Kd γ n P.iτ = Kd n * V1 := by
      unfold menvβ mfun; simp only [ite_true, one_pow]; exact hball1
    simp_rw [hs1]
    rw [hm]
    have hle : Cs / V1 + 1 ≤ max (max (Cs / V1 + 1) (Cs * Cm ^ 2 / V1 + 1)) (Cb * max Ce 0 ^ 2 + 1) :=
      (le_max_left _ _).trans (le_max_left _ _)
    have : Cs * 1 ^ 2 * (Kd n : ℝ) ≤ (Cs / V1 + 1) * (Kd n * V1) := by
      rw [one_pow, mul_one]
      have : (Cs / V1 + 1) * (Kd n * V1) = Cs * Kd n + Kd n * V1 := by field_simp
      rw [this]; nlinarith
    have h2 : (Cs / V1 + 1) * (Kd n * V1) ≤ max (max (Cs / V1 + 1) (Cs * Cm ^ 2 / V1 + 1))
        (Cb * max Ce 0 ^ 2 + 1) * (Kd n * V1) := mul_le_mul_of_nonneg_right hle (by positivity)
    have h3 : ((specCov volume (x n) P.f0)⁻¹ * specCov volume (x n) (fun ω => 1 * P.f0 ω) *
        (specCov volume (x n) P.f0)⁻¹ * specCov volume (x n) (fun ω => 1 * P.f0 ω)).trace / 2 =
        (1 / 2 : ℝ) * ((specCov volume (x n) P.f0)⁻¹ * specCov volume (x n) (fun ω => (fun _ => (1 : ℝ)) ω *
          P.f0 ω) * (specCov volume (x n) P.f0)⁻¹ * specCov volume (x n) (fun ω => (fun _ => (1 : ℝ)) ω *
            P.f0 ω)).trace := by ring
    rw [h3]
    linarith
  by_cases haβ : a = P.iβ
  · -- `β`: the centred smoothness score, `|s| ≤ C_m m_β`
    subst haβ
    have hsb : ∀ ω, |P.sc P.iβ ω + (if P.iβ = P.iβ then 2 * L n else 0)| ≤
        Cm * MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω := fun ω => by
      rw [ite_eq_left rfl]
      have hω : 0 < 1 + ‖ω‖ := by positivity
      have hlog : Real.log ((1 + ‖ω‖) * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) =
          Real.log (1 + ‖ω‖) - Real.log (Kd n) / d := by
        rw [Real.log_mul hω.ne' (by positivity), Real.log_rpow (by linarith)]; ring
      have e : P.sc P.iβ ω + 2 * L n = (P.sc P.iβ ω + 2 * Real.log (1 + ‖ω‖)) -
          2 * Real.log ((1 + ‖ω‖) * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) + 2 * (L n - Real.log (Kd n) / d) := by
        rw [hlog]; ring
      rw [e]
      have h1 : |P.sc P.iβ ω + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ := P.score_β ω
      have h2 := hL n
      have hm1 := one_le_mBeta (d := d) (Kd n : ℝ) d ω
      unfold MLEJets.Part1Partials.mBeta at hm1 ⊢
      set Λ := |Real.log ((1 + ‖ω‖) * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))|
      have hΛ : 0 ≤ Λ := abs_nonneg _
      calc _ ≤ |P.sc P.iβ ω + 2 * Real.log (1 + ‖ω‖)| + 2 * Λ + 2 * |L n - Real.log (Kd n) / d| := by
            refine (abs_add_le _ _).trans ?_
            refine add_le_add ((abs_sub _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
            · rw [abs_mul, abs_two]
            · rw [abs_mul, abs_two]
        _ ≤ Cβ + 2 * Λ + 2 * BL := by linarith
        _ ≤ Cm * (1 + Λ) := by simp only [Cm]; nlinarith
    have H := Hs (Kd n) hn (x n) (hx n) (hxD n) hsep' (fun ω => P.sc P.iβ ω + if P.iβ = P.iβ then 2 * L n else 0)
      Cm ((P.sc_meas _).add measurable_const) hsb
    have hm : (Kd n : ℝ) * V1 ≤ P.menvβ Kd γ n P.iβ := by
      rw [← hball1]
      unfold menvβ mfun
      simp only [ite_eq_right P.τβ.symm, ite_true]
      refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
        |>.mono_set ball_subset_closedBall) ?_ measurableSet_ball fun ω _ => ?_
      · refine ((Wendland.continuous_mBeta (d := d) (by linarith : (0 : ℝ) < (Kd n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : E) ((Kd n : ℝ) ^ ((d : ℝ)⁻¹))) |>.mono_set ball_subset_closedBall
      · have := one_le_mBeta (d := d) (Kd n : ℝ) d ω; nlinarith
    beta_reduce at H
    have hle : Cs * Cm ^ 2 / V1 + 1 ≤ max (max (Cs / V1 + 1) (Cs * Cm ^ 2 / V1 + 1)) (Cb * max Ce 0 ^ 2 + 1) :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hm0 : 0 ≤ (Kd n : ℝ) * V1 := by positivity
    have h4 : Cs * Cm ^ 2 * (Kd n : ℝ) ≤ (Cs * Cm ^ 2 / V1 + 1) * ((Kd n : ℝ) * V1) := by
      have : (Cs * Cm ^ 2 / V1 + 1) * ((Kd n : ℝ) * V1) = Cs * Cm ^ 2 * Kd n + Kd n * V1 := by field_simp
      rw [this]; nlinarith
    have h5 : (Cs * Cm ^ 2 / V1 + 1) * ((Kd n : ℝ) * V1) ≤
        max (max (Cs / V1 + 1) (Cs * Cm ^ 2 / V1 + 1)) (Cb * max Ce 0 ^ 2 + 1) * P.menvβ Kd γ n P.iβ :=
      mul_le_mul hle hm hm0 (by positivity)
    linarith
  · -- the power coordinates
    have hs : ∀ ω, |P.sc a ω + (if a = P.iβ then 2 * L n else 0)| ≤ max Ce 0 * wP (γ a) ω := fun ω => by
      rw [ite_eq_right haβ, add_zero]
      exact (hsenv a haτ haβ ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Part1Lower.wP_nonneg _ _))
    have H := Hb (x n) (hx n) (hxD n) hn (fun ω => P.sc a ω + if a = P.iβ then 2 * L n else 0) (γ a) (max Ce 0)
      (hγ a) ((P.sc_meas _).add measurable_const) hs
    beta_reduce at H
    have hm : P.menvβ Kd γ n a = ∫ ω in ball (0 : E) ((Kd n : ℝ) ^ ((d : ℝ)⁻¹)), wP (γ a) ω ^ 2 := by
      unfold menvβ mfun; simp only [ite_eq_right haτ, ite_eq_right haβ]
    rw [hm]
    have hJ0 : 0 ≤ ∫ ω in ball (0 : E) ((Kd n : ℝ) ^ ((d : ℝ)⁻¹)), wP (γ a) ω ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun ω _ => sq_nonneg _
    have hle : Cb * max Ce 0 ^ 2 ≤ max (max (Cs / V1 + 1) (Cs * Cm ^ 2 / V1 + 1)) (Cb * max Ce 0 ^ 2 + 1) :=
      le_trans (by linarith) (le_max_right _ _)
    have h5 := mul_le_mul_of_nonneg_right hle hJ0
    linarith

end NlBetaFamily

end MLEJets.NlBeta
