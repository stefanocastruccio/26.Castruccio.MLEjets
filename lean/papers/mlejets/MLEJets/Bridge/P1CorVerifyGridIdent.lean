import MLEJets.Bridge.P3PcKGrid
import MLEJets.Bridge.P1CorVerifyGridMain

/-!
# `cor:verify`(c) on grids: `ass:ident` from the `lem:pc-K` hypotheses

Paper: `supp/part1.tex`, Corollary `cor:verify`(c) (l.243-262), "for Assumption `ass:ident`, together with
Assumption `ass:global`"; `lem:pc-K` (Part 3).

General:
* `klDiv_of_lower_bracket`: the Gaussian Kullback–Leibler divergence `KL(N(0,Σ_u) ‖ N(0,Σ₀)) ≥ c|u|² - C` from the
  trace lower bound, the bracket `cΣ₀ ≤ Σ_u ≤ CΣ₀` and `B(u) ≥ c|u|² - C` (`hypK_of_lower_bracket` with the
  divergence of two Gaussian laws instead of a `P3Model`).
* `klDiv_lower_grid`: **`lem:pc-K` for any covariance matrices** on the grid `G_h`, `Σ_u = Σ[1_{C_h}(1+r_u)F_h]`,
  `Σ₀ = Σ[1_{C_h}F_h]` (`P3_lem_pc_K_grid` without a `P3Model`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix Module
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower

set_option linter.unusedSectionVars false

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Gaussian divergence from the lower bound, the bracket and the identifiability bound.** -/
theorem klDiv_of_lower_bracket {N : ℕ → ℕ} {Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hpd : ∀ n u, (Sig n u).PosDef)
    (U : ℕ → Set (P3Vec q)) (Bint : ℕ → P3Vec q → ℝ)
    (hlow : ∃ κ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n,
      κ * (Bint n u - ε * ‖u‖ ^ 2 - C) ≤ p3TrE Sig n u)
    (hspec : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ x : Fin (N n) → ℝ,
      c * (x ⬝ᵥ (Sig n 0 *ᵥ x)) ≤ x ⬝ᵥ (Sig n u *ᵥ x) ∧ x ⬝ᵥ (Sig n u *ᵥ x) ≤ C * (x ⬝ᵥ (Sig n 0 *ᵥ x)))
    (hD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤ Bint n u) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤
      (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 (Sig n u))
        (ProbabilityTheory.multivariateGaussian 0 (Sig n 0))).toReal := by
  obtain ⟨κ, hκ, hlow'⟩ := hlow
  obtain ⟨c₀, C₀, hc₀, hbr⟩ := hspec
  obtain ⟨c, C, hc', hDev⟩ := hD
  obtain ⟨Cε, hε⟩ := hlow' (c / 2) (by positivity)
  obtain ⟨c', hc'', C', hA⟩ := GaussianLean.R1.kl_ID_a_noiseless (P := U) (T := fun n u => p3TrE Sig n u)
    (Q := fun _ u => ‖u‖ ^ 2) (B := fun n u => Bint n u) (κ := fun _ _ => κ) (C₁ := max C Cε) hκ hc' (by
      filter_upwards [hDev, hε] with n h1 h2 u hu
      refine ⟨trace_inv_mul_sub_one_sq_nonneg (hpd n 0) (hpd n u), le_rfl, ?_, ?_⟩
      · have := h1 u hu; have := le_max_left C Cε; linarith
      · have h3 := h2 u hu
        have : κ * (Bint n u - c * ‖u‖ ^ 2 / 2 - max C Cε) ≤ κ * (Bint n u - c / 2 * ‖u‖ ^ 2 - Cε) :=
          mul_le_mul_of_nonneg_left (by have := le_max_right C Cε; linarith) hκ.le
        exact this.trans h3)
  set m := (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2)
  have hm : 0 < m := by
    have : 0 < (Real.sqrt C₀ + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨m * c', m * C', by positivity, ?_⟩
  filter_upwards [hA, hbr] with n hAn hbrn u hu
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ :=
    exists_whiten_diag_bracket (hpd n 0) (hpd n u) (hbrn u hu)
  have hT : c' * ‖u‖ ^ 2 - C' ≤ ∑ i, (lam i - 1) ^ 2 := by rw [hsum]; exact hAn u hu
  obtain ⟨h1, h2⟩ := GaussianLean.R1.kl_ID_klDiv (Sig n 0) (Sig n u) B (hpd n 0) (hpd n u) hB lam hc₀
    hlam hB0 hB1 hT
  exact h1

/-- **`lem:pc-K` for Gaussian laws on the grid** (no model): both directions of the divergence follow; here
the one of `ass:ident`, `KL(N(0,Σ_u) ‖ N(0,Σ₀)) ≥ c|u|² - C`. -/
theorem klDiv_lower_grid {N : ℕ → ℕ} {Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hpd : ∀ n u, (Sig n u).PosDef)
    {h : ℕ → ℝ} {s : ℕ → P3Vec q → E → ℝ}
    {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Δ : ℕ → Fin q → ℝ} {U : ℕ → Set (P3Vec q)}
    (Fh : ℝ → E → ℝ) {β Cf c0 CI Cg : ℝ} (hFG : GridHyp Fh β Cf c0 CI) (hgr : GridGrad Fh Cg)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hm : ∀ n, Function.Injective (m n))
    {D : Set E} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D) (hD0 : volume D ≠ 0)
    (hDf : volume (frontier D) = 0)
    (hcov : ∀ n (k : Fin d → ℤ), h n • zE k ∈ D → ∃ j, m n j = k)
    (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0))
    (hSig0 : ∀ n, Sig n 0 = specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (Fh (h n))))
    (hSigu : ∀ᶠ n in atTop, ∀ u ∈ U n, Sig n u = specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (fun ω => (1 + s n u ω) * Fh (h n) ω)))
    (hΔ : ∀ n a, 0 ≤ Δ n a) (hMe0 : ∀ n a ω, 0 ≤ Me n a ω) (hMec : ∀ n a, Continuous (Me n a))
    {A : ℝ} (hA : 0 ≤ A) (henv : ∀ a, GridEnvSys (d := d) h (fun n => Me n a) (fun n => Δ n a) A)
    {cr Cr C2 : ℝ} (hcr : 0 < cr) (hC2 : 0 ≤ C2)
    (hrange : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω, cr ≤ 1 + s n u ω ∧ 1 + s n u ω ≤ Cr)
    (hsm : ∀ᶠ n in atTop, ∀ u ∈ U n, Measurable (s n u))
    (hse : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω, s n u (-ω) = s n u ω)
    (hsb : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω,
      |s n u ω| ≤ C2 * envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) ω)
    (s' : ℕ → P3Vec q → E → E →L[ℝ] ℝ)
    (hsd : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (s n u) (s' n u y) {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n u y‖ ≤ C2 * envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) y * mEnv (h n) 1 (WithLp.ofLp y))
    (hball : ∀ A : ℝ, ∃ CA : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n,
      ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 A,
        (s n u ω ^ 2 + envBar (fun a => Me n a) (fun a => Δ n a) (WithLp.ofLp u) ω ^ 2) ≤ CA)
    (hD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤
      (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 (Sig n u))
        (ProbabilityTheory.multivariateGaussian 0 (Sig n 0))).toReal := by
  set cD := (volume (closure D)).toReal / (2 * π) ^ d with hcD
  have hDfin : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hcD0 : 0 < cD := by
    have h1 : volume D ≤ volume (closure D) := measure_mono subset_closure
    have h2 : volume (closure D) ≠ ⊤ := hDb.closure.measure_lt_top.ne
    have h3 : 0 < (volume (closure D)).toReal :=
      ENNReal.toReal_pos ((pos_iff_ne_zero.2 hD0).trans_le h1).ne' h2
    positivity
  have hsinf : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω, |s n u ω| ≤ |Cr| + 1 := by
    filter_upwards [hrange] with n hn u hu ω
    obtain ⟨h1, h2⟩ := hn u hu ω
    have := le_abs_self Cr
    rw [abs_le]; constructor <;> linarith
  -- the difference `Σ_u - Σ₀ = Σ[r_uF_h]`
  have hdiff : ∀ᶠ n in atTop, ∀ u ∈ U n, Sig n u - Sig n 0 = specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (fun ω => s n u ω * Fh (h n) ω)) := by
    filter_upwards [hSigu, hsinf, hsm, htend.eventually (ge_mem_nhds one_pos)] with n hn hsn hsmn hn1 u hu
    have hDR := hFG.ratio _ (hh n) hn1
    have hFi : IntegrableOn (Fh (h n)) (Ch (h n)) := integrableOn_F hDR _
    have hsF : IntegrableOn (fun ω => s n u ω * Fh (h n) ω) (Ch (h n)) :=
      hFi.bdd_mul (c := |Cr| + 1) (hsmn u hu).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hsn u hu ω)
    have hS := measurableSet_Ch (d := d) (h n)
    have e1 : (Ch (h n) : Set E).indicator (fun ω => s n u ω * Fh (h n) ω) =
        fun ω => (Ch (h n) : Set E).indicator (fun ω => (1 + s n u ω) * Fh (h n) ω) ω -
          (Ch (h n) : Set E).indicator (Fh (h n)) ω := by
      funext ω; by_cases hω : ω ∈ (Ch (h n) : Set E) <;> simp [hω]; ring
    rw [e1, specCov_sub' _ ((integrable_indicator_iff hS).2 ((hFi.add hsF).congr_fun
        (fun ω _ => by simp only [Pi.add_apply]; ring) hS)) ((integrable_indicator_iff hS).2 hFi),
      hn u hu, hSig0 n]
  have hlow := p3PcKLower_grid Fh hFG hgr hFe m hm hDm hDb hD0 hDf hcov hh htend hSig0 hdiff hΔ hMe0 hMec
    hC2 hsm hse hsb hsinf s' hsd hsdb hball hA henv
  refine klDiv_of_lower_bracket hpd U (fun n u => ∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) ⟨cD / 2, by positivity,
    fun ε hε => ?_⟩ ⟨cr, Cr, hcr, ?_⟩ hD
  · obtain ⟨C, hC⟩ := hlow (min (1 / 2) (cD / 2 * ε)) (lt_min (by norm_num) (by positivity))
    refine ⟨C / (cD / 2), ?_⟩
    filter_upwards [hC] with n hn u hu
    have h1 := hn u hu
    have hW0 : 0 ≤ ∫ ω in (Ch (h n) : Set E), s n u ω ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hm1 : min (1 / 2) (cD / 2 * ε) ≤ 1 / 2 := min_le_left _ _
    have hm2 : min (1 / 2) (cD / 2 * ε) ≤ cD / 2 * ε := min_le_right _ _
    have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have a1 : cD / 2 * (∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) ≤
        (1 - min (1 / 2) (cD / 2 * ε)) * cD * (∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) := by
      have : cD / 2 ≤ (1 - min (1 / 2) (cD / 2 * ε)) * cD := by nlinarith
      exact mul_le_mul_of_nonneg_right this hW0
    have a2 : min (1 / 2) (cD / 2 * ε) * ‖u‖ ^ 2 ≤ cD / 2 * ε * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm2 hu0
    have a3 : cD / 2 * (C / (cD / 2)) = C := by field_simp
    have : cD / 2 * ((∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) - ε * ‖u‖ ^ 2 - C / (cD / 2)) =
        cD / 2 * (∫ ω in (Ch (h n) : Set E), s n u ω ^ 2) - cD / 2 * ε * ‖u‖ ^ 2 - C := by
      rw [mul_sub, mul_sub, a3]; ring
    rw [this]; linarith
  · filter_upwards [hSigu, hrange, hsm, htend.eventually (ge_mem_nhds one_pos)] with n hn hrn hsmn hn1 u hu y
    have hDR := hFG.ratio _ (hh n) hn1
    have hFi : IntegrableOn (Fh (h n)) (Ch (h n)) := integrableOn_F hDR _
    have hS := measurableSet_Ch (d := d) (h n)
    have hF0 : ∀ ω, 0 ≤ Fh (h n) ω := fun ω => (hDR.pos ω).le
    have hsF : IntegrableOn (fun ω => (1 + s n u ω) * Fh (h n) ω) (Ch (h n)) :=
      hFi.bdd_mul (c := |Cr| + |cr| + 1) ((hsmn u hu).const_add 1).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_le]
          obtain ⟨a1, a2⟩ := hrn u hu ω
          have := le_abs_self Cr; have := neg_abs_le cr; have := abs_nonneg Cr; have := abs_nonneg cr
          constructor <;> linarith)
    rw [hn u hu, hSig0 n]
    refine specCov_bracket_of_ratio _ ((integrable_indicator_iff hS).2 hsF) ((integrable_indicator_iff hS).2 hFi)
      (fun ω => ?_) (fun ω => ?_) y
    · by_cases hω : ω ∈ (Ch (h n) : Set E)
      · simp only [Set.indicator_of_mem hω]; exact mul_le_mul_of_nonneg_right (hrn u hu ω).1 (hF0 ω)
      · simp [Set.indicator_of_notMem hω]
    · by_cases hω : ω ∈ (Ch (h n) : Set E)
      · simp only [Set.indicator_of_mem hω]; exact mul_le_mul_of_nonneg_right (hrn u hu ω).2 (hF0 ω)
      · simp [Set.indicator_of_notMem hω]


/-! ### Folding bounds -/

lemma foldE_pos_of_foldDens {h : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : FoldDens h f) (hpos : ∀ v, 0 < f v) (ω : E) :
    0 < foldE h f ω := by
  unfold foldE foldSum
  refine (hf.summable _).tsum_pos (fun _ => hf.nonneg _) 0 ?_
  simpa only [intVec_zero, smul_zero, add_zero] using hpos _

lemma foldE_le_of_le {h : ℝ} {f g : (Fin d → ℝ) → ℝ} (hf : FoldDens h f) (hg : FoldDens h g) {c : ℝ}
    (hle : ∀ v, g v ≤ c * f v) (ω : E) : foldE h g ω ≤ c * foldE h f ω := by
  unfold foldE foldSum
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun q => hle _) (hg.summable _) ((hf.summable _).mul_left c)

/-! ### The Part 1 family on a grid: `r_u = (f_ϑ)_h/(f₀)_h - 1` -/

namespace P1ScoreFamily

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

/-- `f_ϑ` at `ϑ = ϑ₀ + Δₙu` (nuisance `η₀`), in coordinates `ℝ^d`. -/
noncomputable def fLoc (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) P.η0 (WithLp.toLp 2 v))

/-- **`r_u = (f_{ϑ₀+Δₙu})_h/(f₀)_h - 1`** on the cube, the ratio of `ass:global` and `lem:pc-K`. -/
noncomputable def rGrid (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (n : ℕ) (v : P3Vec q) (ω : E) : ℝ :=
  foldE (h n) (P.fLoc Δ n (WithLp.ofLp v)) ω / foldE (h n) P.f0R ω - 1

lemma fLoc_bounds {Δ : ℕ → Fin q → ℝ} {n : ℕ} {u : Fin q → ℝ} (hθ : p3Loc P.θ0 (Δ n) u ∈ P.U) (v : Fin d → ℝ) :
    Real.exp (-P.Kr) * P.f0R v ≤ P.fLoc Δ n u v ∧ P.fLoc Δ n u v ≤ Real.exp P.Kr * P.f0R v := by
  obtain ⟨h1, h2⟩ := P.ratio_bd hθ P.η0_mem (WithLp.toLp 2 v)
  have hf : 0 < P.f0R v := Real.exp_pos _
  exact ⟨(le_div_iff₀ hf).1 h1, (div_le_iff₀ hf).1 h2⟩

lemma fLoc_even (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (v : Fin d → ℝ) :
    P.fLoc Δ n u (-v) = P.fLoc Δ n u v := by
  have e : (WithLp.toLp 2 (-v) : E) = -WithLp.toLp 2 v := rfl
  simp only [fLoc, e, P.even]

lemma measurable_fLoc (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) : Measurable (P.fLoc Δ n u) :=
  Real.measurable_exp.comp ((P.meas _ _).comp (PiLp.continuous_toLp 2 _).measurable)

lemma foldDens_fLoc {Δ : ℕ → Fin q → ℝ} {n : ℕ} {u : Fin q → ℝ} (hθ : p3Loc P.θ0 (Δ n) u ∈ P.U) {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) : FoldDens h (P.fLoc Δ n u) :=
  foldDens_of_le (P.foldDens_f0R hh hh1) (P.measurable_fLoc Δ n u) (fun _ => (Real.exp_pos _).le)
    (fun v => (P.fLoc_bounds hθ v).2) (P.fLoc_even Δ n u)

set_option maxHeartbeats 800000 in
/-- **`ass:ident` divergence bound on grids from the hypotheses of `lem:pc-K`** (`cor:verify`(c)). For a Part 1
family on the grid design `x_j = h m_j` (`G_h = hℤ^d ∩ D`), with `Θ ⊆ U`, and `F_h = (f₀)_h`,
`r_u = (f_{ϑ₀+Δₙu})_h/(f₀)_h - 1` (`rGrid`): if `F_h` satisfies (i)–(iv) of `sec:taper` (`GridHyp`) and the
gradient bound (`GridGrad`), `(M_a,Δ_a)` is an envelope system, `r_u` has the envelope and gradient bounds and the
local `L²` bound of `lem:pc-K`, and (`ass:global`) `∫_{C_h} r_u² ≥ c|u|² - C`, then
`klG = KL(N(0,Σₙ(u)) ‖ N(0,Σₙ(0))) ≥ c'|u|² - C'` on `Uₙ = Δₙ⁻¹(Θ - ϑ₀)`. The identification of the Part 1
covariances with the folded ones (`Σₙ(u) = Σ[1_{C_h}(1+r_u)F_h]`, `specCov_grid_fold`), their positivity, the
bracket `e^{-K_r} ≤ 1 + r_u ≤ e^{K_r}` (`ratio_bd`), and the measurability and evenness of `r_u` are derived. -/
theorem klG_ge_grid (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) {h : ℕ → ℝ} (m : ∀ n, Fin (K n) → Fin d → ℤ)
    (hm : ∀ n, Function.Injective (m n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    {D : Set E} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D) (hD0 : volume D ≠ 0)
    (hDf : volume (frontier D) = 0) (hcov : ∀ n (k : Fin d → ℤ), h n • zE k ∈ D → ∃ j, m n j = k)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {β Cf c0 CI Cg : ℝ} (hFG : GridHyp (fun t => foldE t P.f0R) β Cf c0 CI)
    (hgr : GridGrad (fun t => foldE t P.f0R) Cg)
    {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Δe : ℕ → Fin q → ℝ}
    (hΔ : ∀ n a, 0 ≤ Δe n a) (hMe0 : ∀ n a ω, 0 ≤ Me n a ω) (hMec : ∀ n a, Continuous (Me n a))
    {A : ℝ} (hA : 0 ≤ A) (henv : ∀ a, GridEnvSys (d := d) h (fun n => Me n a) (fun n => Δe n a) A)
    {C2 : ℝ} (hC2 : 0 ≤ C2)
    (hsb : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ P.locSet (P.Δn K x hx) Θ n → ∀ ω,
      |P.rGrid (P.Δn K x hx) h n v ω| ≤ C2 * envBar (fun a => Me n a) (fun a => Δe n a) (WithLp.ofLp v) ω)
    (s' : ℕ → P3Vec q → E → E →L[ℝ] ℝ)
    (hsd : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ P.locSet (P.Δn K x hx) Θ n →
      ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt (P.rGrid (P.Δn K x hx) h n v) (s' n v y) {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ P.locSet (P.Δn K x hx) Θ n →
      ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n v y‖ ≤ C2 * envBar (fun a => Me n a) (fun a => Δe n a) (WithLp.ofLp v) y * mEnv (h n) 1 (WithLp.ofLp y))
    (hball : ∀ A : ℝ, ∃ CA : ℝ, ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ P.locSet (P.Δn K x hx) Θ n →
      ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 A,
        (P.rGrid (P.Δn K x hx) h n v ω ^ 2 + envBar (fun a => Me n a) (fun a => Δe n a) (WithLp.ofLp v) ω ^ 2) ≤ CA)
    (hglob : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ P.locSet (P.Δn K x hx) Θ n →
      c * ‖v‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E), P.rGrid (P.Δn K x hx) h n v ω ^ 2) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n, c * ‖u‖ ^ 2 - C ≤ P.klG K x hx n u := by
  set Δ := P.Δn K x hx with hΔdef
  set U' : ℕ → Set (P3Vec q) := fun n => {v | WithLp.ofLp v ∈ P.locSet Δ Θ n} with hU'
  set Sig' : ∀ n, P3Vec q → Matrix (Fin (K n)) (Fin (K n)) ℝ :=
    fun n v => (P.cov K x Δ).Sig n (WithLp.ofLp v) P.η0 with hSig'
  have hpd : ∀ n v, (Sig' n v).PosDef := fun n v =>
    ((P.cov K x Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE Δ)).Sig_pd n _ _
  have hθ : ∀ n, ∀ v ∈ U' n, p3Loc P.θ0 (Δ n) (WithLp.ofLp v) ∈ P.U := fun n v hv => hΘU hv
  have hF0 : ∀ n, FoldDens (h n) P.f0R := fun n => P.foldDens_f0R (hh n) (hh1 n)
  have hpos0 : ∀ n ω, 0 < foldE (h n) P.f0R ω := fun n => foldE_pos_of_foldDens (hF0 n) fun v => Real.exp_pos _
  have hSig0 : ∀ n, Sig' n 0 = specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator ((fun t => foldE t P.f0R) (h n))) := by
    intro n
    show (P.cov K x Δ).Sig n (WithLp.ofLp 0) P.η0 = _
    rw [WithLp.ofLp_zero, P.Sig_grid_fold K x Δ hh m hxm hF0 n, hxm n]
  have hSigu : ∀ᶠ n in atTop, ∀ v ∈ U' n, Sig' n v = specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (fun ω => (1 + P.rGrid Δ h n v ω) * (fun t => foldE t P.f0R) (h n) ω)) := by
    refine Eventually.of_forall fun n v hv => ?_
    have e1 : Sig' n v = specCov volume (fun j => h n • zE (m n j))
        (fun ω : E => P.fLoc Δ n (WithLp.ofLp v) (WithLp.ofLp ω)) := by
      show specCov volume (x n) _ = _
      rw [hxm n]; rfl
    rw [e1, specCov_grid_fold (hh n) (m n) (P.foldDens_fLoc (hθ n v hv) (hh n) (hh1 n))]
    congr 1
    funext ω
    by_cases hω : ω ∈ (Ch (h n) : Set E)
    · simp only [Set.indicator_of_mem hω, rGrid]
      have := (hpos0 n ω).ne'
      field_simp
      ring
    · simp only [Set.indicator_of_notMem hω]
  have hrange : ∀ᶠ n in atTop, ∀ v ∈ U' n, ∀ ω,
      Real.exp (-P.Kr) ≤ 1 + P.rGrid Δ h n v ω ∧ 1 + P.rGrid Δ h n v ω ≤ Real.exp P.Kr := by
    refine Eventually.of_forall fun n v hv ω => ?_
    have hfd := P.foldDens_fLoc (hθ n v hv) (hh n) (hh1 n)
    have hp := hpos0 n ω
    have e : 1 + P.rGrid Δ h n v ω = foldE (h n) (P.fLoc Δ n (WithLp.ofLp v)) ω / foldE (h n) P.f0R ω := by
      simp only [rGrid]; ring
    rw [e]
    constructor
    · rw [le_div_iff₀ hp]
      have hKK : Real.exp P.Kr * Real.exp (-P.Kr) = 1 := by rw [← Real.exp_add]; simp
      have hw : ∀ w, P.f0R w ≤ Real.exp P.Kr * P.fLoc Δ n (WithLp.ofLp v) w := fun w => by
        have h1 := mul_le_mul_of_nonneg_left (P.fLoc_bounds (hθ n v hv) w).1 (Real.exp_pos P.Kr).le
        calc P.f0R w = Real.exp P.Kr * (Real.exp (-P.Kr) * P.f0R w) := by rw [← mul_assoc, hKK, one_mul]
          _ ≤ _ := h1
      have h2 := foldE_le_of_le hfd (hF0 n) hw ω
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-P.Kr)).le
      calc Real.exp (-P.Kr) * foldE (h n) P.f0R ω ≤ Real.exp (-P.Kr) * (Real.exp P.Kr *
            foldE (h n) (P.fLoc Δ n (WithLp.ofLp v)) ω) := h3
        _ = foldE (h n) (P.fLoc Δ n (WithLp.ofLp v)) ω := by rw [← mul_assoc, mul_comm (Real.exp (-P.Kr)), hKK,
            one_mul]
    · rw [div_le_iff₀ hp]
      exact foldE_le_of_le (hF0 n) hfd (fun w => (P.fLoc_bounds (hθ n v hv) w).2) ω
  have hsm : ∀ᶠ n in atTop, ∀ v ∈ U' n, Measurable (P.rGrid Δ h n v) := by
    refine Eventually.of_forall fun n v hv => ?_
    unfold rGrid foldE
    exact (((measurable_foldSum (P.measurable_fLoc Δ n _) (h n)).comp (PiLp.continuous_ofLp 2 _).measurable).div
      ((measurable_foldSum (Real.measurable_exp.comp ((P.meas _ _).comp (PiLp.continuous_toLp 2 _).measurable))
        (h n)).comp (PiLp.continuous_ofLp 2 _).measurable)).sub_const 1
  have hse : ∀ᶠ n in atTop, ∀ v ∈ U' n, ∀ ω, P.rGrid Δ h n v (-ω) = P.rGrid Δ h n v ω := by
    refine Eventually.of_forall fun n v hv ω => ?_
    simp only [rGrid, foldE_neg_of_even (P.fLoc_even Δ n _), foldE_neg_of_even P.f0R_even]
  have hFe : ∀ t ω, (fun t => foldE t P.f0R) t (-ω) = (fun t => foldE t P.f0R) t ω := fun t ω =>
    foldE_neg_of_even P.f0R_even ω
  obtain ⟨c, C, hc, hev⟩ := klDiv_lower_grid hpd (fun t => foldE t P.f0R) hFG hgr hFe m hm hDm hDb hD0 hDf hcov
    hh htend hSig0 hSigu hΔ hMe0 hMec hA henv (Real.exp_pos _) hC2 hrange hsm hse hsb s' hsd hsdb hball hglob
  refine ⟨c, C, hc, hev.mono fun n hn u hu => ?_⟩
  have h1 := hn (WithLp.toLp 2 u) hu
  have h2 : ‖u‖ ≤ ‖(WithLp.toLp 2 u : P3Vec q)‖ := by
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 u : P3Vec q) i
  have h3 : c * ‖u‖ ^ 2 ≤ c * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hc.le
  have e : Sig' n 0 = (P.cov K x Δ).Sig n 0 P.η0 := by
    show (P.cov K x Δ).Sig n (WithLp.ofLp 0) P.η0 = _; rw [WithLp.ofLp_zero]
  rw [e] at h1
  unfold klG
  exact le_trans (by linarith) h1

end P1ScoreFamily

/-! ### `ass:ident` and `thm:main1`(b) on grids without the named input -/

open GaussianLean.Skeleton.LK Metric

namespace P1ScoreLocal'

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreLocal' q N d)

/-- **`ass:ident` for the model of a retraction extension from a divergence bound** (the uniformity clause is
`H ⊆ H' ∩ B(η₀,R)`). -/
theorem identAss_of_klG (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E}
    (hx : ∀ n, Function.Injective (x n)) {Θ : Set (Fin q → ℝ)} {Dset : Set E}
    {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₂ : ℕ → (Fin q → ℝ) → ℝ}
    {H : Set N} (hHR : H ⊆ P.toLocal.HR R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty)
    (hkl : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (D.extend R hR).locSet ((D.extend R hR).Δn K x hx) Θ n,
      c * ‖u‖ ^ 2 - C ≤ P1ScoreFamily.klG (D.extend R hR) K x hx n u) :
    IdentAss (P1ScoreFamily.model (D.extend R hR) K x hx Θ Dset O trE2
      (P1ScoreFamily.klG (D.extend R hR) K x hx) kl₂) H := by
  obtain ⟨c, C, hc, hev⟩ := hkl
  exact ⟨hHR, hHc, hHv, hη₀, hint, c, C, hc, hev⟩

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

/-- **`cor:verify`(c) on grids: `ass:info`, `ass:ident` and `thm:main1`(b)** (`supp/part1.tex`, Corollary
`cor:verify`(c), "for Assumption `ass:ident`, together with Assumption `ass:global`"). The hypotheses of
`cor_verify_c_main1b` without `hid`; instead: `H` compact convex with `η₀ ∈ H`, nonempty intrinsic interior,
`H ⊆ H' ∩ B(η₀,R)`, and the hypotheses of `lem:pc-K` for the folded truth `F_h = (f₀)_h` (`GridHyp`, `GridGrad`)
and `r_u = (f_{ϑ₀+Δₙu})_h/(f₀)_h - 1` (`rGrid`, the extension `Pe` agrees with `P` on `Θ`): an envelope system,
the envelope and gradient bounds of `r_u`, its local `L²` bound, and `ass:global`,
`∫_{C_h} r_u² ≥ c|u|² - C` on `Uₙ`. `ass:ident` is derived by `klG_ge_grid` (`lem:pc-K`). -/
theorem cor_verify_c_main1b_global (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hN1 : ∀ n, 1 ≤ Nn n) (hNt : Tendsto Nn atTop atTop)
    (hC2 : P.ScoreC2)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0L (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0L a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hHR' : H ⊆ P.toLocal.HR R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty)
    {β Cf c0 CI Cg : ℝ} (hFG : GridHyp (fun t => foldE t (Pe).f0R) β Cf c0 CI)
    (hgr : GridGrad (fun t => foldE t (Pe).f0R) Cg)
    {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Δe : ℕ → Fin q → ℝ}
    (hΔ : ∀ n a, 0 ≤ Δe n a) (hMe0 : ∀ n a ω, 0 ≤ Me n a ω) (hMec : ∀ n a, Continuous (Me n a))
    {A : ℝ} (hA : 0 ≤ A) (henv : ∀ a, GridEnvSys (d := d) h (fun n => Me n a) (fun n => Δe n a) A)
    {C2 : ℝ} (hC2' : 0 ≤ C2)
    (hsb : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n → ∀ ω,
      |(Pe).rGrid ((Pe).Δn Nn x hx) h n v ω| ≤ C2 * envBar (fun a => Me n a) (fun a => Δe n a) (WithLp.ofLp v) ω)
    (s' : ℕ → P3Vec q → E → E →L[ℝ] ℝ)
    (hsd : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivWithinAt ((Pe).rGrid ((Pe).Δn Nn x hx) h n v) (s' n v y) {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖} y)
    (hsdb : ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      ‖s' n v y‖ ≤ C2 * envBar (fun a => Me n a) (fun a => Δe n a) (WithLp.ofLp v) y * mEnv (h n) 1 (WithLp.ofLp y))
    (hball : ∀ A : ℝ, ∃ CA : ℝ, ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 A,
        ((Pe).rGrid ((Pe).Δn Nn x hx) h n v ω ^ 2 +
          envBar (fun a => Me n a) (fun a => Δe n a) (WithLp.ofLp v) ω ^ 2) ≤ CA)
    (hglob : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : P3Vec q, WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      c * ‖v‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E), (Pe).rGrid ((Pe).Δn Nn x hx) h n v ω ^ 2)
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) Nn x hx Θ Dd (P1ScoreFamily.fieldO (Pe) Nn x hx Dd)
      (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx) (P1ScoreFamily.klM' (Pe) Nn x hx)
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro M
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => by
    obtain ⟨ε, hε, hm'⟩ := P1ScoreLocal.retΘ_margin P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hm' θ hθ θ (by simpa using hε)
  have hD0 : volume Dd ≠ 0 := by
    rw [← volume_closure_eq_of_frontier hDf]
    intro h0; rw [h0] at hDd0; simp at hDd0
  have hkl := (Pe).klG_ge_grid Nn x hx (Θ := Θ) hΘW m hm hxm hDm hDd hD0 hDf (fun n k hk => (hgrid n k).1 hk)
    hh hh1 hh0 hFG hgr hΔ hMe0 hMec hA henv hC2' hsb s' hsd hsdb hball hglob
  have hid : IdentAss M H := P.identAss_of_klG Dr hR hx hHR' hHc hHv hη₀ hint hkl
  have hmain := P.cor_verify_c_main1b hR hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hN1 hNt hΘc hΘcv hΘU hΘ
    hC2 hAω hfω hfω' hgω hgω' hh0 hγd hcD hC1 hΓ hW hid hH hHR hηs
  exact ⟨hmain.1, hid, hmain.2⟩

end Main

end P1ScoreLocal'

end MLEJets.Bridge
