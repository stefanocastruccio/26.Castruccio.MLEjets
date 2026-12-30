import MLEJets.Bridge.TrSigmaD_53y
import MLEJets.Christoffel
import GaussianLean.Traces.RestrictedNormTruncation
import GaussianLean.Traces.GramChristoffel

/-!
# `lem:tr-sigma`, faithful paper form

Paper: `supp/tool_trace.tex`, Sections `sec:tr-rep`, `sec:christoffel` (definitions) and Lemma `lem:tr-sigma`.

**The objects.** `n` observations at `t₁,…,tₙ ∈ ℝ^d`, noise standard deviation `s = σ_ε ≥ 0` (`s = 0`: no noise), true
density `f₀`. `V = span{v_k}`, `v_k = (e^{i⟨t_k,·⟩}, σ_ε e_k)` in `L²(f₀) ⊕ ℂⁿ`: its elements are
`w_c = (w₁, w₂) = (∑_k c_k e^{i⟨t_k,·⟩}, σ_ε c)`, `c ∈ ℂⁿ`, so all suprema over `V` are suprema over `c`.

* `vNormSq_55e f₀ s t c = ‖w_c‖² = ∫|w₁|²f₀ + ‖w₂‖²`;
* `gNormSq_55e f₀ s t g c₀ c = ‖G w_c‖² = ∫g²|w₁|²f₀ + c₀²‖w₂‖²` for `G = g ⊕ c₀I`;
* `sigmaG_55e f₀ s t g c₀ = σ(G) = sup{‖Gw‖ : w ∈ V, ‖w‖ = 1}`;
* `christK_55e f₀ s t ω = k(ω) = sup{|w₁(ω)|² : w ∈ V, ‖w‖ ≤ 1}` (the Christoffel function);
* `varkappa_55e f₀ s t = ϰ = sup k`; `varkappa_eq_unit_55e`: `ϰ = sup{|w₁(ω)|² : w ∈ V, ‖w‖ = 1, ω}`, the other form
  in the paper;
* `muT_55e f₀ s t = μ`, `dμ = k f₀ dω` (the spectral measure);
* `lamMin_55e S = min{c*Sc : |c| = 1}` (the smallest eigenvalue of a real symmetric `S`), used for `Σ₀ = specCov volume t f₀`,
  `(Σ₀)_{kl} = ∫ f₀ cos⟨ω, t_k - t_l⟩ = ∫ f₀ e^{i⟨t_k-t_l,ω⟩}` (`f₀` even).

All values are in `[0,∞]`; no finiteness is presupposed.

**`lem_tr_sigma_paper_55e`** states (a)-(d) for these objects:
(a) both claims; (b) for every `C₃` one `C₂`, depending only on `C₁, C₃, C₄, δ` and the constants `C_f, β₀, d` of `f₀`
(chosen before `κ`, `n`, the design, `f₀`, `g`), with `ϰ∫_{|ω|>n^{C₂}}g²f₀ ≤ n^{-C₃}` AND `∫_{|ω|>n^{C₂}}g²dμ ≤ n^{-C₃}`
(T-2), and `σ(g ⊕ 0) ≤ C(log n)^k` for every REAL `k ≥ 0` (T-1), `C` independent of `n`, the design, `f₀`, `g`;
(c) `ϰ ≤ n/σ_ε²`; (d) `λ_min(Σ₀) ≥ cϱ^{2β₀-d}`, `ϰ ≤ nλ_min(Σ₀)⁻¹ ≤ Cnϱ^{d-2β₀}`, and `λ_min(Σ₀) ≥ n^{-C}`, `ϰ ≤ n^{C₁}` if
`ϱ ≥ n^{-C₀}` (`n ≥ 2`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.TrSigmaR55e

open MeasureTheory Filter Set GaussianLean MLEJets.Wendland GaussianLean.R1
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `‖w_c‖² = ∫|w₁|²f₀ + σ_ε²|c|²`. -/
def vNormSq_55e (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin n → ℂ) : ℝ≥0∞ :=
  (∫⁻ ω, ENNReal.ofReal (‖trig t c ω‖ ^ 2 * f₀ ω)) + ENNReal.ofReal (s ^ 2 * ∑ k, ‖c k‖ ^ 2)

/-- `‖G w_c‖² = ∫g²|w₁|²f₀ + c₀²σ_ε²|c|²`, `G = g ⊕ c₀I`. -/
def gNormSq_55e (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c₀ : ℝ) (c : Fin n → ℂ) : ℝ≥0∞ :=
  (∫⁻ ω, ENNReal.ofReal (g ω ^ 2 * ‖trig t c ω‖ ^ 2 * f₀ ω)) + ENNReal.ofReal (c₀ ^ 2 * (s ^ 2 * ∑ k, ‖c k‖ ^ 2))

/-- **The restricted norm** `σ(G) = sup{‖Gw‖ : w ∈ V, ‖w‖ = 1}`, `G = g ⊕ c₀I`. -/
def sigmaG_55e (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c₀ : ℝ) : ℝ≥0∞ :=
  ⨆ (c : Fin n → ℂ) (_ : vNormSq_55e f₀ s t c = 1), gNormSq_55e f₀ s t g c₀ c ^ (1 / 2 : ℝ)

/-- **The Christoffel function** `k(ω) = sup{|w₁(ω)|² : w ∈ V, ‖w‖ ≤ 1}`. -/
def christK_55e (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (c : Fin n → ℂ) (_ : vNormSq_55e f₀ s t c ≤ 1), ENNReal.ofReal (‖trig t c ω‖ ^ 2)

/-- `ϰ = sup k`. -/
def varkappa_55e (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ ω, christK_55e f₀ s t ω

/-- **The spectral measure of the design**, `dμ = k f₀ dω`. -/
def muT_55e (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)).withDensity (christK_55e f₀ s t)

/-- The smallest eigenvalue of a real symmetric matrix, as the minimum of `c*Sc` on the unit sphere of `ℂⁿ`. -/
def lamMin_55e {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf ((fun c => quadC (S.map ((↑) : ℝ → ℂ)) c) '' {c : Fin n → ℂ | ∑ k, ‖c k‖ ^ 2 = 1})

section Basic

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

lemma continuous_trig_55e (c : Fin n → ℂ) : Continuous (trig t c) := by unfold trig; fun_prop

lemma measurable_christK_55e : Measurable (christK_55e f₀ s t) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun c => lowerSemicontinuous_iSup fun _ => ?_
  exact (ENNReal.continuous_ofReal.comp ((continuous_trig_55e c).norm.pow 2)).lowerSemicontinuous

lemma christK_le_55e (ω : EuclideanSpace ℝ (Fin d)) : christK_55e f₀ s t ω ≤ varkappa_55e f₀ s t :=
  le_iSup (christK_55e f₀ s t) ω

lemma sq_le_varkappa_55e {c : Fin n → ℂ} (hc : vNormSq_55e f₀ s t c ≤ 1) (ω : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (‖trig t c ω‖ ^ 2) ≤ varkappa_55e f₀ s t :=
  (le_iSup₂ (f := fun (c : Fin n → ℂ) (_ : vNormSq_55e f₀ s t c ≤ 1) => ENNReal.ofReal (‖trig t c ω‖ ^ 2)) c hc).trans
    (christK_le_55e ω)

/-- Integrals against `f₀ dω`. -/
lemma lintegral_f0_55e (hfm : Measurable f₀) (hf0 : ∀ ω, 0 ≤ f₀ ω) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : Measurable h) (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    ∫⁻ ω in S, ENNReal.ofReal (h ω) ∂(volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)) =
      ∫⁻ ω in S, ENNReal.ofReal (h ω * f₀ ω) := by
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume (by fun_prop) (by fun_prop) hS]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hf0 ω), mul_comm]

lemma lintegral_f0_univ_55e (hfm : Measurable f₀) (hf0 : ∀ ω, 0 ≤ f₀ ω) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal (h ω) ∂(volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)) =
      ∫⁻ ω, ENNReal.ofReal (h ω * f₀ ω) := by
  simpa using lintegral_f0_55e hfm hf0 hh univ MeasurableSet.univ

/-- **(a), first claim**: `σ(G)² ≤ sup_{|ω|≤A}g² + c₀² + ϰ∫_{|ω|>A}g²f₀`. -/
theorem sigma_sq_le_55e (hfm : Measurable f₀) (hf0 : ∀ ω, 0 ≤ f₀ ω) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) (c₀ A : ℝ) :
    sigmaG_55e f₀ s t g c₀ ^ 2 ≤ (⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ A), ENNReal.ofReal (g ω ^ 2)) +
      ENNReal.ofReal (c₀ ^ 2) + varkappa_55e f₀ s t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₀ ω) := by
  set B := (⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ A), ENNReal.ofReal (g ω ^ 2)) +
      ENNReal.ofReal (c₀ ^ 2) + varkappa_55e f₀ s t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₀ ω)
  have key : ∀ c : Fin n → ℂ, vNormSq_55e f₀ s t c = 1 → gNormSq_55e f₀ s t g c₀ c ≤ B := by
    intro c hc
    set ν := volume.withDensity fun ω : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (f₀ ω)
    have htm : Measurable (trig t c) := (continuous_trig_55e c).measurable
    have hS : MeasurableSet {ω : EuclideanSpace ℝ (Fin d) | ‖ω‖ ≤ A} := measurableSet_le measurable_norm measurable_const
    have h := restricted_norm_le ν {ω | ‖ω‖ ≤ A} hS (fun ω => ENNReal.ofReal (g ω ^ 2))
      (fun ω => ENNReal.ofReal (‖trig t c ω‖ ^ 2)) (by fun_prop) (by fun_prop)
      (⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ A), ENNReal.ofReal (g ω ^ 2)) (varkappa_55e f₀ s t)
      (ENNReal.ofReal (c₀ ^ 2)) (ENNReal.ofReal (s ^ 2 * ∑ k, ‖c k‖ ^ 2))
      (fun ω hω => le_iSup₂ (f := fun (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ A) => ENNReal.ofReal (g ω ^ 2)) ω hω)
      (fun ω => sq_le_varkappa_55e hc.le ω)
      (by rw [lintegral_f0_univ_55e hfm hf0 (by fun_prop)]; exact hc.le)
    have e1 : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) * ENNReal.ofReal (‖trig t c ω‖ ^ 2) ∂ν =
        ∫⁻ ω, ENNReal.ofReal (g ω ^ 2 * ‖trig t c ω‖ ^ 2 * f₀ ω) := by
      rw [← lintegral_f0_univ_55e hfm hf0 (by fun_prop)]
      exact lintegral_congr fun ω => (ENNReal.ofReal_mul (sq_nonneg _)).symm
    have e2 : {ω : EuclideanSpace ℝ (Fin d) | ‖ω‖ ≤ A}ᶜ = {ω | A < ‖ω‖} := by ext ω; simp
    rw [e1, ← ENNReal.ofReal_mul (sq_nonneg _), lintegral_f0_55e hfm hf0 (by fun_prop) _ hS.compl, e2] at h
    exact h
  have hle : sigmaG_55e f₀ s t g c₀ ≤ B ^ (1 / 2 : ℝ) :=
    iSup₂_le fun c hc => ENNReal.rpow_le_rpow (key c hc) (by norm_num)
  calc sigmaG_55e f₀ s t g c₀ ^ 2 ≤ (B ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = B := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **(a), second claim**: `∫_{|ω|>A}g²dμ ≤ ϰ∫_{|ω|>A}g²f₀`. -/
theorem mu_tail_le_55e (hfm : Measurable f₀) (hf0 : ∀ ω, 0 ≤ f₀ ω) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) (A : ℝ) :
    ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ s t) ≤
      varkappa_55e f₀ s t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₀ ω) := by
  have hS : MeasurableSet {ω : EuclideanSpace ℝ (Fin d) | A < ‖ω‖} := measurableSet_lt measurable_const measurable_norm
  have h := tr_sigma_a_measure (volume.withDensity fun ω : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (f₀ ω))
    (christK_55e f₀ s t) (fun ω => ENNReal.ofReal (g ω ^ 2)) measurable_christK_55e (by fun_prop) (varkappa_55e f₀ s t)
    christK_le_55e _ hS
  rwa [lintegral_f0_55e hfm hf0 (by fun_prop) _ hS] at h

lemma trig_smul_55e (a : ℂ) (c : Fin n → ℂ) (ω : EuclideanSpace ℝ (Fin d)) :
    trig t (fun k => a * c k) ω = a * trig t c ω := by
  unfold trig; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

/-- `‖a w‖² = |a|²‖w‖²`. -/
lemma vNormSq_smul_55e (hfm : Measurable f₀) (a : ℂ) (c : Fin n → ℂ) :
    vNormSq_55e f₀ s t (fun k => a * c k) = ENNReal.ofReal (‖a‖ ^ 2) * vNormSq_55e f₀ s t c := by
  have htm : Measurable (trig t c) := (continuous_trig_55e c).measurable
  unfold vNormSq_55e
  rw [mul_add, ← lintegral_const_mul _ (by fun_prop), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  · refine lintegral_congr fun ω => ?_
    rw [trig_smul_55e, norm_mul, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  · congr 1
    simp only [norm_mul, mul_pow, ← Finset.mul_sum]; ring

/-- **`ϰ = sup{|w₁(ω)|² : w ∈ V, ‖w‖ = 1, ω ∈ ℝ^d}`** (`f₀ > 0`): the two forms of `ϰ` in the paper agree. -/
theorem varkappa_eq_unit_55e (hfm : Measurable f₀) (hpos : ∀ ω, 0 < f₀ ω) :
    varkappa_55e f₀ s t = ⨆ (ω : EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) (_ : vNormSq_55e f₀ s t c = 1),
      ENNReal.ofReal (‖trig t c ω‖ ^ 2) := by
  refine le_antisymm (iSup_le fun ω => iSup₂_le fun c hc => ?_)
    (iSup_le fun ω => iSup₂_le fun c hc => sq_le_varkappa_55e hc.le ω)
  have htm : Measurable (trig t c) := (continuous_trig_55e c).measurable
  rcases eq_or_ne (vNormSq_55e f₀ s t c) 0 with h0 | h0
  · -- `‖w‖ = 0` gives `w₁ = 0`
    have h1 : ∫⁻ ω, ENNReal.ofReal (‖trig t c ω‖ ^ 2 * f₀ ω) = 0 := (add_eq_zero.1 h0).1
    rw [lintegral_eq_zero_iff (by fun_prop)] at h1
    have h2 : trig t c =ᵐ[volume] fun _ => 0 := by
      filter_upwards [h1] with ω hω
      have h3 : ‖trig t c ω‖ ^ 2 * f₀ ω ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
      have h4 : ‖trig t c ω‖ ^ 2 ≤ 0 := by
        by_contra hcon
        exact absurd h3 (not_le.2 (mul_pos (not_le.1 hcon) (hpos ω)))
      have h5 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))
      exact norm_eq_zero.1 h5
    have h6 := (continuous_trig_55e c).ae_eq_iff_eq volume continuous_const |>.1 h2
    rw [h6]; simp
  · have hfin : vNormSq_55e f₀ s t c ≠ ∞ := (hc.trans_lt ENNReal.one_lt_top).ne
    set r := (vNormSq_55e f₀ s t c).toReal with hr
    have hr0 : 0 < r := ENNReal.toReal_pos h0 hfin
    have hr1 : r ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hc; simpa using this
    set a : ℂ := ((1 / √r : ℝ) : ℂ)
    have ha : ‖a‖ ^ 2 = 1 / r := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hr0.le, one_pow]
    have hunit : vNormSq_55e f₀ s t (fun k => a * c k) = 1 := by
      rw [vNormSq_smul_55e hfm, ha, ← ENNReal.ofReal_toReal hfin, ← hr, ← ENNReal.ofReal_mul (by positivity),
        one_div_mul_cancel hr0.ne', ENNReal.ofReal_one]
    refine le_trans ?_ (le_iSup₂_of_le (f := fun (ω : EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) =>
      ⨆ (_ : vNormSq_55e f₀ s t c = 1), ENNReal.ofReal (‖trig t c ω‖ ^ 2)) ω (fun k => a * c k)
      (le_iSup_of_le hunit le_rfl))
    refine ENNReal.ofReal_le_ofReal ?_
    rw [trig_smul_55e, norm_mul, mul_pow, ha]
    have : 1 ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    nlinarith [sq_nonneg ‖trig t c ω‖]

/-- `|w₁(ω)|² ≤ n|c|²`. -/
lemma norm_trig_sq_le_55e (c : Fin n → ℂ) (ω : EuclideanSpace ℝ (Fin d)) :
    ‖trig t c ω‖ ^ 2 ≤ n * ∑ k, ‖c k‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_trig_le t c ω) 2).trans ?_
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun j => ‖c j‖)
  simpa using this

/-- If `λ|c|² ≤ 1` for all `c` with `‖w_c‖ ≤ 1` (`λ > 0`), then `ϰ ≤ n/λ`. -/
lemma varkappa_le_55e {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ c : Fin n → ℂ, vNormSq_55e f₀ s t c ≤ 1 → lam * ∑ k, ‖c k‖ ^ 2 ≤ 1) :
    varkappa_55e f₀ s t ≤ ENNReal.ofReal (n / lam) := by
  refine iSup_le fun ω => iSup₂_le fun c hc => ENNReal.ofReal_le_ofReal ((norm_trig_sq_le_55e c ω).trans ?_)
  have h1 : ∑ k, ‖c k‖ ^ 2 ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith [h c hc]
  calc (n : ℝ) * ∑ k, ‖c k‖ ^ 2 ≤ n * (1 / lam) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = n / lam := by ring

/-- **(c)**: with measurement error, `ϰ ≤ n/σ_ε²`. -/
theorem varkappa_le_noise_55e (hs : 0 < s) : varkappa_55e f₀ s t ≤ ENNReal.ofReal (n / s ^ 2) := by
  refine varkappa_le_55e (by positivity) fun c hc => ?_
  have h1 : ENNReal.ofReal (s ^ 2 * ∑ k, ‖c k‖ ^ 2) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact le_add_self.trans hc
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h1

end Basic

/-! ### `Σ₀` and its smallest eigenvalue -/

/-- **`c*Σ₀c = ∫f₀|∑_k c_k e^{i⟨t_k,ω⟩}|²`** (`f₀` even, integrable), up to conjugation of `c`. -/
lemma quadC_specCov_55e {n : ℕ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hI : Integrable f₀) (hfe : ∀ ω, f₀ (-ω) = f₀ ω)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) :
    quadC ((specCov volume t f₀).map ((↑) : ℝ → ℂ)) c = ∫ ω, f₀ ω * ‖trig t c ω‖ ^ 2 := by
  have h := integral_norm_sq_trig hI hfe c t
  have e : ∀ ω, ∑ j, c j * Christoffel.wave (t j) ω = trig t c ω := fun ω => by
    unfold trig Christoffel.wave
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm Complex.I]
  simp_rw [e] at h
  rw [h]
  unfold quadC
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hsym : specCov volume t f₀ k j = specCov volume t f₀ j k :=
    congrFun (congrFun (specCov_symm (μ := volume) t f₀) j) k
  rw [hsym]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- `λ_min(S)|c|² ≤ c*Sc`, when the quadratic form of `S` is bounded below on the unit sphere. -/
lemma lamMin_mul_le_55e {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (hb : ∀ c : Fin n → ℂ, b * ∑ k, ‖c k‖ ^ 2 ≤ quadC (S.map ((↑) : ℝ → ℂ)) c) (hb0 : 0 ≤ b) (c : Fin n → ℂ) :
    lamMin_55e S * ∑ k, ‖c k‖ ^ 2 ≤ quadC (S.map ((↑) : ℝ → ℂ)) c := by
  set r := ∑ k, ‖c k‖ ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact le_trans (by have : 0 ≤ b * r := mul_nonneg hb0 hr; exact this) (hb c)
  have hbdd : BddBelow ((fun c => quadC (S.map ((↑) : ℝ → ℂ)) c) '' {c : Fin n → ℂ | ∑ k, ‖c k‖ ^ 2 = 1}) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have := hb c
    rwa [show ∑ k, ‖c k‖ ^ 2 = 1 from hc, mul_one] at this
  set a : ℂ := ((1 / √r : ℝ) : ℂ)
  have ha : ‖a‖ ^ 2 = 1 / r := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hr, one_pow]
  have hunit : ∑ k, ‖a * c k‖ ^ 2 = 1 := by
    simp only [norm_mul, mul_pow, ← Finset.mul_sum]
    rw [ha]; exact one_div_mul_cancel h0.ne'
  have hq : quadC (S.map ((↑) : ℝ → ℂ)) (fun k => a * c k) = 1 / r * quadC (S.map ((↑) : ℝ → ℂ)) c := by
    have e : (fun k => a * c k) = a • c := rfl
    rw [e]
    unfold quadC
    rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha, Complex.re_ofReal_mul]
  have hle : lamMin_55e S ≤ 1 / r * quadC (S.map ((↑) : ℝ → ℂ)) c := by
    rw [← hq]; exact csInf_le hbdd ⟨_, hunit, rfl⟩
  calc lamMin_55e S * r ≤ 1 / r * quadC (S.map ((↑) : ℝ → ℂ)) c * r := mul_le_mul_of_nonneg_right hle hr
    _ = quadC (S.map ((↑) : ℝ → ℂ)) c := by field_simp

/-- A lower bound of the quadratic form is a lower bound of `λ_min` (`n ≥ 1`). -/
lemma le_lamMin_55e {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (hb : ∀ c : Fin n → ℂ, b * ∑ k, ‖c k‖ ^ 2 ≤ quadC (S.map ((↑) : ℝ → ℂ)) c) : b ≤ lamMin_55e S := by
  refine le_csInf ⟨_, Pi.single ⟨0, hn⟩ 1, ?_, rfl⟩ ?_
  · show ∑ k, ‖(Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ) : Fin n → ℂ) k‖ ^ 2 = 1
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun k _ hk => by simp [hk]) (by simp)]
    simp
  · rintro _ ⟨c, hc, rfl⟩
    have := hb c
    rwa [show ∑ k, ‖c k‖ ^ 2 = 1 from hc, mul_one] at this

/-! ### (b) truncation -/

/-- **(b), first two claims**: one `C₂` from `C₁, C₃, C₄, δ` and the constants of `f₀`. -/
theorem truncation_55e {β₀ δ : ℝ} (hδ : 0 < δ) (Cf C₁ C₃ C₄ : ℝ) :
    ∃ C₂ : ℝ, ∀ (κ : ℝ), δ ≤ 2 * β₀ - d - 2 * κ → ∀ (n : ℕ), 2 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℝ)
      (f₀ g : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f₀ → Measurable g → (∀ ω, 0 ≤ f₀ ω) →
      (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) → varkappa_55e f₀ s t ≤ ENNReal.ofReal ((n : ℝ) ^ C₁) →
      (∀ ω, |g ω| ≤ (n : ℝ) ^ C₄ * (1 + ‖ω‖) ^ κ) →
        varkappa_55e f₀ s t * ∫⁻ ω in {ω | (n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₀ ω) ≤
          ENNReal.ofReal ((n : ℝ) ^ (-C₃)) ∧
        ∫⁻ ω in {ω | (n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ s t) ≤
          ENNReal.ofReal ((n : ℝ) ^ (-C₃)) := by
  refine ⟨truncC2 (max C₁ 0) (max C₃ 0) (max C₄ 0) δ (1 ^ 2 * Cf * tailConst (volume : Measure (EuclideanSpace ℝ (Fin d))) δ),
    fun κ hκ n hn t s f₀ g hfm hgm hf0 hf hvk hg => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hCf : 0 ≤ Cf := by
    have := (hf0 0).trans (hf 0); simpa using this
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  have h := tr_sigma_truncation (volume : Measure (EuclideanSpace ℝ (Fin d))) (β := β₀) (κ := κ) (B := 1) (Cf := Cf)
    (C₁ := max C₁ 0) (C₃ := max C₃ 0) (C₄ := max C₄ 0) (ϰ := (n : ℝ) ^ max C₁ 0) hδ (by rw [hfr]; linarith)
    zero_le_one hCf (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hn' (by positivity) le_rfl f₀ g hf0 hf
    (fun ω => (hg ω).trans (by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)) (by positivity)))
  have h1 : varkappa_55e f₀ s t ≤ ENNReal.ofReal ((n : ℝ) ^ max C₁ 0) :=
    hvk.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)))
  have h2 : ENNReal.ofReal ((n : ℝ) ^ (-max C₃ 0)) ≤ ENNReal.ofReal ((n : ℝ) ^ (-C₃)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_left _ _)))
  have h3 := ((mul_le_mul_left h1 _).trans h).trans h2
  exact ⟨h3, (mu_tail_le_55e hfm hf0 hgm _).trans h3⟩

/-- **(b), last claim, real `k ≥ 0`**: `σ(g ⊕ 0) ≤ C(log n)^k`. -/
theorem sigma_log_55e {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (Cf C₁ B : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℝ)
      (f₀ g : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f₀ → Measurable g → (∀ ω, 0 ≤ f₀ ω) →
      (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) → varkappa_55e f₀ s t ≤ ENNReal.ofReal ((n : ℝ) ^ C₁) →
      (∀ ω, |g ω| ≤ B * (1 + Real.log (1 + ‖ω‖)) ^ k) →
        sigmaG_55e f₀ s t g 0 ≤ ENNReal.ofReal (C * Real.log n ^ k) := by
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  set δ := (2 * β₀ - d) / 2
  set κ := (2 * β₀ - d) / 4
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hκ : 0 < κ := by simp only [κ]; linarith
  set m := ⌈k⌉₊
  set ε := κ / (m + 1)
  have hε : 0 < ε := by positivity
  set Bg := |B| * (1 + 1 / ε) ^ m
  have hBg : 0 ≤ Bg := by positivity
  set C₂ := truncC2 (max C₁ 0) 0 0 δ (Bg ^ 2 * |Cf| * tailConst (volume : Measure (EuclideanSpace ℝ (Fin d))) δ) with hC₂
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂]; unfold truncC2
    have h1 := le_max_left (0 : ℝ) (Real.log (Bg ^ 2 * |Cf| *
      tailConst (volume : Measure (EuclideanSpace ℝ (Fin d))) δ) / Real.log 2)
    have h2 : 0 ≤ max C₁ 0 := le_max_right _ _
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' := (1 + Real.log 2) / Real.log 2 + C₂
  have hc'0 : 0 < c' := by positivity
  refine ⟨|B| * c' ^ k + (1 / Real.log 2) ^ k, by positivity, fun n hn t s f₀ g hfm hgm hf0 hf hvk hg => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hl0 : ∀ ω : EuclideanSpace ℝ (Fin d), 1 ≤ 1 + Real.log (1 + ‖ω‖) := fun ω => by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
  have hg' : ∀ ω, |g ω| ≤ |B| * (1 + Real.log (1 + ‖ω‖)) ^ k := fun ω =>
    (hg ω).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.rpow_nonneg (by linarith [hl0 ω]) _))
  -- `g` grows at most like `(1+|ω|)^κ`
  have hgκ : ∀ ω, |g ω| ≤ Bg * (n : ℝ) ^ (0 : ℝ) * (1 + ‖ω‖) ^ κ := by
    intro ω
    rw [Real.rpow_zero, mul_one]
    have hp : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    calc |g ω| ≤ |B| * (1 + Real.log (1 + ‖ω‖)) ^ k := hg' ω
      _ ≤ |B| * (1 + Real.log (1 + ‖ω‖)) ^ m := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (hl0 ω) (Nat.le_ceil k)
      _ ≤ |B| * ((1 + 1 / ε) ^ m * (1 + ‖ω‖) ^ ((m : ℝ) * ε)) := by
          gcongr; exact one_add_log_pow_le (norm_nonneg ω) hε m
      _ ≤ |B| * ((1 + 1 / ε) ^ m * (1 + ‖ω‖) ^ κ) := by
          gcongr
          simp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      _ = Bg * (1 + ‖ω‖) ^ κ := by ring
  have htr := tr_sigma_truncation (volume : Measure (EuclideanSpace ℝ (Fin d))) (β := β₀) (κ := κ) (C₁ := max C₁ 0)
    (ϰ := (n : ℝ) ^ max C₁ 0) hδ (by rw [hfr]; simp only [κ, δ]; linarith) hBg (abs_nonneg Cf) (le_max_right _ _) le_rfl le_rfl
    hn' (by positivity) le_rfl f₀ g hf0
    (fun ω => (hf ω).trans (mul_le_mul_of_nonneg_right (le_abs_self Cf) (by positivity))) hgκ
  rw [← hC₂, neg_zero, Real.rpow_zero] at htr
  have h1 : varkappa_55e f₀ s t ≤ ENNReal.ofReal ((n : ℝ) ^ max C₁ 0) :=
    hvk.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)))
  replace htr := (mul_le_mul_left h1 _).trans htr
  set A := (n : ℝ) ^ C₂
  have hA1 : 1 ≤ A := Real.one_le_rpow hn1 hC₂0
  set L := Real.log n
  have hlogn : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hn'
  have hL0 : 0 < L := hlog2.trans_le hlogn
  have hM : 1 + Real.log (1 + A) ≤ c' * L := by
    have h1 : 1 + A ≤ 2 * A := by linarith
    have h2 : Real.log (1 + A) ≤ Real.log 2 + C₂ * L := by
      calc Real.log (1 + A) ≤ Real.log (2 * A) := Real.log_le_log (by linarith) h1
        _ = Real.log 2 + C₂ * L := by rw [Real.log_mul (by norm_num) (by linarith), Real.log_rpow hn0]
    have h3 : 1 + Real.log 2 ≤ (1 + Real.log 2) / Real.log 2 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      have : 0 ≤ 1 + Real.log 2 := by linarith
      nlinarith
    simp only [c']; nlinarith
  set X := |B| * (c' * L) ^ k
  have hX0 : 0 ≤ X := by positivity
  set Y := (1 / Real.log 2 * L) ^ k
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2, one_mul]; exact hlogn) hk
  have hsup : (⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ A), ENNReal.ofReal (g ω ^ 2)) ≤ ENNReal.ofReal (X ^ 2) := by
    refine iSup₂_le fun ω hω => ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (g ω)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((hg' ω).trans ?_) 2
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hl0 ω]) (le_trans ?_ hM) hk) (abs_nonneg _)
    gcongr
  have hmain := sigma_sq_le_55e (s := s) (t := t) hfm hf0 hgm 0 A
  have hsq : sigmaG_55e f₀ s t g 0 ^ 2 ≤ ENNReal.ofReal ((|B| * c' ^ k + (1 / Real.log 2) ^ k) * L ^ k) ^ 2 := by
    refine hmain.trans ?_
    refine (add_le_add (add_le_add hsup le_rfl) htr).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) zero_le_one,
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (|B| * c' ^ k + (1 / Real.log 2) ^ k) * L ^ k = X + Y := by
      simp only [X, Y]
      rw [Real.mul_rpow hc'0.le hL0.le, Real.mul_rpow (by positivity) hL0.le]; ring
    rw [e]; nlinarith
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq

/-! ### (d) separated points -/

/-- `ϰ ≤ nλ_min(Σ₀)⁻¹` without noise, when `Σ₀` is coercive. -/
theorem varkappa_le_lamMin_55e {n : ℕ} (hn : 1 ≤ n) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hI : Integrable f₀)
    (hf0 : ∀ ω, 0 ≤ f₀ ω) (hfe : ∀ ω, f₀ (-ω) = f₀ ω) (t : Fin n → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ c : Fin n → ℂ, b * ∑ k, ‖c k‖ ^ 2 ≤ ∫ ω, f₀ ω * ‖trig t c ω‖ ^ 2) :
    b ≤ lamMin_55e (specCov volume t f₀) ∧
      varkappa_55e f₀ 0 t ≤ ENNReal.ofReal (n / lamMin_55e (specCov volume t f₀)) := by
  have hb' : ∀ c : Fin n → ℂ, b * ∑ k, ‖c k‖ ^ 2 ≤ quadC ((specCov volume t f₀).map ((↑) : ℝ → ℂ)) c := fun c => by
    rw [quadC_specCov_55e hI hfe]; exact hb c
  have h1 := le_lamMin_55e hn hb'
  refine ⟨h1, varkappa_le_55e (hb0.trans_le h1) fun c hc => ?_⟩
  refine (lamMin_mul_le_55e hb' hb0.le c).trans ?_
  rw [quadC_specCov_55e hI hfe]
  have h2 : ∫⁻ ω, ENNReal.ofReal (‖trig t c ω‖ ^ 2 * f₀ ω) ≤ 1 := le_trans le_self_add hc
  have h3 : ENNReal.ofReal (∫ ω, f₀ ω * ‖trig t c ω‖ ^ 2) ≤ ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_mul_norm_trig_sq t c hI)
      (Eventually.of_forall fun ω => mul_nonneg (hf0 ω) (sq_nonneg _)), ENNReal.ofReal_one]
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
    rw [mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h3

/-- **(d)**; see the module docstring. -/
theorem separated_55e [Nontrivial (EuclideanSpace ℝ (Fin d))] {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {c0 : ℝ} (hc0 : 0 < c0) (Cf : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f₀ → (∀ ω, f₀ (-ω) = f₀ ω) →
        (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω) → (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
        ∀ (n : ℕ), 1 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (ϱ : ℝ), 0 < ϱ → ϱ ≤ 1 →
          (∀ j k, j ≠ k → ϱ ≤ dist (t j) (t k)) →
          c * ϱ ^ (2 * β₀ - d) ≤ lamMin_55e (specCov volume t f₀) ∧
          varkappa_55e f₀ 0 t ≤ ENNReal.ofReal (n * (lamMin_55e (specCov volume t f₀))⁻¹) ∧
          n * (lamMin_55e (specCov volume t f₀))⁻¹ ≤ C * n * ϱ ^ ((d : ℝ) - 2 * β₀)) ∧
      (∀ C₀ : ℝ, ∃ C' C₁ : ℝ, ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f₀ → (∀ ω, f₀ (-ω) = f₀ ω) →
        (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω) → (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
        ∀ (n : ℕ), 2 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (ϱ : ℝ), 0 < ϱ → ϱ ≤ 1 →
          (∀ j k, j ≠ k → ϱ ≤ dist (t j) (t k)) → (n : ℝ) ^ (-C₀) ≤ ϱ →
          (n : ℝ) ^ (-C') ≤ lamMin_55e (specCov volume t f₀) ∧
          varkappa_55e f₀ 0 t ≤ ENNReal.ofReal ((n : ℝ) ^ C₁)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs : 0 < 2 * β₀ - d := by linarith
  obtain ⟨cW, hcW, hW⟩ := wendland_gauss (d := d) (β := β₀) (by linarith)
  set c := cW * c0
  have hc : 0 < c := mul_pos hcW hc0
  have main : ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f₀ → (∀ ω, f₀ (-ω) = f₀ ω) →
        (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω) → (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
        ∀ (n : ℕ), 1 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (ϱ : ℝ), 0 < ϱ → ϱ ≤ 1 →
          (∀ j k, j ≠ k → ϱ ≤ dist (t j) (t k)) →
          c * ϱ ^ (2 * β₀ - d) ≤ lamMin_55e (specCov volume t f₀) ∧
          varkappa_55e f₀ 0 t ≤ ENNReal.ofReal (n * (lamMin_55e (specCov volume t f₀))⁻¹) := by
    intro f₀ hfm hfe hlo hup n hn t ϱ hϱ hϱ1 hsep
    have hf0 : ∀ ω, 0 ≤ f₀ ω := fun ω => le_trans (by positivity) (hlo ω)
    have hI := MLEJets.TrSigmaR53y.integrable_of_powBound_53y hβ hfm hf0 hup
    have h := varkappa_le_lamMin_55e hn hI hf0 hfe t (b := c * ϱ ^ (2 * β₀ - d)) (by positivity)
      (fun a => hW f₀ hI c0 hc0.le hlo ϱ hϱ hϱ1 n t hsep a)
    rwa [div_eq_mul_inv] at h
  refine ⟨c, c⁻¹, hc, inv_pos.2 hc, fun f₀ hfm hfe hlo hup n hn t ϱ hϱ hϱ1 hsep => ?_, fun C₀ => ?_⟩
  · obtain ⟨h1, h2⟩ := main f₀ hfm hfe hlo hup n hn t ϱ hϱ hϱ1 hsep
    refine ⟨h1, h2, ?_⟩
    have h3 : (lamMin_55e (specCov volume t f₀))⁻¹ ≤ (c * ϱ ^ (2 * β₀ - d))⁻¹ := inv_anti₀ (by positivity) h1
    calc (n : ℝ) * (lamMin_55e (specCov volume t f₀))⁻¹ ≤ n * (c * ϱ ^ (2 * β₀ - d))⁻¹ :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = c⁻¹ * n * ϱ ^ ((d : ℝ) - 2 * β₀) := by
          rw [show (d : ℝ) - 2 * β₀ = -(2 * β₀ - d) by ring, Real.rpow_neg hϱ.le, mul_inv]; ring
  · -- absorb the constant: `c⁻¹ n^{-m} ≤ 1`
    set m := max 0 (Real.log c⁻¹ / Real.log 2)
    set C' := C₀ * (2 * β₀ - d) + m
    refine ⟨C', 1 + C', fun f₀ hfm hfe hlo hup n hn t ϱ hϱ hϱ1 hsep hϱn => ?_⟩
    obtain ⟨h1, h2⟩ := main f₀ hfm hfe hlo hup n (by omega) t ϱ hϱ hϱ1 hsep
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h3 : (n : ℝ) ^ (-m) ≤ c := by
      have := mul_rpow_neg_max_le_one (inv_pos.2 hc).le hn'
      rwa [inv_mul_le_iff₀ hc, mul_one] at this
    have h4 : (n : ℝ) ^ (-(C₀ * (2 * β₀ - d))) ≤ ϱ ^ (2 * β₀ - d) := by
      rw [← neg_mul, Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow (by positivity) hϱn hs.le
    have h5 : (n : ℝ) ^ (-C') ≤ lamMin_55e (specCov volume t f₀) := by
      refine le_trans ?_ h1
      rw [show -C' = -m + -(C₀ * (2 * β₀ - d)) by simp only [C']; ring, Real.rpow_add hn0]
      exact mul_le_mul h3 h4 (by positivity) hc.le
    refine ⟨h5, h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h6 := inv_anti₀ (by positivity) h5
    rw [Real.rpow_neg hn0.le, inv_inv] at h6
    rw [Real.rpow_add hn0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left h6 hn0.le

/-- **`lem:tr-sigma`, paper form**; see the module docstring. In (a)-(c) `s = σ_ε ≥ 0` is the noise standard deviation
(`s = 0`: no noise); (d) is without noise. -/
theorem lem_tr_sigma_paper_55e [Nontrivial (EuclideanSpace ℝ (Fin d))] :
    -- (a)
    (∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℝ) (f₀ g : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable f₀ → Measurable g → (∀ ω, 0 ≤ f₀ ω) → ∀ c₀ A : ℝ, 0 ≤ A →
        sigmaG_55e f₀ s t g c₀ ^ 2 ≤ (⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ A), ENNReal.ofReal (g ω ^ 2)) +
          ENNReal.ofReal (c₀ ^ 2) + varkappa_55e f₀ s t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₀ ω) ∧
        ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ s t) ≤
          varkappa_55e f₀ s t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₀ ω)) ∧
    -- (b), truncation: `C₂` depends on `C₁, C₃, C₄, δ` and the constants `Cf, β₀, d` of `f₀` only
    (∀ β₀ δ Cf C₁ C₃ C₄ : ℝ, (d : ℝ) < 2 * β₀ → 0 < δ → ∃ C₂ : ℝ, ∀ κ : ℝ, δ ≤ 2 * β₀ - d - 2 * κ →
      ∀ (n : ℕ), 2 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℝ) (f₀ g : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable f₀ → Measurable g → (∀ ω, 0 ≤ f₀ ω) → (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
      varkappa_55e f₀ s t ≤ ENNReal.ofReal ((n : ℝ) ^ C₁) → (∀ ω, |g ω| ≤ (n : ℝ) ^ C₄ * (1 + ‖ω‖) ^ κ) →
        varkappa_55e f₀ s t * ∫⁻ ω in {ω | (n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₀ ω) ≤
          ENNReal.ofReal ((n : ℝ) ^ (-C₃)) ∧
        ∫⁻ ω in {ω | (n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ s t) ≤
          ENNReal.ofReal ((n : ℝ) ^ (-C₃))) ∧
    -- (b), last claim, for every real `k ≥ 0`
    (∀ β₀ Cf C₁ B k : ℝ, (d : ℝ) < 2 * β₀ → 0 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℝ) (f₀ g : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable f₀ → Measurable g → (∀ ω, 0 ≤ f₀ ω) → (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
      varkappa_55e f₀ s t ≤ ENNReal.ofReal ((n : ℝ) ^ C₁) → (∀ ω, |g ω| ≤ B * (1 + Real.log (1 + ‖ω‖)) ^ k) →
        sigmaG_55e f₀ s t g 0 ≤ ENNReal.ofReal (C * Real.log n ^ k)) ∧
    -- (c)
    (∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℝ) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), 0 < s →
      varkappa_55e f₀ s t ≤ ENNReal.ofReal (n / s ^ 2)) ∧
    -- (d): `c, C, C', C₁` depend on `β₀, d` and the constants `c0, Cf` of `f₀` (and `C₀`) only
    (∀ β₀ c0 Cf : ℝ, (d : ℝ) < 2 * β₀ → 0 < c0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f₀ → (∀ ω, f₀ (-ω) = f₀ ω) →
        (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω) → (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
        ∀ (n : ℕ), 1 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (ϱ : ℝ), 0 < ϱ → ϱ ≤ 1 →
          (∀ j k, j ≠ k → ϱ ≤ dist (t j) (t k)) →
          c * ϱ ^ (2 * β₀ - d) ≤ lamMin_55e (specCov volume t f₀) ∧
          varkappa_55e f₀ 0 t ≤ ENNReal.ofReal (n * (lamMin_55e (specCov volume t f₀))⁻¹) ∧
          n * (lamMin_55e (specCov volume t f₀))⁻¹ ≤ C * n * ϱ ^ ((d : ℝ) - 2 * β₀)) ∧
      (∀ C₀ : ℝ, ∃ C' C₁ : ℝ, ∀ (f₀ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f₀ → (∀ ω, f₀ (-ω) = f₀ ω) →
        (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω) → (∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
        ∀ (n : ℕ), 2 ≤ n → ∀ (t : Fin n → EuclideanSpace ℝ (Fin d)) (ϱ : ℝ), 0 < ϱ → ϱ ≤ 1 →
          (∀ j k, j ≠ k → ϱ ≤ dist (t j) (t k)) → (n : ℝ) ^ (-C₀) ≤ ϱ →
          (n : ℝ) ^ (-C') ≤ lamMin_55e (specCov volume t f₀) ∧
          varkappa_55e f₀ 0 t ≤ ENNReal.ofReal ((n : ℝ) ^ C₁))) :=
  ⟨fun _ _ _ _ _ hfm hgm hf0 c₀ A _ => ⟨sigma_sq_le_55e hfm hf0 hgm c₀ A, mu_tail_le_55e hfm hf0 hgm A⟩,
   fun _ _ Cf C₁ C₃ C₄ _ hδ => truncation_55e hδ Cf C₁ C₃ C₄,
   fun _ Cf C₁ B _ hβ hk => sigma_log_55e hβ Cf C₁ B hk,
   fun _ _ _ _ hs => varkappa_le_noise_55e hs,
   fun _ _ Cf hβ hc0 => separated_55e hβ hc0 Cf⟩

end MLEJets.TrSigmaR55e
