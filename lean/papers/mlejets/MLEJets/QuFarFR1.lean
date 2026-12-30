import MLEJets.Bridge.FarFR1
import MLEJets.FarBrackets
import MLEJets.WendlandGauss
import GaussianLean.Traces.GramChristoffel

/-!
# (FR1) of `cor:far`(b): brackets on separated designs without noise

Paper: `supp/tool_far.tex`, `lem:far-brackets`(i),(iii) and the cover in the proof of `cor:far`(b) (quasi-uniform
designs, no noise): "Lemma `lem:far-brackets`(i),(iii) (separation by Assumption `ass:quasi`) gives (FR1) with
`δₙ = C'ρ log n`". The eigenvalue hypothesis of (iii), `λ_min(Σ⁻_Q) ≥ n^{-C_λ}`, "holds if the points of `T_n` are at
least `n^{-C_s}` apart (without noise)": here it is **proved** from the Wendland-type bound `wendland_gauss`
(`lem:tr-sigma`(d)), so no named hypothesis remains. General (no model): a raw family `f_p > 0` on `ℝ^{q'}`.

* `bhatSq_eq_norm_trig`: `|b̂|² = |∑_j b_je^{i⟨x_j,ω⟩}|²` (the quadratic form of `covMat` is the trigonometric one).
* **`hypMinEig_sep`**: `λ_min(Σ[g]) ≥ c_Wc_ℓϱ^{2β-d}` for `g ≥ c_ℓ(1+|ω|)^{-2β}` on `ϱ`-separated points
  (`HypMinEig` of `far_brackets_iii` discharged).
* **`farFR1_sep`**: (FR1) with the cover for `Σ_θ = Σ[f_{φ(θ)}]` on a separated design (no noise): cubes
  `{|φ(θ) - c_k|_∞ ≤ ρ/2}`, `𝒩 ≤ (4R/ρ+2)^{q'}`, brackets `f^±_k = f_{c_k}e^{±aX}` (`X = 1 + log(1+|ω|)`, `a = C₄ρ`),
  `Σ⁺ ≤ e^{C'ρ log n}Σ⁻`; inputs: the bracket bound `|log f_p - log f_{c}| ≤ aX` for `|p - c|_∞ ≤ ρ/2` (what the
  log-score bounds give by integration along the segment), the two-sided power bounds at the centres, the
  separation `ϱ`, and the constants of `far_brackets_iii`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.QuFar

open MeasureTheory Matrix Real Finset GaussianLean MLEJets.Wendland MLEJets.FarBlocks
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|b̂(ω)|² = |∑_j b_je^{i⟨x_j,ω⟩}|²`. -/
lemma bhatSq_eq_norm_trig {n : ℕ} (x : Fin n → E) (b : Fin n → ℝ) (ω : E) :
    bhatSq (innerSL ℝ) x b ω = ‖trig x (fun j => (b j : ℂ)) ω‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (trig x (fun j => (b j : ℂ)) ω).re = ∑ j, b j * Real.cos ⟪ω, x j⟫_ℝ := by
    simp only [trig, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Complex.I * (⟪x j, ω⟫_ℝ : ℂ) = (⟪x j, ω⟫_ℝ : ℂ) * Complex.I by ring, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, real_inner_comm]
  have him : (trig x (fun j => (b j : ℂ)) ω).im = ∑ j, b j * Real.sin ⟪ω, x j⟫_ℝ := by
    simp only [trig, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Complex.I * (⟪x j, ω⟫_ℝ : ℂ) = (⟪x j, ω⟫_ℝ : ℂ) * Complex.I by ring, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, real_inner_comm]
  rw [hre, him, bhatSq, sq, sq]
  rfl

/-- **The eigenvalue bound of `lem:far-brackets`(iii) on separated designs** (`HypMinEig` discharged): for
`β ≥ 0` there is `c_W > 0` such that `∫ g|b̂|² ≥ c_Wc_ℓϱ^{2β-d}|b|²` for every integrable `g ≥ c_ℓ(1+|ω|)^{-2β}` and
`ϱ`-separated points (`0 < ϱ ≤ 1`). -/
theorem hypMinEig_sep [Nontrivial E] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ cW > (0 : ℝ), ∀ (g : E → ℝ), Integrable g → ∀ cl : ℝ, 0 ≤ cl →
      (∀ ω, cl * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) → ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ 1 →
      ∀ (n : ℕ) (x : Fin n → E), (∀ j k, j ≠ k → ϱ ≤ dist (x j) (x k)) → ∀ b : Fin n → ℝ,
        cW * cl * ϱ ^ (2 * β - d) * ∑ j, b j ^ 2 ≤ gramForm volume (innerSL ℝ) x g b := by
  obtain ⟨cW, hcW, hW⟩ := wendland_gauss (d := d) hβ
  refine ⟨cW, hcW, fun g hg cl hcl hlo ϱ hϱ hϱ1 n x hsep b => ?_⟩
  have h := hW g hg cl hcl hlo ϱ hϱ hϱ1 n x hsep (fun j => (b j : ℂ))
  have e1 : ∑ j, ‖(b j : ℂ)‖ ^ 2 = ∑ j, b j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e1] at h
  refine h.trans (le_of_eq ?_)
  unfold gramForm
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [bhatSq_eq_norm_trig]

/-- The bracket weight `X(ω) = 1 + log(1+|ω|)`. -/
def brW (ω : E) : ℝ := 1 + Real.log (1 + ‖ω‖)

lemma brW_nonneg (ω : E) : 0 ≤ brW ω := by
  have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖)
  unfold brW; linarith

lemma continuous_brW : Continuous (brW (d := d)) := by
  unfold brW
  refine continuous_const.add (Continuous.log (continuous_const.add continuous_norm) fun ω => ?_)
  positivity

/-- The lower bracket `f⁻ = f e^{-aX}` is bounded below by `e^{-1}c_ℓ(1+|ω|)^{-(s₁+1)}` when `0 ≤ a ≤ 1`. -/
lemma fminus_lower {f : E → ℝ} {cl s₁ a : ℝ} (hcl : 0 ≤ cl) (hf : ∀ ω, cl * (1 + ‖ω‖) ^ (-s₁) ≤ f ω)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ω : E) :
    cl * exp (-1) * (1 + ‖ω‖) ^ (-(2 * ((s₁ + 1) / 2))) ≤ f ω * exp (-(a * brW ω)) := by
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have h1' : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hexp : exp (-(a * brW ω)) = exp (-a) * (1 + ‖ω‖) ^ (-a) := by
    rw [brW, mul_add, mul_one, neg_add, exp_add, rpow_def_of_pos h1]; ring_nf
  rw [hexp, show -(2 * ((s₁ + 1) / 2)) = -s₁ + -1 by ring, rpow_add h1]
  have hp : (1 + ‖ω‖) ^ (-1 : ℝ) ≤ (1 + ‖ω‖) ^ (-a) := rpow_le_rpow_of_exponent_le h1' (by linarith)
  have he : exp (-1) ≤ exp (-a) := exp_le_exp.2 (by linarith)
  have hf0 : 0 ≤ cl * (1 + ‖ω‖) ^ (-s₁) := by positivity
  calc cl * exp (-1) * ((1 + ‖ω‖) ^ (-s₁) * (1 + ‖ω‖) ^ (-1 : ℝ))
      = (cl * (1 + ‖ω‖) ^ (-s₁)) * (exp (-1) * (1 + ‖ω‖) ^ (-1 : ℝ)) := by ring
    _ ≤ f ω * (exp (-a) * (1 + ‖ω‖) ^ (-a)) := by
        refine mul_le_mul (hf ω) (mul_le_mul he hp (by positivity) (exp_pos _).le) (by positivity)
          (hf0.trans (hf ω))

/-- **(FR1) with the cover on a separated design without noise** (see the module docstring). The constant `c_W` is
that of `hypMinEig_sep` at `β = (s₁+1)/2`; the eigenvalue condition is `n^{-C_λ} ≤ c_Wc_ℓe^{-1}ϱ^{s₁+1-d}`. -/
theorem farFR1_sep [Nontrivial E] {s₁ : ℝ} (hs₁ : 0 ≤ s₁ + 1) :
    ∃ cW > (0 : ℝ), ∀ {dim : ℕ} (x : Fin dim → E) (hx : Function.Injective x)
      {q' : ℕ} {f : (Fin q' → ℝ) → E → ℝ} (hf : ∀ p ω, 0 < f p ω) (hfi : ∀ p, Integrable (f p))
      {S : Set (Fin q' → ℝ)} (hS0 : S.Nonempty) {R : ℝ} (hR : 0 ≤ R) (hSR : ∀ p ∈ S, ∀ i, |p i| ≤ R)
      {ρ a : ℝ} (hρ : 0 < ρ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
      (hbr : ∀ p ∈ S, ∀ c ∈ S, ‖p - c‖ ≤ ρ / 2 → ∀ ω, |Real.log (f p ω) - Real.log (f c ω)| ≤ a * brW ω)
      {cl C₀ s₀ s : ℝ} (hcl : 0 < cl) (hC₀ : 0 ≤ C₀)
      (hflo : ∀ c ∈ S, ∀ ω, cl * (1 + ‖ω‖) ^ (-s₁) ≤ f c ω)
      (hfhi : ∀ c ∈ S, ∀ ω, f c ω ≤ C₀ * (1 + ‖ω‖) ^ (-s₀))
      (has : a ≤ s₀ - s) (hs : (d : ℝ) < s)
      {ϱ : ℝ} (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hsep : ∀ j k, j ≠ k → ϱ ≤ dist (x j) (x k))
      {n C₂ C' Cρ Cl : ℝ} (hn : 3 ≤ (dim : ℝ)) (hnn : n = dim) (hC₂ : 0 ≤ C₂)
      (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 8 * (a / ρ) * (C₂ + 1) ≤ C') (hC'2 : 2 ≤ C')
      (hexp : 2 + Cρ + Cl ≤ C₂ * (s - d))
      (hnK : 2 * (C₀ * exp 1 * d * volume.real (Metric.ball (0 : E) 1) / (s - d)) / C' ≤ n)
      (hCl : n ^ (-Cl) ≤ cW * (cl * exp (-1)) * ϱ ^ (2 * ((s₁ + 1) / 2) - d))
      {Θ : Type*} (φ : Θ → (Fin q' → ℝ)) (Θfar : Set Θ) (hφ : ∀ θ ∈ Θfar, φ θ ∈ S)
      (Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ) (hSig : ∀ θ ∈ Θfar, Sig θ = specCov volume x (f (φ θ))),
    ∃ A : FarFR1 Θ (Fin q' → ℤ) Sig Θfar, A.δ = C' * ρ * Real.log n ∧
      (A.s.card : ℝ) ≤ (4 * R / ρ + 2) ^ q' ∧
      ∃ c : (Fin q' → ℤ) → (Fin q' → ℝ), (∀ k, c k ∈ S) ∧
        (∀ k, A.Sm k = specCov volume x (fun ω => f (c k) ω * exp (-(a * brW ω)))) ∧
        (∀ k, A.Sp k = specCov volume x (fun ω => f (c k) ω * exp (a * brW ω))) := by
  obtain ⟨cW, hcW, hW⟩ := hypMinEig_sep (d := d) (β := (s₁ + 1) / 2) (by linarith)
  refine ⟨cW, hcW, fun {dim} x hx {q'} {f} hf hfi {S} hS0 {R} hR hSR {ρ a} hρ ha0 ha1 hbr {cl C₀ s₀ s} hcl hC₀
    hflo hfhi has hs {ϱ} hϱ hϱ1 hsep {n C₂ C' Cρ Cl} hn hnn hC₂ hρn hC' hC'2 hexp hnK hCl {Θ} φ Θfar hφ Sig
    hSig => ?_⟩
  obtain ⟨sc, c, hsc, hcS, hcov, hcard⟩ := box_cover_all S hS0 (half_pos hρ) hR hSR
  have hcard' : (sc.card : ℝ) ≤ (4 * R / ρ + 2) ^ q' := by
    have : 2 * R / (ρ / 2) = 4 * R / ρ := by field_simp; ring
    rwa [this] at hcard
  have hfd : (Module.finrank ℝ E : ℝ) = d := by simp
  have hn0 : 0 < n := by rw [hnn]; linarith
  set fm : (Fin q' → ℤ) → E → ℝ := fun k ω => f (c k) ω * exp (-(a * brW ω)) with hfm
  set fp : (Fin q' → ℤ) → E → ℝ := fun k ω => f (c k) ω * exp (a * brW ω) with hfp
  have hm0 : ∀ k ω, 0 ≤ fm k ω := fun k ω => (mul_pos (hf _ ω) (exp_pos _)).le
  have hp0 : ∀ k ω, 0 ≤ fp k ω := fun k ω => (mul_pos (hf _ ω) (exp_pos _)).le
  have hmint : ∀ k, Integrable (fm k) := by
    intro k
    refine (hfi (c k)).mul_bdd (c := 1) ((continuous_brW.const_mul a).neg.rexp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (by have := mul_nonneg ha0 (brW_nonneg ω); linarith)
  have hpC : ∀ k ω, fp k ω ≤ C₀ * exp 1 * (1 + ‖ω‖) ^ (-s) := fun k ω =>
    fplus_power_bound hC₀ (hfhi (c k) (hcS k)) ha1 has ω
  have hpint : ∀ k, Integrable (fp k) := by
    intro k
    have hint : Integrable (fun ω : E => C₀ * exp 1 * (1 + ‖ω‖) ^ (-s)) :=
      (integrable_one_add_norm (by rw [hfd]; exact hs)).const_mul _
    refine hint.mono' ((hfi (c k)).aestronglyMeasurable.mul (continuous_brW.const_mul a).rexp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp0 k ω)]
    exact hpC k ω
  -- pointwise brackets
  have hpw : ∀ k, ∀ p ∈ S, ‖p - c k‖ ≤ ρ / 2 → ∀ ω, fm k ω ≤ f p ω ∧ f p ω ≤ fp k ω := by
    intro k p hp hpk ω
    have h := hbr p hp (c k) (hcS k) hpk ω
    have hl := (abs_le.1 h)
    constructor
    · have : Real.log (f (c k) ω) - a * brW ω ≤ Real.log (f p ω) := by linarith [hl.1]
      calc fm k ω = exp (Real.log (f (c k) ω) - a * brW ω) := by
            rw [hfm]; simp only; rw [sub_eq_add_neg, exp_add, exp_log (hf _ ω)]
        _ ≤ exp (Real.log (f p ω)) := exp_le_exp.2 this
        _ = f p ω := exp_log (hf p ω)
    · have : Real.log (f p ω) ≤ Real.log (f (c k) ω) + a * brW ω := by linarith [hl.2]
      calc f p ω = exp (Real.log (f p ω)) := (exp_log (hf p ω)).symm
        _ ≤ exp (Real.log (f (c k) ω) + a * brW ω) := exp_le_exp.2 this
        _ = fp k ω := by rw [hfp]; simp only; rw [exp_add, exp_log (hf _ ω)]
  -- `Σ⁺ ≤ e^δ Σ⁻`
  have hδ : ∀ k, (exp (C' * ρ * Real.log n) • specCov volume x (fm k) - specCov volume x (fp k)).PosSemidef := by
    intro k
    rw [specCov_eq_covMat, specCov_eq_covMat]
    have hCa : a = (a / ρ) * ρ := by field_simp
    have hmin : HypMinEig volume (innerSL ℝ) x (fm k) n Cl := by
      intro b
      have hlo : ∀ ω, cl * exp (-1) * (1 + ‖ω‖) ^ (-(2 * ((s₁ + 1) / 2))) ≤ fm k ω := fun ω =>
        fminus_lower hcl.le (hflo (c k) (hcS k)) ha0 ha1 ω
      have h := hW (fm k) (hmint k) (cl * exp (-1)) (by positivity) hlo ϱ hϱ hϱ1 dim x hsep b
      have hb : 0 ≤ ∑ j, b j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      calc n ^ (-Cl) * ∑ j, b j ^ 2 ≤ cW * (cl * exp (-1)) * ϱ ^ (2 * ((s₁ + 1) / 2) - d) * ∑ j, b j ^ 2 :=
            mul_le_mul_of_nonneg_right hCl hb
        _ ≤ _ := h
    refine far_brackets_iii volume (innerSL ℝ) x (hmint k) (hpint k) (hm0 k) (C := C₀ * exp 1) (s := s)
      (C₄ := a / ρ) (Cρ := Cρ) (Cl := Cl) (fun ω => ?_) (hpC k) (by rw [hfd]; exact hs)
      (by simpa using hn) (by simpa using hnn) hC₂ (div_nonneg ha0 hρ.le) hρ.le hρn hC' hC'2
      (by rw [hfd]; exact hexp) (by rw [hfd]; exact hnK) hmin
    rw [hfp, hfm]; simp only
    rw [mul_assoc, ← exp_add, ← hCa, brW]; congr 2; ring
  refine ⟨{ s := sc
            hs := hsc
            cube := fun k => {θ | θ ∈ Θfar ∧ ‖φ θ - c k‖ ≤ ρ / 2}
            hcover := fun θ hθ => by
              obtain ⟨k, hk, hθk⟩ := hcov (φ θ) (hφ θ hθ)
              exact ⟨k, hk, hθ, hθk⟩
            Sm := fun k => specCov volume x (fm k)
            Sp := fun k => specCov volume x (fp k)
            hSm := fun k => specCov_posDef hx (hmint k) fun ω => mul_pos (hf _ ω) (exp_pos _)
            hSp := fun k => specCov_posDef hx (hpint k) fun ω => mul_pos (hf _ ω) (exp_pos _)
            δ := C' * ρ * Real.log n
            hδ0 := ?_
            hbr1 := fun k _ θ hθ => ?_
            hbr2 := fun k _ θ hθ => ?_
            hbrδ := fun k _ => hδ k },
    rfl, hcard', c, hcS, fun _ => rfl, fun _ => rfl⟩
  · have hn1 : (1 : ℝ) ≤ n := by rw [hnn]; linarith
    exact mul_nonneg (mul_nonneg (by linarith) hρ.le) (Real.log_nonneg hn1)
  · rw [hSig θ hθ.1, specCov_eq_covMat, specCov_eq_covMat]
    exact covMat_loewner_of_le volume (innerSL ℝ) x (hmint k) (hfi _)
      (fun ω => (hpw k (φ θ) (hφ θ hθ.1) hθ.2 ω).1)
  · rw [hSig θ hθ.1, specCov_eq_covMat, specCov_eq_covMat]
    exact covMat_loewner_of_le volume (innerSL ℝ) x (hfi _) (hpint k)
      (fun ω => (hpw k (φ θ) (hφ θ hθ.1) hθ.2 ω).2)

end MLEJets.QuFar
