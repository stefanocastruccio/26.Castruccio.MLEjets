import MLEJets.Bridge.PatternAlias_56n
import MLEJets.Bridge.PatternCount_56n
import MLEJets.Bridge.P1CorVerifyBPaper
import MLEJets.PatternCompression

/-!
# `prop:gdpattern` (the constant of a periodic pattern)

Paper: `supp/part1.tex`, Proposition `prop:gdpattern`.

* `Ginf_56n`, `Minf_56n`: `G_∞(w)`, `M_{∞,j}(w)` as in the paper, `w_q = w + 2πq`; `kappa_56n`: `κ_{jk}`;
* `Iper_pattern_tendsto_56n`: the limit of `n^{-(1-(γ_j+γ_k)/d)}Ĩ^per_{h,jk}`;
* **`prop_gdpattern_paper_56n`**: the proposition, both statements, with `n = #T_h` (`n ∼ |D|h^{-d}` is proved).

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Periodic MLEJets.Part1Lower GaussianLean.R1

variable {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `w_q = w + 2πq`, `q = B^{-⊤}k ∈ Λ^*`. -/
def wq_56n (Pat : PerPattern d p) (w : Fin d → ℝ) (k : Fin d → ℤ) : Fin d → ℝ := w + (2 * π) • Pat.dual k

/-- `G_∞(w)_{rs} = Σ_{q∈Λ^*}|w_q|^{-2β}e^{iw_q·(x_r-x_s)}` (`s = 2β`). -/
def Ginf_56n (Pat : PerPattern d p) (s : ℝ) (w : Fin d → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r r' => ∑' k : Fin d → ℤ, ((nE (wq_56n Pat w k) ^ (-s) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((wq_56n Pat w k ⬝ᵥ (Pat.x r - Pat.x r') : ℝ) : ℂ))

/-- `M_{∞,j}(w)_{rs} = Σ_{q∈Λ^*}σ_j(w_q/|w_q|)|w_q|^{-2β-γ_j}e^{iw_q·(x_r-x_s)}`. -/
def Minf_56n (Pat : PerPattern d p) (s γ : ℝ) (σ : E → ℝ) (w : Fin d → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r r' => ∑' k : Fin d → ℤ,
    ((σ ((nE (wq_56n Pat w k))⁻¹ • (WithLp.toLp 2 (wq_56n Pat w k) : E)) * nE (wq_56n Pat w k) ^ (-s - γ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((wq_56n Pat w k ⬝ᵥ (Pat.x r - Pat.x r') : ℝ) : ℂ))

/-- The integrand `tr(G_∞⁻¹M_{∞,j}G_∞⁻¹M_{∞,k})` (complex). -/
def trInf_56n (Pat : PerPattern d p) (s γj γk : ℝ) (σj σk : E → ℝ) (w : Fin d → ℝ) : ℂ :=
  ((Ginf_56n Pat s w)⁻¹ * Minf_56n Pat s γj σj w * (Ginf_56n Pat s w)⁻¹ * Minf_56n Pat s γk σk w).trace

/-- `κ_{jk} = |D|^{(γ_j+γ_k)/d}/{2(2π)^d}∫_{C_Λ}tr(G_∞⁻¹M_{∞,j}G_∞⁻¹M_{∞,k})dw`; the trace is real. -/
def kappa_56n (Pat : PerPattern d p) (vD s γj γk : ℝ) (σj σk : E → ℝ) : ℝ :=
  vD ^ ((γj + γk) / d) / (2 * (2 * π) ^ d) * ∫ w in Pat.cell 1, (trInf_56n Pat s γj γk σj σk w).re

lemma wq_eq_als_56n (Pat : PerPattern d p) (w : Fin d → ℝ) (k : Fin d → ℤ) : wq_56n Pat w k = Pat.als 1 w k := by
  simp [wq_56n, PerPattern.als]

lemma Ginf_eq_56n (Pat : PerPattern d p) (s : ℝ) (w : Fin d → ℝ) :
    Ginf_56n Pat s w = Pat.G 1 (fun ξ => nE ξ ^ (-s)) w := by
  ext r r'; simp only [Ginf_56n, PerPattern.G, of_apply, wq_eq_als_56n, one_smul]

/-- The profile `σ(ξ/|ξ|)|ξ|^{-s-γ}`. -/
def pr_56n (s γ : ℝ) (σ : E → ℝ) (ξ : Fin d → ℝ) : ℝ := σ ((nE ξ)⁻¹ • (WithLp.toLp 2 ξ : E)) * nE ξ ^ (-s - γ)

lemma Minf_eq_56n (Pat : PerPattern d p) (s γ : ℝ) (σ : E → ℝ) (w : Fin d → ℝ) :
    Minf_56n Pat s γ σ w = Pat.G 1 (pr_56n s γ σ) w := by
  ext r r'; simp only [Minf_56n, PerPattern.G, of_apply, wq_eq_als_56n, one_smul, pr_56n]

lemma trInf_re_56n (Pat : PerPattern d p) (s γj γk : ℝ) (σj σk : E → ℝ) (w : Fin d → ℝ) :
    (trInf_56n Pat s γj γk σj σk w).re =
      Pat.trI 1 (fun ξ => nE ξ ^ (-s)) (pr_56n s γj σj) (pr_56n s γk σk) w := by
  simp only [trInf_56n, Ginf_eq_56n, Minf_eq_56n]; rfl

lemma trInf_im_56n (Pat : PerPattern d p) (s γj γk : ℝ) (σj σk : E → ℝ) (w : Fin d → ℝ) :
    (trInf_56n Pat s γj γk σj σk w).im = 0 := by
  simp only [trInf_56n, Ginf_eq_56n, Minf_eq_56n]; exact Pat.trace_im_56n 1 _ _ _ w

/-- `ξ/h → ∞` as `h → 0+` for `ξ ≠ 0`. -/
lemma tendsto_scale_cobounded_56n {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun h : ℝ => (WithLp.toLp 2 (h⁻¹ • ξ) : E)) (𝓝[>] 0) (Bornology.cobounded E) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun h : ℝ => h⁻¹ * nE ξ) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.atTop_mul_const (nE_pos hξ)
  refine h1.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
  exact (nE_smul (inv_nonneg.2 (le_of_lt hh)) ξ).symm

/-- The integrand at `w/h`. -/
lemma trI_scale_56n (Pat : PerPattern d p) {f gj gk : (Fin d → ℝ) → ℝ} {cf s γj γk h : ℝ} (hcf : 0 < cf) (hh : 0 < h)
    (w : Fin d → ℝ) :
    Pat.trI h f gj gk (h⁻¹ • w) = h ^ (γj + γk) * Pat.trI 1 (fun ξ => (cf⁻¹ * h ^ (-s)) * f (h⁻¹ • ξ))
      (fun ξ => (cf⁻¹ * h ^ (-s - γj)) * gj (h⁻¹ • ξ)) (fun ξ => (cf⁻¹ * h ^ (-s - γk)) * gk (h⁻¹ • ξ)) w := by
  have hc : ((cf⁻¹ * h ^ (-s) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (inv_pos.2 hcf) (Real.rpow_pos_of_pos hh _)).ne'
  have e : ∀ γ : ℝ, ((cf⁻¹ * h ^ (-s - γ) : ℝ) : ℂ) / ((cf⁻¹ * h ^ (-s) : ℝ) : ℂ) = ((h ^ (-γ) : ℝ) : ℂ) := fun γ => by
    rw [div_eq_iff hc, ← Complex.ofReal_mul]
    congr 1
    have : h ^ (-s - γ) = h ^ (-γ) * h ^ (-s) := by rw [← Real.rpow_add hh]; congr 1; ring
    rw [this]; ring
  unfold PerPattern.trI
  rw [Pat.G_smul_56n 1 _ (fun ξ => f (h⁻¹ • ξ)), Pat.G_smul_56n 1 _ (fun ξ => gj (h⁻¹ • ξ)),
    Pat.G_smul_56n 1 _ (fun ξ => gk (h⁻¹ • ξ)), trace_inv_smul_mul _ _ _ hc, e, e, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, ← mul_assoc, ← Real.rpow_add hh, ← Real.rpow_add hh, Pat.G_scale_56n hh, Pat.G_scale_56n hh,
    Pat.G_scale_56n hh]
  have : γj + γk + (-γj + -γk) = 0 := by ring
  rw [this, Real.rpow_zero, one_mul]

set_option maxHeartbeats 400000 in
/-- **The limit of `Ĩ^per`**, for a density `f` and derivatives `s_af`. -/
theorem Iper_pattern_tendsto_56n (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {vD : ℝ} (hvD : 0 < vD)
    {f : (Fin d → ℝ) → ℝ} {sc g : Fin q → (Fin d → ℝ) → ℝ} (hgf : ∀ a ξ, g a ξ = sc a ξ * f ξ)
    (hfm : Measurable f) (hgm : ∀ a, Measurable (g a)) (hfp : ∀ ξ, 0 < f ξ)
    {s C0 Cs : ℝ} {γ : Fin q → ℝ} (hs : (d : ℝ) < s) (hγ : ∀ a, 0 ≤ γ a) (hCs : 0 < Cs)
    (hfC : ∀ ξ, f ξ ≤ C0 * (1 + nE ξ) ^ (-s)) (hsC : ∀ a ξ, |sc a ξ| ≤ Cs * (1 + nE ξ) ^ (-γ a))
    {cf : ℝ} (hcf : 0 < cf) (hf : Tendsto (fun ω : E => f (WithLp.ofLp ω) * ‖ω‖ ^ s) (Bornology.cobounded E) (𝓝 cf))
    {σ : Fin q → E → ℝ} {j k : Fin q} (hσ : ∀ a ∈ ({j, k} : Set (Fin q)), Tendsto (fun ω : E => ‖ω‖ ^ γ a * sc a (WithLp.ofLp ω) - σ a (‖ω‖⁻¹ • ω))
      (Bornology.cobounded E) (𝓝 0))
    (hjk : γ j + γ k < d) {h nn : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hn : Tendsto (fun n => nn n * h n ^ d) atTop (𝓝 vD)) :
    IntegrableOn (fun w => (trInf_56n Pat s (γ j) (γ k) (σ j) (σ k) w).re) (Pat.cell 1) ∧
    Tendsto (fun n => nn n ^ (-(1 - (γ j + γ k) / d)) * Pat.Iper vD (h n) f g j k) atTop
      (𝓝 (kappa_56n Pat vD s (γ j) (γ k) (σ j) (σ k))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := hd0.trans hs
  have hC0 : 0 < C0 := by
    have := (hfp 0).trans_le (hfC 0)
    exact pos_of_mul_pos_left this (Real.rpow_nonneg (by have := nE_nonneg (0 : Fin d → ℝ); positivity) _)
  set φ : ℝ → (Fin d → ℝ) → ℝ := fun h ξ => (cf⁻¹ * h ^ (-s)) * f (h⁻¹ • ξ) with hφ
  set ψ : Fin q → ℝ → (Fin d → ℝ) → ℝ := fun a h ξ => (cf⁻¹ * h ^ (-s - γ a)) * g a (h⁻¹ • ξ) with hψ
  have hsm : ∀ h : ℝ, Measurable fun ξ : Fin d → ℝ => h⁻¹ • ξ := fun h => measurable_const_smul _
  -- powers of the scaled modulus
  have hpw : ∀ {h : ℝ}, 0 < h → ∀ {ξ : Fin d → ℝ}, ξ ≠ 0 → ∀ t : ℝ, nE (h⁻¹ • ξ) ^ t = h ^ (-t) * nE ξ ^ t :=
    fun {h} hh {ξ} hξ t => by
      rw [nE_smul (inv_nonneg.2 hh.le), Real.mul_rpow (inv_nonneg.2 hh.le) (nE_nonneg _), Real.inv_rpow hh.le,
        Real.rpow_neg hh.le]
  have hle1 : ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : Fin d → ℝ}, ξ ≠ 0 → (1 + nE ξ) ^ (-t) ≤ nE ξ ^ (-t) := fun {t} ht {ξ} hξ =>
    Real.rpow_le_rpow_of_nonpos (nE_pos hξ) (by linarith) (by linarith)
  have hne : ∀ {h : ℝ}, 0 < h → ∀ {ξ : Fin d → ℝ}, ξ ≠ 0 → h⁻¹ • ξ ≠ 0 := fun {h} hh {ξ} hξ => smul_ne_zero (inv_ne_zero hh.ne') hξ
  have hF : ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Tendsto (fun h : ℝ => f (h⁻¹ • ξ) * nE (h⁻¹ • ξ) ^ s) (𝓝[>] 0) (𝓝 cf) :=
    fun ξ hξ => by
      have := hf.comp (tendsto_scale_cobounded_56n hξ)
      simpa [Function.comp_def, nE] using this
  have hS : ∀ a ∈ ({j, k} : Set (Fin q)), ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Tendsto (fun h : ℝ => nE (h⁻¹ • ξ) ^ γ a * sc a (h⁻¹ • ξ)) (𝓝[>] 0)
      (𝓝 (σ a ((nE ξ)⁻¹ • (WithLp.toLp 2 ξ : E)))) := fun a ha ξ hξ => by
    have h1 := ((hσ a ha).comp (tendsto_scale_cobounded_56n hξ)).add_const (σ a ((nE ξ)⁻¹ • (WithLp.toLp 2 ξ : E)))
    rw [zero_add] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => ?_)
    have e : ‖(WithLp.toLp 2 (h⁻¹ • ξ) : E)‖⁻¹ • (WithLp.toLp 2 (h⁻¹ • ξ) : E) = (nE ξ)⁻¹ • (WithLp.toLp 2 ξ : E) := by
      have e1 : ‖(WithLp.toLp 2 (h⁻¹ • ξ) : E)‖ = h⁻¹ * nE ξ := nE_smul (inv_nonneg.2 hh.le) ξ
      rw [e1, WithLp.toLp_smul, smul_smul]
      congr 1
      have := (nE_pos hξ).ne'
      field_simp
    simp only [Function.comp_apply, e]
    show nE (h⁻¹ • ξ) ^ γ a * sc a (h⁻¹ • ξ) - _ + _ = _
    ring
  have hlφ : ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Tendsto (fun h => φ h ξ) (𝓝[>] 0) (𝓝 (nE ξ ^ (-s))) := fun ξ hξ => by
    have h1 := ((hF ξ hξ).const_mul cf⁻¹).mul_const (nE ξ ^ (-s))
    rw [inv_mul_cancel₀ hcf.ne', one_mul] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => ?_)
    have e : nE ξ ^ s * nE ξ ^ (-s) = 1 := by rw [← Real.rpow_add (nE_pos hξ), add_neg_cancel, Real.rpow_zero]
    simp only [hφ]
    rw [hpw hh hξ]
    linear_combination (cf⁻¹ * h ^ (-s) * f (h⁻¹ • ξ)) * e
  have hlψ : ∀ a ∈ ({j, k} : Set (Fin q)), ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Tendsto (fun h => ψ a h ξ) (𝓝[>] 0) (𝓝 (pr_56n s (γ a) (σ a) ξ)) :=
    fun a ha ξ hξ => by
      have h1 := (((hF ξ hξ).const_mul cf⁻¹).mul (hS a ha ξ hξ)).mul_const (nE ξ ^ (-s - γ a))
      rw [inv_mul_cancel₀ hcf.ne', one_mul] at h1
      refine h1.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => ?_)
      have e : nE ξ ^ s * nE ξ ^ γ a * nE ξ ^ (-s - γ a) = 1 := by
        rw [← Real.rpow_add (nE_pos hξ), ← Real.rpow_add (nE_pos hξ)]
        have : s + γ a + (-s - γ a) = 0 := by ring
        rw [this, Real.rpow_zero]
      have e2 : h ^ (-s - γ a) = h ^ (-s) * h ^ (-γ a) := by rw [← Real.rpow_add hh]; congr 1
      simp only [hψ]
      rw [hpw hh hξ, hpw hh hξ, e2, hgf]
      linear_combination (cf⁻¹ * h ^ (-s) * h ^ (-γ a) * f (h⁻¹ • ξ) * sc a (h⁻¹ • ξ)) * e
  have hBφ : ∀ h : ℝ, 0 < h → ∀ ξ : Fin d → ℝ, ξ ≠ 0 → φ h ξ ≤ cf⁻¹ * C0 * nE ξ ^ (-s) := fun h hh ξ hξ => by
    have h1 := (hfC (h⁻¹ • ξ)).trans (mul_le_mul_of_nonneg_left (hle1 hs0.le (hne hh hξ)) hC0.le)
    rw [hpw hh hξ, neg_neg] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ cf⁻¹ * h ^ (-s))
    have e : h ^ (-s) * h ^ s = 1 := by rw [← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero]
    refine h2.trans_eq ?_
    linear_combination (cf⁻¹ * C0 * nE ξ ^ (-s)) * e
  have hBψ : ∀ a, ∀ h : ℝ, 0 < h → ∀ ξ : Fin d → ℝ, ξ ≠ 0 → |ψ a h ξ| ≤ Cs * nE ξ ^ (-γ a) * φ h ξ :=
    fun a h hh ξ hξ => by
      have h1 := (hsC a (h⁻¹ • ξ)).trans (mul_le_mul_of_nonneg_left (hle1 (hγ a) (hne hh hξ)) hCs.le)
      rw [hpw hh hξ, neg_neg] at h1
      have hfx := hfp (h⁻¹ • ξ)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ cf⁻¹ * h ^ (-s - γ a) * f (h⁻¹ • ξ))
      have e2 : h ^ (-s - γ a) * h ^ γ a = h ^ (-s) := by rw [← Real.rpow_add hh]; congr 1; ring
      simp only [hψ, hφ]
      rw [hgf, abs_mul, abs_of_pos (by positivity : 0 < cf⁻¹ * h ^ (-s - γ a)), abs_mul, abs_of_pos hfx]
      calc _ = cf⁻¹ * h ^ (-s - γ a) * f (h⁻¹ • ξ) * |sc a (h⁻¹ • ξ)| := by ring
        _ ≤ _ := h2
        _ = _ := by linear_combination (cf⁻¹ * f (h⁻¹ • ξ) * Cs * nE ξ ^ (-γ a)) * e2
  obtain ⟨hint, hJ⟩ := Pat.integral_trI_tendsto_56n hd hD (S := s) (ga := γ j) (gb := γ k) hs (hγ j) (hγ k) hjk hCs hCs
    (φ := φ) (ψa := ψ j) (ψb := ψ k) (fun h => (hfm.comp (hsm h)).const_mul _) (fun h => ((hgm j).comp (hsm h)).const_mul _)
    (fun h => ((hgm k).comp (hsm h)).const_mul _)
    (fun h hh ξ => mul_pos (mul_pos (inv_pos.2 hcf) (Real.rpow_pos_of_pos hh _)) (hfp _))
    (fun ξ hξ => Real.rpow_pos_of_pos (nE_pos hξ) _) hlφ (hlψ j (by simp)) (hlψ k (by simp)) hBφ (hBψ j) (hBψ k)
  unfold kappa_56n
  simp only [trInf_re_56n]
  refine ⟨hint, ?_⟩
  clear hint hBφ hBψ hlφ hlψ hF hS hle1 hpw hne
  have hker : ∀ h : ℝ, 0 < h → ∀ w, Pat.trI h f (g j) (g k) (h⁻¹ • w) =
      h ^ (γ j + γ k) * Pat.trI 1 (φ h) (ψ j h) (ψ k h) w := fun h hh w => trI_scale_56n Pat hcf hh w
  have hI : ∀ n, Pat.Iper vD (h n) f g j k = vD / (2 * (2 * π) ^ d) * ((h n)⁻¹ ^ d * (h n) ^ (γ j + γ k)) *
      ∫ w in Pat.cell 1, Pat.trI 1 (φ (h n)) (ψ j (h n)) (ψ k (h n)) w := fun n => by
    have h1 := Pat.setIntegral_cell_scale_56n (hh n) (Pat.trI (h n) f (g j) (g k))
    simp only [hker (h n) (hh n), integral_const_mul] at h1
    unfold PerPattern.Iper
    change _ * ∫ ω in Pat.cell (h n), Pat.trI (h n) f (g j) (g k) ω = _
    rw [h1]; ring
  have hh0' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩
  have hJn := hJ.comp hh0'
  set G := γ j + γ k with hG
  have hratio : Tendsto (fun n => nn n * h n ^ d / vD) atTop (𝓝 1) := by
    simpa [div_self hvD.ne'] using hn.div_const vD
  have hfac : Tendsto (fun n => (nn n * h n ^ d / vD) ^ (-(1 - G / d))) atTop (𝓝 1) := by
    simpa using hratio.rpow_const (p := -(1 - G / d)) (Or.inl one_ne_zero)
  have hlim := (hfac.const_mul (vD ^ (G / d) / (2 * (2 * π) ^ d))).mul hJn
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn.eventually (lt_mem_nhds hvD)] with n hnn
  have hhn := hh n
  have hnp : 0 < nn n := pos_of_mul_pos_left hnn (by positivity)
  simp only [Function.comp_apply]
  rw [hI n, Real.div_rpow (by positivity) hvD.le, Real.mul_rpow hnp.le (by positivity)]
  have e1 : (h n ^ d) ^ (-(1 - G / d)) = (h n)⁻¹ ^ d * h n ^ G := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hhn.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hhn.le,
      ← Real.rpow_add hhn]
    congr 1; field_simp; ring
  have e2 : vD ^ (G / d) / vD ^ (-(1 - G / d)) = vD := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hvD.le, ← Real.rpow_add hvD]
    have : G / d + -(-(1 - G / d)) = 1 := by ring
    rw [this, Real.rpow_one]
  rw [e1]
  have hDp : 0 < vD ^ (-(1 - G / d)) := Real.rpow_pos_of_pos hvD _
  have e3 : vD ^ (G / d) = vD * vD ^ (-(1 - G / d)) :=
    (div_eq_iff hDp.ne').1 e2
  rw [e3]
  field_simp

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 1600000 in
/-- **`prop:gdpattern` (the constant of a periodic pattern).**

Model: `P : P1ScoreLocal' q N d`, Assumptions A-B(B1) with `2β = P.s`, `|s_a| ≤ C(1+|ω|)^{-γ_a}`, `γ_a ≥ 0`; `Pat` a periodic
pattern with `|det B| = p` points per cell, distinct modulo `Λ`; `D` bounded, `|∂D| = 0`, nonempty interior; the design is
`T_h = {h(x_r+λ)} ∩ D`, `h → 0`, and `n = K n` is its number of points.
* `hf`: `f(ω) = c_f|ω|^{-2β}{1+o(1)}`; `hσ`: `s_a(ω) = |ω|^{-γ_a}{σ_a(ω/|ω|)+o(1)}` for `a = j, k` (the continuity of `σ_a`
  is not needed); `hjk`: `γ_j + γ_k < d`.
Conclusions:
1. `n ∼ |D|h^{-d}`;
2. `κ_{jk}` is well defined: the traces are real, the integrand is integrable on `C_Λ`;
3. `n^{-(1-(γ_j+γ_k)/d)}Ĩ^per_{h,jk} → κ_{jk}`;
4. if `γ_j, γ_k < d/2` and the assumptions of `thm:gdperiodic` hold ((B2) at the truth, `γ_a ≤ d/2`, Assumption C for `Ĩ^per_h`),
   `n^{-(1-(γ_j+γ_k)/d)}I_{h,jk} → κ_{jk}`, with `I_h` the Fisher information of the data. -/
theorem prop_gdpattern_paper_56n (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) (hp : |Pat.B.det| = p)
    {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
    {cf : ℝ} (hcf : 0 < cf)
    (hf : Tendsto (fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω) * ‖ω‖ ^ P.s) (Bornology.cobounded E) (𝓝 cf))
    {σ : Fin q → E → ℝ} {j k : Fin q}
    (hσ : ∀ a ∈ ({j, k} : Set (Fin q)), Tendsto (fun ω : E => ‖ω‖ ^ P.γ a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) -
      σ a (‖ω‖⁻¹ • ω)) (Bornology.cobounded E) (𝓝 0))
    (hjk : P.γ j + P.γ k < d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n i, x n i = WithLp.toLp 2 (Pat.tpt (h n) (r n i) (lam n i)))
    (hxD : ∀ n i, x n i ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ i, r n i = r₀ ∧ lam n i = l) :
    let vD : ℝ := (volume (closure Dd)).toReal
    let Ip : ℕ → Fin q → Fin q → ℝ := fun n a b => Pat.Iper vD (h n) P.f0L P.g0L a b
    let κ : ℝ := kappa_56n Pat vD P.s (P.γ j) (P.γ k) (σ j) (σ k)
    Tendsto (fun n => (K n : ℝ) * h n ^ d) atTop (𝓝 vD) ∧
    ((∀ w, (trInf_56n Pat P.s (P.γ j) (P.γ k) (σ j) (σ k) w).im = 0) ∧
      IntegrableOn (fun w => (trInf_56n Pat P.s (P.γ j) (P.γ k) (σ j) (σ k) w).re) (Pat.cell 1)) ∧
    Tendsto (fun n => (K n : ℝ) ^ (-(1 - (P.γ j + P.γ k) / d)) * Ip n j k) atTop (𝓝 κ) ∧
    (2 * P.γ j < d → 2 * P.γ k < d → (∀ n, h n ≤ 1) → (∀ a, 2 * P.γ a ≤ d) →
      ∀ CB : ℝ, 0 ≤ CB →
      (∀ y : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) y) →
      (∀ y : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) y‖ ≤
        CB * (1 + ‖y‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 y)) →
      (∀ a, ∀ y : E, DifferentiableAt ℝ
        (fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y)) y) →
      (∀ a, ∀ y : E, ‖fderiv ℝ (fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y)) y‖ ≤
        CB * wN (P.γ a) ‖y‖ * (1 + ‖y‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 y)) →
      (∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a,
        cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤ Ip n a a) →
      ∀ Γ : Matrix (Fin q) (Fin q) ℝ, Γ.PosDef →
      (∀ a b, Tendsto (fun n => Ip n a a ^ (-(1 : ℝ) / 2) * Ip n a b * Ip n b b ^ (-(1 : ℝ) / 2)) atTop
        (𝓝 (Γ a b))) →
      Tendsto (fun n => (K n : ℝ) ^ (-(1 - (P.γ j + P.γ k) / d)) * (Pe).Iθ K x hx n j k) atTop (𝓝 κ)) := by
  intro vD Ip κ
  have hvD : 0 < vD := P1ScoreFamily.vol_closure_pos_of_interior hDb hDi
  have hcount := pattern_count_56n Pat hp hDb hfr K x hx h hh hh0 r lam hxe hxD hfull
  set Dr := P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  have hθ0 : P.θ0 ∈ Θ := mem_of_mem_nhds hΘ
  obtain ⟨εm, hεm, hmarg⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU hθ0
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => hmarg θ hθ θ (by simpa using hεm)
  have hℓ0 : (Pe).ℓ (Pe).θ0 (Pe).η0 = P.ℓ P.θ0 P.η0 := funext (P.ret_ℓ_eq Dr hR (hΘW hθ0))
  have hfR : (Pe).f0R = P.f0L := P.ret_f0R Dr hR
  have hgR : (Pe).g0R = P.g0L := P.ret_g0R Dr hR
  have hsc : ∀ a y, (Pe).sc a y = P.Dℓ P.θ0 P.η0 y (Pi.single a 1) := fun a y => ret_sc_q P Dr hR a y
  -- the first statement for any two indices among `j, k`
  have hlim : ∀ a ∈ ({j, k} : Set (Fin q)), ∀ b ∈ ({j, k} : Set (Fin q)), P.γ a + P.γ b < d →
      IntegrableOn (fun w => (trInf_56n Pat P.s (P.γ a) (P.γ b) (σ a) (σ b) w).re) (Pat.cell 1) ∧
      Tendsto (fun n => (K n : ℝ) ^ (-(1 - (P.γ a + P.γ b) / d)) * Ip n a b) atTop
        (𝓝 (kappa_56n Pat vD P.s (P.γ a) (P.γ b) (σ a) (σ b))) := fun a ha b hb hab =>
    Iper_pattern_tendsto_56n hd Pat hD hvD (f := P.f0L)
      (sc := fun a v => P.Dℓ P.θ0 P.η0 (WithLp.toLp 2 v) (Pi.single a 1)) (g := P.g0L) (fun _ _ => rfl)
      (hfR ▸ (Pe).measurable_f0R) (fun c => hgR ▸ (Pe).measurable_g0R c) (fun _ => Real.exp_pos _) (C0 := P.C0)
      (Cs := P.Cℓ + 1) P.s_gt P.γ_nonneg (by linarith [P.Cℓ_nonneg]) (fun ξ => P.hi _)
      (fun c ξ => by
        refine (P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem c _).trans ?_
        unfold wN; rw [abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      hcf hf (fun c hc => hσ c (by
        rcases hc with rfl | hc
        · exact ha
        · rw [mem_singleton_iff] at hc; subst hc; exact hb)) hab hh hh0 hcount
  have hjm : j ∈ ({j, k} : Set (Fin q)) := by simp
  have hkm : k ∈ ({j, k} : Set (Fin q)) := by simp
  refine ⟨hcount, ⟨fun w => trInf_im_56n Pat _ _ _ _ _ w, (hlim j hjm k hkm hjk).1⟩, (hlim j hjm k hkm hjk).2, ?_⟩
  intro hj2 hk2 hh1 hγd CB hCB hdf hbf hdg hbg hC Γ hΓ hW
  have hgfun : ∀ a, (fun y => (Pe).sc a y * Real.exp ((Pe).ℓ (Pe).θ0 (Pe).η0 y)) =
      fun y => P.Dℓ P.θ0 P.η0 y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 y) := fun a => by
    funext y; rw [hsc, hℓ0]
  obtain ⟨hconv, -⟩ := (Pe).cor_verify_b_periodic_paper_ev hd Pat hD hDb hfr hDi hCB
    (by rw [hℓ0]; exact hdf) (by rw [hℓ0]; exact hbf)
    (fun a => by rw [hgfun a]; exact hdg a) (fun a => by rw [hgfun a, hℓ0]; exact hbg a) (fun a => hγd a) K x hx h
    hh hh1 hh0 r lam hxe hxD hfull (by rw [hfR, hgR]; exact hC) hΓ (by rw [hfR, hgR]; exact hW) Θ Dd
    ((Pe).fieldO K x hx Dd) (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx)
    (P1ScoreFamily.klM' (Pe) K x hx)
  rw [hfR, hgR] at hconv
  have hevpos : ∀ᶠ n in atTop, ∀ a, 0 < Ip n a a := by
    obtain ⟨cA, hcA, hCev⟩ := hC
    filter_upwards [hCev] with n hn a
    exact lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hn a)
  have hKpos : ∀ᶠ n in atTop, (0 : ℝ) < K n := by
    filter_upwards [hcount.eventually (lt_mem_nhds hvD)] with n hn
    exact pos_of_mul_pos_left hn (pow_nonneg (hh n).le _)
  have e2 : ∀ a, P.γ a + P.γ a = 2 * P.γ a := fun a => (two_mul _).symm
  have hjj := (hlim j hjm j hjm (by linarith)).2
  have hkk := (hlim k hkm k hkm (by linarith)).2
  rw [e2] at hjj hkk
  refine prop_gdpattern_info (Jjk := fun n => Ip n j k) (Jjj := fun n => Ip n j j) (Jkk := fun n => Ip n k k) hKpos
    (hevpos.mono fun n hn => hn j) (hevpos.mono fun n hn => hn k) hjj hkk (hlim j hjm k hkm hjk).2 ?_
  have h0 := (hconv j k).sub (hW j k)
  rw [sub_self] at h0
  refine h0.congr' (hevpos.mono fun n hn => ?_)
  have e : ∀ a, Ip n a a ^ (-(1 : ℝ) / 2) = (Real.sqrt (Ip n a a))⁻¹ := fun a => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hn a).le]; congr 1; ring
  have key : ∀ X Y : ℝ, Ip n j j ^ (-(1 : ℝ) / 2) * X * Ip n k k ^ (-(1 : ℝ) / 2) -
      Ip n j j ^ (-(1 : ℝ) / 2) * Y * Ip n k k ^ (-(1 : ℝ) / 2) = (X - Y) / Real.sqrt (Ip n j j * Ip n k k) := fun X Y => by
    rw [Real.sqrt_mul (hn j).le, e, e, div_eq_mul_inv (X - Y), mul_inv]; ring
  exact key _ _

end Main

end P1ScoreLocal'

end MLEJets.Bridge
