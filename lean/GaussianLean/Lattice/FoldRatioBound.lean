import GaussianLean.Lattice.FoldingEuclid
import GaussianLean.Lattice.FoldingGeneral
import GaussianLean.Fourier.ShellEnvelope

/-!
# Ratio of two folded densities close to each other (`lem:pc-symb`(c), value bound)

* `abs_exp_sub_one_le_mul`: `|e^x - 1| ≤ |x|e^{|x|}`;
* `abs_sub_le_of_logDeriv`: if `φ > 0` on a convex set with `‖∇φ‖ ≤ Bφ`, then
  `|φ(b) - φ(a)| ≤ B|b-a|e^{B|b-a|}φ(a)` (mean value for `log φ`);
* `foldSum_sub_le`: if `|g - f| ≤ A w_γ f` and `f` has the two-sided bound of `lem:fold`, then
  `|g_h - f_h| ≤ C' A m_γ f_h` (`lem:fold`(2) applied to `g - f`);
* `foldE_ratio_sub_one_le`: on `C_h`, `|g_h/f_h - 1| ≤ C' A (1+√d)^γ (1+|ω|)^{-γ}` (Euclidean envelope).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.FoldRatioBound

open Real MeasureTheory GaussianLean.TaperGrid

/-- `|e^x - 1| ≤ |x|e^{|x|}`. -/
lemma abs_exp_sub_one_le_mul (x : ℝ) : |exp x - 1| ≤ |x| * exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [add_one_le_exp x])]
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
    have e : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [exp_le_one_iff.2 hx])]
    have h1 := add_one_le_exp x
    have h2 := mul_le_mul_of_nonneg_left (one_le_exp (show 0 ≤ -x by linarith)) (show 0 ≤ -x by linarith)
    nlinarith

/-- **Mean value for `log φ`**: `φ > 0` on a convex `H` with `‖∇φ‖ ≤ Bφ` gives
`|φ(b) - φ(a)| ≤ B‖b - a‖e^{B‖b - a‖}φ(a)`. -/
theorem abs_sub_le_of_logDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Set V}
    (hH : Convex ℝ H) {φ : V → ℝ} {φ' : V → V →L[ℝ] ℝ} (hpos : ∀ e ∈ H, 0 < φ e)
    (hd : ∀ e ∈ H, HasFDerivAt φ (φ' e) e) {B : ℝ} (hb : ∀ e ∈ H, ‖φ' e‖ ≤ B * φ e) {a b : V}
    (ha : a ∈ H) (hb' : b ∈ H) :
    |φ b - φ a| ≤ B * ‖b - a‖ * exp (B * ‖b - a‖) * φ a := by
  have hlog : ∀ e ∈ H, HasFDerivWithinAt (fun e => Real.log (φ e)) ((φ e)⁻¹ • φ' e) H e := fun e he =>
    ((hd e he).log (hpos e he).ne').hasFDerivWithinAt
  have hB : ∀ e ∈ H, ‖(φ e)⁻¹ • φ' e‖ ≤ B := by
    intro e he
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hpos e he), inv_mul_le_iff₀ (hpos e he)]
    linarith [hb e he]
  have hmv := hH.norm_image_sub_le_of_norm_hasFDerivWithin_le hlog hB ha hb'
  rw [Real.norm_eq_abs] at hmv
  set Δ := Real.log (φ b) - Real.log (φ a)
  have hφb : φ b = φ a * exp Δ := by
    simp only [Δ, exp_sub, exp_log (hpos b hb'), exp_log (hpos a ha)]
    field_simp [(hpos a ha).ne']
  have hpa := hpos a ha
  have hBl : 0 ≤ B * ‖b - a‖ := (abs_nonneg _).trans hmv
  rw [hφb, show φ a * exp Δ - φ a = φ a * (exp Δ - 1) by ring, abs_mul, abs_of_pos hpa]
  calc φ a * |exp Δ - 1| ≤ φ a * (|Δ| * exp |Δ|) := mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_mul Δ) hpa.le
    _ ≤ φ a * (B * ‖b - a‖ * exp (B * ‖b - a‖)) := by
        gcongr
    _ = B * ‖b - a‖ * exp (B * ‖b - a‖) * φ a := by ring

variable {d : ℕ}

/-- **`lem:fold`(2) for a difference**: if `f` has the two-sided bound with `s > d` and `|g - f| ≤ A w_γ f`,
then for `0 < h ≤ 1`, `|g_h - f_h| ≤ C'A m_γ f_h` with `C' = foldGenConst c C s 0 1 d`. -/
theorem foldSum_sub_le {f g : (Fin d → ℝ) → ℝ} {c C s γ A h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hh : 0 < h) (hh1 : h ≤ 1)
    (hgf : ∀ η, |g η - f η| ≤ A * wEnv γ η * f η) (ω : Fin d → ℝ) :
    |foldSum h g ω - foldSum h f ω| ≤ foldGenConst c C s 0 1 d * A * mEnv h γ ω * foldSum h f ω := by
  have hs0 : (d : ℝ) < s - 0 := by rw [sub_zero]; exact hs
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  obtain ⟨hsd, hb⟩ := foldgen (g := fun η => g η - f η) hc hlo hhi le_rfl hs0 hh hh1
    ((foldAdmissible_wEnv (d := d) hh hγ).const_mul hA) (fun η => (Real.norm_eq_abs _).trans_le (hgf η)) ω
  obtain ⟨hsf, -⟩ := foldgen (g := f) hc hlo hhi le_rfl hs0 hh hh1 (foldAdmissible_one (d := d) (h := h))
    (fun η => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 η), one_mul]) ω
  have hsf' := hsf.of_norm
  have hsd' := hsd.of_norm
  have hsg : Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q) :=
    (hsd'.add hsf').congr fun q => by simp
  have e : foldSum h g ω - foldSum h f ω = ∑' q : Fin d → ℤ, (g (ω + (2 * π / h) • intVec q) -
      f (ω + (2 * π / h) • intVec q)) := by
    unfold foldSum; rw [hsg.tsum_sub hsf']
  rw [e, ← Real.norm_eq_abs]
  refine hb.trans_eq ?_
  ring

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On `C_h`: `m_γ(ω) ≤ (1+√d)^γ(1+|ω|)^{-γ}` (sup-norm cell distance versus Euclidean norm). -/
lemma mEnv_le_menv {h γ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) {ω : E} (hω : ω ∈ (Ch h : Set E)) :
    mEnv h γ (WithLp.ofLp ω) ≤ (1 + √d) ^ γ * ShellEnvelope.menv γ ω := by
  have hsup : ‖(WithLp.ofLp ω : Fin d → ℝ)‖ ≤ π / h :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Real.norm_eq_abs]; exact hω i
  rw [mEnv_eq_wEnv hh hsup]
  unfold wEnv ShellEnvelope.menv
  set a := ‖(WithLp.ofLp ω : Fin d → ℝ)‖
  have hn : ‖ω‖ ≤ √d * a := by
    have := norm_toLp_le_sqrt (d := d) (WithLp.ofLp ω)
    simpa using this
  have ha : 0 ≤ a := norm_nonneg _
  have hle : 1 + ‖ω‖ ≤ (1 + √d) * (1 + a) := by nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have h1 : ((1 + √d) * (1 + a)) ^ (-γ) ≤ (1 + ‖ω‖) ^ (-γ) :=
    rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  rw [mul_rpow (by positivity) (by positivity)] at h1
  have hd0 : 0 < (1 + √d) ^ γ := by positivity
  have e : (1 + a) ^ (-γ) = (1 + √d) ^ γ * ((1 + √d) ^ (-γ) * (1 + a) ^ (-γ)) := by
    rw [← mul_assoc, ← rpow_add (by positivity), add_neg_cancel, rpow_zero, one_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hd0.le

/-- **`lem:pc-symb`(c), value bound divided by `f_h`**: under the hypotheses of `foldSum_sub_le`, on `C_h`
`|g_h/f_h - 1| ≤ C'A(1+√d)^γ(1+|ω|)^{-γ}`. -/
theorem foldE_ratio_sub_one_le {f g : (Fin d → ℝ) → ℝ} {c C s γ A h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hh : 0 < h) (hh1 : h ≤ 1)
    (hgf : ∀ η, |g η - f η| ≤ A * wEnv γ η * f η) {ω : E} (hω : ω ∈ (Ch h : Set E)) :
    |foldE h g ω / foldE h f ω - 1| ≤
      foldGenConst c C s 0 1 d * A * (1 + √d) ^ γ * ShellEnvelope.menv γ ω := by
  have hF := foldSum_pos hc hlo hhi hs hh (WithLp.ofLp ω)
  have hb := foldSum_sub_le hc hlo hhi hs hγ hA hh hh1 hgf (WithLp.ofLp ω)
  have hK : 0 ≤ foldGenConst c C s 0 1 d * A := by
    have hC : 0 ≤ C := by
      have := (le_trans (by positivity) (hlo 0)).trans (hhi 0); simp at this; linarith
    unfold foldGenConst
    refine mul_nonneg (mul_nonneg zero_le_one ?_) hA
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - 0)) := tsum_nonneg fun q => by positivity
    positivity
  unfold foldE
  rw [div_sub_one hF.ne', abs_div, abs_of_pos hF, div_le_iff₀ hF]
  refine hb.trans ?_
  rw [mul_assoc (foldGenConst c C s 0 1 d * A * (1 + √d) ^ γ)]
  have := mEnv_le_menv (h := h) hh hγ hω
  calc foldGenConst c C s 0 1 d * A * mEnv h γ (WithLp.ofLp ω) * foldSum h f (WithLp.ofLp ω)
      ≤ foldGenConst c C s 0 1 d * A * ((1 + √d) ^ γ * ShellEnvelope.menv γ ω) * foldSum h f (WithLp.ofLp ω) := by
        gcongr
    _ = _ := by ring

end GaussianLean.FoldRatioBound
