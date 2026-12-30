import MLEJets.GridTaper.FarGridCube
import MLEJets.GridTaper.FarSepGrid
import MLEJets.FarBracketsGrid
import MLEJets.Bridge.FarUBlocks
import GaussianLean.Tapers.GridSpecCov

/-!
# `FarBlockData` on grids (`cor:far`(a), assembly)

Per cube `Q` with centre density `f_Q` and fold-level bracket `e^{-δ₁}(f_Q)_h ≤ (f_θ)_h ≤ e^{δ₁}(f_Q)_h` for
`θ ∈ Q` (from `lem:far-brackets`(i)–(ii), `fold_bracket_of_pointwise`), take
`Sm Q = e^{-δ₁}Σ[f_Q]`, `Ssig Q = Σ[e^{δ₁} f_Q]`, `Sn Q = 0`, `δ = 2δ₁`, `δ' = δ₁`,
`xp Q = log((e^{δ₁}f_Q)_h/f_{0,h})`, `xc Q = log(f_{Q,h}/f_{0,h})` (so `xp - xc = δ₁`),
`𝒦 = bandPts d s (π/(2h)) H` both for the blocks (`farGrid_split_band`, `g = e^{δ₁}f_Q`) and for the separation
(`far_sep_grid_band` at `f_Q`, `b = 1/L²`). The upper bracket `e^{δ₁}f_Q` is in the class (constants `c, Ce, A`)
whenever `0 ≤ δ₁ ≤ 1`; this replaces `f⁺_Q = f_Q e^{aX}` (whose sup-norm weight `X` is not differentiable)
by the folded comparison `(f_Q e^{aX})_h ≤ e^{δ₁}(f_Q)_h` of `far_brackets_ii`.

* `farBlockData_grid`: the `FarBlockData` at one `h`.
* `fold_bracket_of_pointwise`: the fold-level bracket from the pointwise one (`far_brackets_ii`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.FarGrid
open MeasureTheory Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Taper Real

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ)

/-- `Σ[r g] = r Σ[g]`. -/
lemma covMat_const_mul {ι : Type*} [Fintype ι] (t : ι → Fin d → ℝ) (r : ℝ) (g : (Fin d → ℝ) → ℝ) :
    covMat volume B t (fun η => r * g η) = r • covMat volume B t g := by
  ext i j
  simp only [covMat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [← integral_const_mul]
  congr 1; ext ω; ring

lemma foldSum_const_mul (h r : ℝ) (g : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    foldSum h (fun η => r * g η) ω = r * foldSum h g ω := by
  unfold foldSum; exact tsum_mul_left

lemma logRatioFold_exp_mul {h δ : ℝ} {f f₀ : (Fin d → ℝ) → ℝ} {ω : E} (hf : 0 < foldE h f ω)
    (hf₀ : 0 < foldE h f₀ ω) :
    logRatioFold h (fun η => exp δ * f η) f₀ ω = δ + logRatioFold h f f₀ ω := by
  have hf' : 0 < foldSum h f (WithLp.ofLp ω) := hf
  have hf₀' : 0 < foldSum h f₀ (WithLp.ofLp ω) := hf₀
  unfold logRatioFold foldE
  rw [foldSum_const_mul, mul_div_assoc, log_mul (exp_pos _).ne' (div_pos hf' hf₀').ne', log_exp]

/-- `Σ[g] ≻ 0` on an injective grid design for `g` in the two-sided class bounds. -/
lemma gridSig_posDef {c C s h : ℝ} (hc : 0 < c) (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1)
    (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j) {n : ℕ} {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    {g : (Fin d → ℝ) → ℝ} (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ g η) (hhi : ∀ η, g η ≤ C * (1 + ‖η‖) ^ (-s))
    (hmeas : Measurable g) (hev : ∀ η, g (-η) = g η) : (gridSig B h m g).PosDef := by
  have hg := foldDens_of_bounds hc hlo hhi hs hmeas hev hh hh1
  rw [gridSig, ← specCov_grid_eq_covMat B hh hBdot m hg]
  exact specCov_grid_posDef hh (fun ω => foldSum_pos hc hlo hhi hs hh _) hg.integrableOn_foldE hm

/-- The upper bracket `e^{δ₁} f` stays in the class, constants `(c, Ce, A)`, for `0 ≤ δ₁ ≤ 1`. -/
lemma InFarClass.exp_mul {c C A s δ₁ : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : InFarClass c C A s f) (hc : 0 ≤ c)
    (hδ0 : 0 ≤ δ₁) (hδ1 : δ₁ ≤ 1) : InFarClass c (C * exp 1) A s (fun η => exp δ₁ * f η) := by
  obtain ⟨hs, hlo, hhi, hmeas, hev, f', hd, hd'⟩ := hf
  have h1 : 1 ≤ exp δ₁ := one_le_exp hδ0
  have h2 : exp δ₁ ≤ exp 1 := exp_le_exp.2 hδ1
  refine ⟨hs, fun η => ?_, fun η => ?_, measurable_const.mul hmeas, fun η => by simp only [hev], fun y => exp δ₁ • f' y,
    fun y hy => (hd y hy).const_mul _, fun y hy => ?_⟩
  · have := hlo η
    have h0 : 0 ≤ f η := le_trans (by positivity) this
    nlinarith
  · have := hhi η
    have h0 : 0 ≤ f η := le_trans (mul_nonneg hc (by positivity)) (hlo η)
    have hC : 0 ≤ C * (1 + ‖η‖) ^ (-s) := h0.trans this
    calc exp δ₁ * f η ≤ exp 1 * (C * (1 + ‖η‖) ^ (-s)) := mul_le_mul h2 this h0 (exp_pos _).le
      _ = C * exp 1 * (1 + ‖η‖) ^ (-s) := by ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    calc exp δ₁ * ‖f' y‖ ≤ exp δ₁ * (A * wEnv 1 y * f y) := by gcongr; exact hd' y hy
      _ = A * wEnv 1 y * (exp δ₁ * f y) := by ring

lemma InFarClass.mono_C {c C C' A s : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : InFarClass c C A s f) (hCC : C ≤ C') :
    InFarClass c C' A s f := by
  obtain ⟨hs, hlo, hhi, hrest⟩ := hf
  exact ⟨hs, hlo, fun η => (hhi η).trans (by gcongr), hrest⟩

lemma posSemidef_sub_inv_smul {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℝ} {a : ℝ} (ha : 0 < a)
    (hP : (a • X - Y).PosSemidef) : (X - a⁻¹ • Y).PosSemidef := by
  have := hP.smul (inv_pos.2 ha).le
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at this

lemma foldSum_mono {h : ℝ} {g₁ g₂ : (Fin d → ℝ) → ℝ} (hle : ∀ η, g₁ η ≤ g₂ η) {ω : Fin d → ℝ}
    (hs₁ : Summable fun q : Fin d → ℤ => g₁ (ω + (2 * π / h) • intVec q))
    (hs₂ : Summable fun q : Fin d → ℤ => g₂ (ω + (2 * π / h) • intVec q)) : foldSum h g₁ ω ≤ foldSum h g₂ ω :=
  hs₁.tsum_le_tsum (fun q => hle _) hs₂

/-- `e^{b X(η)} = e^b (1+|η|_∞)^b`. -/
lemma exp_mul_brX (b : ℝ) (η : Fin d → ℝ) : exp (b * brX η) = exp b * (1 + ‖η‖) ^ b :=
  exp_mul_one_add_log b ‖η‖ (norm_nonneg η)

/-- **`lem:far-brackets`(ii), fold-level bracket**: if `f_Q e^{-aX} ≤ f_θ ≤ f_Q e^{aX}` pointwise
(`far_brackets_i_pointwise`) and `f_Q` is in the two-sided bounds, then
`e^{-δ₁}(f_Q)_h ≤ (f_θ)_h ≤ e^{δ₁}(f_Q)_h` everywhere with `δ₁ = C_p a log(1/h)`
(`far_brackets_ii` with `f⁻ = f_Q e^{-aX}`, constants `c e^{-a}`, exponent `s + a`). -/
theorem fold_bracket_of_pointwise {fQ fθ : (Fin d → ℝ) → ℝ} {c C s η₀ ε₀ a h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ fQ η) (hhi : ∀ η, fQ η ≤ C * (1 + ‖η‖) ^ (-s))
    (ha : 0 ≤ a) (haη : 2 * a ≤ η₀) (hε₀ : 0 < ε₀) (hs : (d : ℝ) < s - η₀ - 2 * ε₀) (hh : 0 < h)
    (hL : 1 ≤ Real.log (1 / h))
    (hθlo : ∀ η, fQ η * exp (-a * brX η) ≤ fθ η) (hθhi : ∀ η, fθ η ≤ fQ η * exp (a * brX η)) (ω : Fin d → ℝ) :
    exp (-(2 * (2 + Real.log (1 + 2 * π) + max (foldBrD c C s η₀ ε₀ d) (foldBrD (c * exp (-a)) C (s + a) η₀ ε₀ d))
        * a * Real.log (1 / h))) * foldSum h fQ ω ≤ foldSum h fθ ω ∧
      foldSum h fθ ω ≤ exp (2 * (2 + Real.log (1 + 2 * π) + max (foldBrD c C s η₀ ε₀ d)
        (foldBrD (c * exp (-a)) C (s + a) η₀ ε₀ d)) * a * Real.log (1 / h)) * foldSum h fQ ω := by
  have hf0 : ∀ η, 0 ≤ fQ η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hη₀ : 0 ≤ η₀ := by linarith
  set fm : (Fin d → ℝ) → ℝ := fun η => fQ η * exp (-a * brX η)
  set fp : (Fin d → ℝ) → ℝ := fun η => fQ η * exp (a * brX η)
  have hpow : ∀ (η : Fin d → ℝ) (x y : ℝ), (1 + ‖η‖) ^ x * (1 + ‖η‖) ^ y = (1 + ‖η‖) ^ (x + y) := fun η x y =>
    (rpow_add (by positivity) _ _).symm
  have hlom : ∀ η, c * exp (-a) * (1 + ‖η‖) ^ (-(s + a)) ≤ fm η := by
    intro η
    simp only [fm]
    rw [exp_mul_brX]
    calc c * exp (-a) * (1 + ‖η‖) ^ (-(s + a)) = c * (1 + ‖η‖) ^ (-s) * (exp (-a) * (1 + ‖η‖) ^ (-a)) := by
          rw [show -(s + a) = -s + -a by ring, ← hpow]; ring
      _ ≤ fQ η * (exp (-a) * (1 + ‖η‖) ^ (-a)) := by gcongr; exact hlo η
  have hhim : ∀ η, fm η ≤ C * (1 + ‖η‖) ^ (-(s + a)) := by
    intro η
    simp only [fm]
    rw [exp_mul_brX]
    have h1 : exp (-a) ≤ 1 := exp_le_one_iff.2 (by linarith)
    calc fQ η * (exp (-a) * (1 + ‖η‖) ^ (-a)) ≤ C * (1 + ‖η‖) ^ (-s) * (1 * (1 + ‖η‖) ^ (-a)) := by
          gcongr; exact hhi η
      _ = C * (1 + ‖η‖) ^ (-(s + a)) := by rw [show -(s + a) = -s + -a by ring, ← hpow]; ring
  have hphi : ∀ η, fp η ≤ C * exp a * (1 + ‖η‖) ^ (-(s - a)) := by
    intro η
    simp only [fp]
    rw [exp_mul_brX]
    calc fQ η * (exp a * (1 + ‖η‖) ^ a) ≤ C * (1 + ‖η‖) ^ (-s) * (exp a * (1 + ‖η‖) ^ a) := by
          gcongr; exact hhi η
      _ = C * exp a * (1 + ‖η‖) ^ (-(s - a)) := by rw [show -(s - a) = -s + a by ring, ← hpow]; ring
  have hfm0 : ∀ η, 0 ≤ fm η := fun η => mul_nonneg (hf0 η) (exp_pos _).le
  have hfp0 : ∀ η, 0 ≤ fp η := fun η => mul_nonneg (hf0 η) (exp_pos _).le
  have hθ0 : ∀ η, 0 ≤ fθ η := fun η => (hfm0 η).trans (hθlo η)
  have hsa : (d : ℝ) < s - a := by linarith
  have hsp : (d : ℝ) < s + a := by linarith
  have hsθ := summable_fold_of_le hh hsa hθ0 (fun η => (hθhi η).trans (hphi η)) ω
  have hsp' := summable_fold_of_le hh hsa hfp0 hphi ω
  have hsm' := summable_fold_of_le hh hsp hfm0 hhim ω
  have hB := far_brackets_ii (fm := fm) (a := a) hc (by positivity) hlo hhi hlom hhim (fun η => rfl) ha haη hε₀ hs
    (by linarith) hh hL ω
  simp only at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hmθ := foldSum_mono hθlo hsm' hsθ
  have hθp := foldSum_mono hθhi hsθ hsp'
  constructor
  · rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    calc foldSum h fQ ω ≤ foldSum h fp ω := hB2
      _ ≤ _ * foldSum h fm ω := hB1
      _ ≤ _ := by gcongr
  · exact hθp.trans hB3

open scoped Classical in
/-- **`FarBlockData` on grids at one `h`** (`cor:far`(a), assembly of far-H1/H2/H3). Constants: `Cs, Cd, h₀` of
`farGrid_split_band` (class `(c, Ce, A)`) and `C₀, c', C', L_g, r` of `far_sep_grid_band`, depending only on
`d, c, C, s_±, A, χ, M`. Inputs at `h`: the spacing `s` of `𝒦 = (sℤ^d) ∩ B_h ∩ H` small (the four conditions),
`ε ≤ 1/20`, the injective grid design with `χ = 0` off it, `f₀` in the class; the cubes covering `Θfar`, the
densities `f_θ` (`FoldDens`), centres `f_Q` in the class, the fold-level brackets with `0 ≤ δ₁ ≤ 1`, the band
condition `eq:far-bandgrid` at `a = 0` at every centre with `b = 1/L²` and the smallness `C'(s/K + 4L_g h s) ≤
½(2/π)^d c_b/L²`. Output: `FarBlockData` with `c₀ = ½c'(2/π)^d c_b`, `δ = 2δ₁`, `δ' = δ₁`, `ε' = 0`. -/
theorem farBlockData_grid (hd : 0 < d) {c C sm sp A : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hsm : (d : ℝ) < sm)
    (hA : 0 ≤ A) {χ : E → ℝ} (hχt : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ Cs, 0 ≤ Cs ∧ ∃ Cd, 0 ≤ Cd ∧ ∃ h0 > 0, ∃ C₀ c' C' Lg r : ℝ, 0 < C₀ ∧ 0 < c' ∧ 0 ≤ C' ∧ 0 ≤ Lg ∧ 0 < r ∧
      ∀ h : ℝ, 0 < h → h ≤ h0 → h ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ π / (2 * h) / C₀ → √d * s / 2 ≤ r / h →
      Lg * h * (√d * s / 2) ≤ 1 / 2 → ∀ (H : Set E) (u : E), HalfSpaceLike H u → ∀ ε : ℝ,
      ε = Cd * h + 2 * ((1 + Cd * h) * (Cs * s ^ (-M) + Cs * (bandPts d s (π / (2 * h)) H).card * h ^ M)) →
      ε ≤ 1 / 20 →
      ∀ {n : ℕ} (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j) {m : Fin n → Fin d → ℤ} (_hm : Function.Injective m)
      (_hχ : ∀ q, q ∉ Set.range m → χ (h • zE q) = 0) (f₀ : (Fin d → ℝ) → ℝ) (s₀ : ℝ),
      sm ≤ s₀ → s₀ ≤ sp → InFarClass c C A s₀ f₀ →
      ∀ {Θ ι : Type*} [Fintype ι] [Nonempty ι] (Θfar : Set Θ) (cube : ι → Set Θ),
      (∀ θ ∈ Θfar, ∃ Q, θ ∈ cube Q) → ∀ (fθ : Θ → (Fin d → ℝ) → ℝ), (∀ θ, FoldDens h (fθ θ)) →
      ∀ (fQ : ι → (Fin d → ℝ) → ℝ) (sQ : ι → ℝ), (∀ Q, sm ≤ sQ Q ∧ sQ Q ≤ sp ∧ InFarClass c C A (sQ Q) (fQ Q)) →
      ∀ δ₁ : ℝ, 0 ≤ δ₁ → δ₁ ≤ 1 →
      (∀ Q, ∀ θ ∈ cube Q, ∀ ω, exp (-δ₁) * foldSum h (fQ Q) ω ≤ foldSum h (fθ θ) ω ∧
        foldSum h (fθ θ) ω ≤ exp δ₁ * foldSum h (fQ Q) ω) →
      ∀ cb Lsc : ℝ, (∀ Q, cb * (1 / Lsc ^ 2) ≤
        h ^ d * ∫ ω in closedAnnulus (π / (4 * h)) (π / (2 * h)), min (logRatioFold h (fQ Q) f₀ ω ^ 2) 1) →
      C' * (s / (π / (2 * h)) + 4 * (Lg * h) * s) ≤ (2 / π) ^ d * (cb * (1 / Lsc ^ 2)) / 2 →
      ∃ Bd : MLEJets.FarBlocks.FarBlockData Θ ι E (c' * (2 / π) ^ d * cb / 2) (gridSig B h m f₀)
          (fun θ => gridSig B h m (fθ θ)) Θfar,
        Bd.s = Finset.univ ∧ Bd.K = bandPts d s (π / (2 * h)) H ∧ Bd.δ = 2 * δ₁ ∧ Bd.δ' = δ₁ ∧ Bd.ε = ε ∧
          Bd.ε' = 0 ∧ Bd.L = Lsc := by
  have hC : 0 ≤ C := hc.le.trans hcC
  have hCe : C ≤ C * exp 1 := le_mul_of_one_le_right hC (one_le_exp zero_le_one)
  obtain ⟨Cs, hCs, Cd, hCd, h0, hh0, HB⟩ := farGrid_split_band B hc (hcC.trans hCe) hsm hA hχt hne hM
  obtain ⟨C₀, cm, Cm, c', C', Lg, r, hC₀, hcm, hCm, hc', hC', hL, hr, HS⟩ := far_sep_grid_band (d := d) hd hA
  refine ⟨Cs, hCs, Cd, hCd, h0, hh0, C₀, c', C', Lg, r, hC₀, hc', hC', hL, hr, fun h hh hh0' hh1 s hs hsK hsr hsL
    H u hH ε hε hε20 n hBdot m hm hχ f₀ s₀ hs₀1 hs₀2 hf₀ Θ ι _ _ Θfar cube hcover fθ hfθ fQ sQ hfQ δ₁ hδ0 hδ1 hbr
    cb Lsc hband hsmall => ?_⟩
  set K := bandPts d s (π / (2 * h)) H
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  obtain ⟨hsd₀, lo₀, hi₀, meas₀, ev₀, f₀', d₀, d₀'⟩ := hf₀
  have hcube : ∀ Q, ∃ bp bm : GaussianLean.FarBlock (gridSig B h m f₀) (gridSig B h m (fun η => exp δ₁ * fQ Q η))
      0 ε 0, (∀ i, bp.d₀ i ≤ Real.exp 1 * bp.dg i) ∧ (∀ j, bm.dg j ≤ Real.exp (-1) * bm.d₀ j) ∧
      ∃ (kp : Fin bp.m → E) (km : Fin bm.m → E), (∀ i, kp i ∈ K) ∧ (∀ j, km j ∈ K) ∧
        (∀ k ∈ K, (Finset.univ.filter fun i => kp i = k).card + (Finset.univ.filter fun j => km j = k).card = 2) ∧
        ∀ i, Real.log (bp.dg i / bp.d₀ i) = logRatioFold h (fun η => exp δ₁ * fQ Q η) f₀ (kp i) := by
    intro Q
    obtain ⟨hs1, hs2, hfQc⟩ := hfQ Q
    obtain ⟨-, glo, ghi, gmeas, gev, g', gd, gd'⟩ := InFarClass.exp_mul hfQc hc.le hδ0 hδ1
    exact HB h hh hh0' hh1 s hs H u hH ε hε (by linarith) hBdot hm hχ f₀ _ f₀' g' s₀ (sQ Q) hs₀1 hs₀2 hs1 hs2
      lo₀ (fun η => (hi₀ η).trans (by gcongr)) meas₀ ev₀ d₀ d₀' glo ghi gmeas gev gd gd'
  choose bp bm hplus hminus kp km hkp hkm hcard hx using hcube
  obtain ⟨-, -, HS3⟩ := HS H u hH h s hh (by linarith [pi_gt_three]) hs hsK hsr hsL
  have hsep : ∀ Q, c' * (2 / π) ^ d * cb / 2 * (2 * K.card) / Lsc ^ 2 ≤
      ∑ k ∈ K, min (logRatioFold h (fQ Q) f₀ k ^ 2) 1 := by
    intro Q
    have := HS3 c C (sQ Q) s₀ cb (1 / Lsc ^ 2) (fQ Q) f₀ hc (hfQ Q).2.2
      ⟨hsd₀, lo₀, hi₀, meas₀, ev₀, f₀', d₀, d₀'⟩ (hband Q) hsmall
    rw [bandPts_card hs.ne', sum_bandPts hs.ne']
    refine le_trans (le_of_eq ?_) this
    ring
  have hpos₀ : ∀ k : E, 0 < foldE h f₀ k := fun k => foldSum_pos hc lo₀ hi₀ hsd₀ hh _
  have hposQ : ∀ Q (k : E), 0 < foldE h (fQ Q) k := fun Q k =>
    foldSum_pos hc (hfQ Q).2.2.2.1 (hfQ Q).2.2.2.2.1 (hfQ Q).2.2.1 hh _
  have hgrid := grid_pairing_mem B hh hBdot m (t := fun i => h • intVec (m i)) (fun _ => rfl)
  have hFDQ : ∀ Q, FoldDens h (fQ Q) := fun Q =>
    foldDens_of_bounds hc (hfQ Q).2.2.2.1 (hfQ Q).2.2.2.2.1 (hfQ Q).2.2.1 (hfQ Q).2.2.2.2.2.1
      (hfQ Q).2.2.2.2.2.2.1 hh hh1
  refine ⟨{ s := Finset.univ
            hs := Finset.univ_nonempty
            cube := cube
            hcover := fun θ hθ => (hcover θ hθ).elim fun Q hQ => ⟨Q, Finset.mem_univ _, hQ⟩
            Sm := fun Q => exp (-δ₁) • gridSig B h m (fQ Q)
            Ssig := fun Q => gridSig B h m (fun η => exp δ₁ * fQ Q η)
            Sn := fun _ => 0
            hSm := fun Q => ?_
            hSp := fun Q => ?_
            δ := 2 * δ₁
            δ' := δ₁
            ε := ε
            ε' := 0
            L := Lsc
            hδ0 := by positivity
            h0 := hε0
            h0' := le_rfl
            hε := by linarith
            hbr1 := fun Q _ θ hθ => ?_
            hbr2 := fun Q _ θ hθ => ?_
            hbrδ := fun Q _ => ?_
            K := K
            xp := fun Q k => logRatioFold h (fun η => exp δ₁ * fQ Q η) f₀ k
            xc := fun Q k => logRatioFold h (fQ Q) f₀ k
            hδ' := fun Q _ k _ => ?_
            hsep := fun Q _ => hsep Q
            bp := bp
            bm := bm
            hplus := fun Q _ => hplus Q
            hminus := fun Q _ => hminus Q
            kp := kp
            km := km
            hkp := fun Q _ => hkp Q
            hkm := fun Q _ => hkm Q
            hcard := fun Q _ k hk => by convert hcard Q k hk
            hx := fun Q _ => hx Q }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, hlo, hhi, hmeas, hev, -⟩ := (hfQ Q).2.2
    exact (gridSig_posDef B hc (hfQ Q).2.2.1 hh hh1 hBdot hm hlo hhi hmeas hev).smul (exp_pos _)
  · obtain ⟨_, hlo, hhi, hmeas, hev, -⟩ := InFarClass.exp_mul (hfQ Q).2.2 hc.le hδ0 hδ1
    simpa using gridSig_posDef B hc (hfQ Q).2.2.1 hh hh1 hBdot hm hlo hhi hmeas hev
  · -- (FR1) lower: `e^{δ₁}Σ[f_θ] - Σ[f_Q] ≥ 0`
    have hP := covMat_posSemidef_of_foldSum_le B _ hh (exp_pos δ₁).le hgrid (hFDQ Q).integrable
      (hfθ θ).integrable (hFDQ Q).measurable (hfθ θ).measurable (hFDQ Q).nonneg (hfθ θ).nonneg (hFDQ Q).summable
      (hfθ θ).summable fun ω => by
        have := (hbr Q θ hθ ω).1
        rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at this
        exact this
    have := posSemidef_sub_inv_smul (exp_pos δ₁) hP
    rwa [← exp_neg] at this
  · -- (FR1) upper: `e^{δ₁}Σ[f_Q] - Σ[f_θ] ≥ 0`
    have hP := covMat_posSemidef_of_foldSum_le B _ hh (exp_pos δ₁).le hgrid (hfθ θ).integrable
      (hFDQ Q).integrable (hfθ θ).measurable (hFDQ Q).measurable (hfθ θ).nonneg (hFDQ Q).nonneg (hfθ θ).summable
      (hFDQ Q).summable fun ω => (hbr Q θ hθ ω).2
    simpa only [gridSig, covMat_const_mul, add_zero] using hP
  · -- `e^{2δ₁}Sm - Ssig = 0`
    have e : exp (2 * δ₁) • exp (-δ₁) • gridSig B h m (fQ Q) - (gridSig B h m (fun η => exp δ₁ * fQ Q η) + 0) = 0 := by
      simp only [gridSig]
      rw [covMat_const_mul, add_zero, smul_smul, ← exp_add]
      ring_nf; exact sub_self _
    convert (PosSemidef.zero : PosSemidef (0 : Matrix (Fin n) (Fin n) ℝ)) using 1
  · rw [logRatioFold_exp_mul (hposQ Q k) (hpos₀ k)]
    rw [add_sub_cancel_right, abs_of_nonneg hδ0]

/-- **Euclidean → sup-norm glue for the class**: the paper's Euclidean bounds `c(1+|ω|₂)^{-s} ≤ f ≤ C(1+|ω|₂)^{-s}`
and `|∇f(ω)|₂ ≤ A(1+|ω|₂)^{-1}f(ω)` (`ω ≠ 0`, `f` read on `EuclideanSpace`) give `InFarClass` with constants
`c K^{-s}, C, AK`, `K = max 1 √d` (`supBounds_of_euclid`; the gradient through `toLp`, `|v|₂ ≤ √d|v|_∞`). -/
theorem inFarClass_of_euclid {f : (Fin d → ℝ) → ℝ} {c C A s : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hs : (d : ℝ) < s)
    (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s)) (hmeas : Measurable f) (hev : ∀ η, f (-η) = f η)
    (fE' : E → E →L[ℝ] ℝ) (hd : ∀ y : E, y ≠ 0 → HasFDerivAt (fun x : E => f (WithLp.ofLp x)) (fE' y) y)
    (hd' : ∀ y : E, y ≠ 0 → ‖fE' y‖ ≤ A * (1 + ‖y‖)⁻¹ * f (WithLp.ofLp y)) :
    InFarClass (c * (max 1 √d) ^ (-s)) C (A * max 1 √d) s f := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  obtain ⟨hlo', hhi'⟩ := supBounds_of_euclid hc hs0 hlo hhi
  set T : (Fin d → ℝ) →L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hT : ∀ x, T x = WithLp.toLp 2 x := fun x => rfl
  have hTn : ‖T‖ ≤ max 1 √d := T.opNorm_le_bound (by positivity) fun x => by
    rw [hT]; exact (norm_toLp_le_sqrt x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  refine ⟨hs, hlo', hhi', hmeas, hev, fun y => (fE' (WithLp.toLp 2 y)).comp T, fun y hy => ?_, fun y hy => ?_⟩
  · have hy' : (WithLp.toLp 2 y : E) ≠ 0 := fun h0 => hy (by simpa using congrArg WithLp.ofLp h0)
    have := (hd _ hy').comp y T.hasFDerivAt
    simpa [Function.comp_def, hT] using this
  · have hy' : (WithLp.toLp 2 y : E) ≠ 0 := fun h0 => hy (by simpa using congrArg WithLp.ofLp h0)
    have e1 : ‖y‖ ≤ ‖(WithLp.toLp 2 y : E)‖ := by
      simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 y : E)
    have hw : (1 + ‖(WithLp.toLp 2 y : E)‖)⁻¹ ≤ wEnv 1 y := by
      rw [wEnv, rpow_neg_one]
      exact inv_anti₀ (by positivity) (by linarith)
    calc ‖(fE' (WithLp.toLp 2 y)).comp T‖ ≤ ‖fE' (WithLp.toLp 2 y)‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (A * (1 + ‖(WithLp.toLp 2 y : E)‖)⁻¹ * f y) * max 1 √d := by
          exact mul_le_mul (by simpa using hd' _ hy') hTn (norm_nonneg _)
            (mul_nonneg (mul_nonneg hA (by positivity)) (hf0 y))
      _ ≤ (A * wEnv 1 y * f y) * max 1 √d := by
          gcongr; exact hf0 y
      _ = A * max 1 √d * wEnv 1 y * f y := by ring

/-- **The taper of `cor:far`(a)**: for an open `U` (the interior of the domain, nonempty by assumption) there is
a taper `χ ≠ 0` vanishing off `U`; if the design contains every grid point `h q ∈ U`, then `χ(hq) = 0` for every
grid point `q` outside the design (`hχ` of `farBlockData_grid`). -/
theorem exists_taper_grid {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ χ : E → ℝ, IsTaper χ ∧ (∃ x, χ x ≠ 0) ∧ ∀ (h : ℝ) {n : ℕ} (m : Fin n → Fin d → ℤ),
      (∀ q, h • zE q ∈ U → q ∈ Set.range m) → ∀ q, q ∉ Set.range m → χ (h • zE q) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨χ, hχ, hsupp, -, h1, -⟩ := GaussianLean.Taper.exists_taper x₀ hr
  refine ⟨χ, hχ, ⟨x₀, by rw [h1]; exact one_ne_zero⟩, fun h n m hdes q hq => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => hq (hdes q (hball (hsupp hmem)))

open Filter Topology in
/-- `h log(1/h)^k → 0` as `h → 0⁺`. -/
lemma tendsto_mul_log_inv_pow (k : ℕ) : Tendsto (fun h : ℝ => h * Real.log (1 / h) ^ k) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp tendsto_inv_nhdsGT_zero
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply, one_mul, add_zero, one_div]
  have : (0 : ℝ) < h := hh
  field_simp

open Filter Topology in
/-- **The smallness conditions of `farBlockData_grid` for small `h`** with the paper's spacing
`s = 2πR/L_χ`, `R = ⌈Λ²⌉`, `Λ = log(1/h)` (`cor:far` proof, "`Rh ≤ Λ^{-8}`"): eventually as `h → 0⁺`,
`s ≤ K/C₀`, `√d s/2 ≤ r/h`, `L_g h √d s/2 ≤ 1/2` and `C'(s/K + 4L_g h s) ≤ ½(2/π)^d c_b/Λ²` (`K = π/(2h)`). -/
theorem far_grid_spacing_eventually {C₀ r Lg C' cb Lχ : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r) (hLg : 0 ≤ Lg)
    (hC' : 0 ≤ C') (hcb : 0 < cb) (hLχ : 0 < Lχ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      2 * π * ⌈Real.log (1 / h) ^ 2⌉₊ / Lχ ≤ π / (2 * h) / C₀ ∧
      √d * (2 * π * ⌈Real.log (1 / h) ^ 2⌉₊ / Lχ) / 2 ≤ r / h ∧
      Lg * h * (√d * (2 * π * ⌈Real.log (1 / h) ^ 2⌉₊ / Lχ) / 2) ≤ 1 / 2 ∧
      C' * ((2 * π * ⌈Real.log (1 / h) ^ 2⌉₊ / Lχ) / (π / (2 * h)) +
        4 * (Lg * h) * (2 * π * ⌈Real.log (1 / h) ^ 2⌉₊ / Lχ)) ≤
        (2 / π) ^ d * (cb * (1 / Real.log (1 / h) ^ 2)) / 2 := by
  -- `u(h) = h(Λ² + 1)` and `v(h) = h(Λ²+1)Λ²` tend to `0`
  have hu : Tendsto (fun h : ℝ => h * Real.log (1 / h) ^ 2 + h * Real.log (1 / h) ^ 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_log_inv_pow 2).add (tendsto_mul_log_inv_pow 0)
  have hv : Tendsto (fun h : ℝ => h * Real.log (1 / h) ^ 4 + h * Real.log (1 / h) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_log_inv_pow 4).add (tendsto_mul_log_inv_pow 2)
  set A := 2 * π / Lχ with hAdef
  have hA : 0 < A := by positivity
  set κ := √d * A / 2 + 1
  have hκ : 0 < κ := by positivity
  set t1 := 1 / (4 * C₀ * A)
  set t2 := r / κ
  set t3 := 1 / (2 * (Lg * κ + 1))
  set t4 := (2 / π) ^ d * cb / 2 / (C' * A * (2 / π + 4 * Lg) + 1)
  have ht : 0 < min (min t1 t2) (min t3 t1) := by
    have : 0 < t1 := by positivity
    have : 0 < t2 := by positivity
    have : 0 < t3 := by positivity
    positivity
  have ht4 : 0 < t4 := by positivity
  filter_upwards [hu.eventually (gt_mem_nhds ht), hv.eventually (gt_mem_nhds ht4), self_mem_nhdsWithin,
    (tendsto_mul_log_inv_pow 0).eventually (gt_mem_nhds one_pos)] with h hu' hv' hh hh1
  have hh : 0 < h := hh
  set Λ := Real.log (1 / h)
  simp only [pow_zero, mul_one] at hu' hh1
  have hΛ1 : 1 < 1 / h := by rw [lt_div_iff₀ hh]; linarith
  have hΛ : 0 < Λ := Real.log_pos hΛ1
  set R : ℝ := (⌈Λ ^ 2⌉₊ : ℝ)
  have hR : R ≤ Λ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hs : 2 * π * R / Lχ = A * R := by rw [hAdef]; ring
  rw [hs]
  have hhR : h * R ≤ h * Λ ^ 2 + h := by nlinarith
  have hhRΛ : h * R * Λ ^ 2 ≤ h * Λ ^ 4 + h * Λ ^ 2 := by nlinarith [sq_nonneg Λ]
  have hm1 : h * R < t1 := lt_of_le_of_lt hhR (lt_of_lt_of_le hu' ((min_le_left _ _).trans (min_le_left _ _)))
  have hm2 : h * R < t2 := lt_of_le_of_lt hhR (lt_of_lt_of_le hu' ((min_le_left _ _).trans (min_le_right _ _)))
  have hm3 : h * R < t3 := lt_of_le_of_lt hhR (lt_of_lt_of_le hu' ((min_le_right _ _).trans (min_le_left _ _)))
  have hm4 : h * R * Λ ^ 2 < t4 := lt_of_le_of_lt hhRΛ hv'
  have hhR0 : 0 ≤ h * R := by positivity
  have hpi := pi_gt_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hC₀, le_div_iff₀ (by positivity)]
    have h1 : h * R * (4 * C₀ * A) < 1 := (lt_div_iff₀ (by positivity)).1 hm1
    have : A * R * C₀ * (2 * h) = h * R * (4 * C₀ * A) / 2 := by ring
    rw [this]; linarith
  · rw [le_div_iff₀ hh]
    have h2 : h * R * κ ≤ r := ((lt_div_iff₀ hκ).1 hm2).le
    have : √d * (A * R) / 2 * h ≤ h * R * κ := by
      have : √d * (A * R) / 2 * h = h * R * (√d * A / 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (by simp only [κ]; linarith) hhR0
    linarith
  · have h3 : h * R * (2 * (Lg * κ + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 hm3
    have : Lg * h * (√d * (A * R) / 2) ≤ Lg * κ * (h * R) := by
      have : Lg * h * (√d * (A * R) / 2) = Lg * (√d * A / 2) * (h * R) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simp only [κ]; linarith) hLg) hhR0
    nlinarith
  · set D := C' * A * (2 / π + 4 * Lg)
    have hD0 : 0 ≤ D := by positivity
    set P := (2 / π) ^ d * cb / 2
    have h4 : h * R * Λ ^ 2 * (D + 1) < P := (lt_div_iff₀ (by positivity)).1 hm4
    have e1 : C' * (A * R / (π / (2 * h)) + 4 * (Lg * h) * (A * R)) = D * (h * R) := by
      simp only [D]; field_simp
    have e2 : (2 / π) ^ d * (cb * (1 / Λ ^ 2)) / 2 = P / Λ ^ 2 := by simp only [P]; field_simp
    rw [e1, e2, le_div_iff₀ (by positivity)]
    have : 0 ≤ h * R * Λ ^ 2 := by positivity
    nlinarith

end MLEJets.FarGrid
