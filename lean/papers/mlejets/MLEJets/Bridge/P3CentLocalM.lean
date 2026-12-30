import MLEJets.Bridge.P3CentRatio
import MLEJets.Bridge.P3InfoS
import MLEJets.AssFGrad

/-!
# `lem:pc-local`, E–G case: `LocalM` for the centred model

Paper: `supp/part3.tex`, `lem:pc-local` (E–G case) and `thm:lanS`.

* `one_le_centEnv_zero`: `M^h_a(0) ≥ 1` (`m_γ(0) = 1`, `Λ̄_h ≥ 1`).
* `centDelta_tendsto_zero`, `centDelta_log_tendsto_zero`: from the envelope system (`GridEnvSys`, clause `e3b`,
  evaluated at `ω = 0`) `Δ_{h,aa} → 0` and `Δ_{h,ββ}log(1/h) → 0` (`Λ̄_h(0) = 1 + log(1/h)`); this is the paper's
  `Δ_ββ² ≤ Ch^d` consequence of Assumption G used in `lem:pc-local`.
* `centModel_localM`: **`LocalM` for the `L²(C_h)` representation of `centModel`** (envelopes `M^h_a = centEnv`,
  `C_s = max(C_b,1)`, any radius `ρ`), from Assumptions E, F, the log-scale structure, the design and `GridEnvSys`.
* `centModel_localM_paper`: the same with the paper's norming `Δ_h = diag(J_h)^{-1/2}` (`centDelta`) and the first
  part of Assumption G, `h → 0`, `d ≥ 1`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma mEnv_zero_at (h γ : ℝ) : mEnv (d := d) h γ 0 = 1 := by
  have hm : (0 : Fin d → ℝ) ∈ dualLattice h := ⟨0, by funext i; simp [intVec]⟩
  unfold mEnv; rw [Metric.infDist_zero_of_mem hm]; simp

lemma LambdaBar_zero_at {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    LambdaBar h (dualLattice (d := d) h) 0 = 1 + Real.log (1 / h) := by
  have hm : (0 : Fin d → ℝ) ∈ dualLattice h := ⟨0, by funext i; simp [intVec]⟩
  unfold LambdaBar; rw [Metric.infDist_zero_of_mem hm, add_zero, mul_one, one_div, Real.log_inv,
    abs_of_nonpos (Real.log_nonpos hh.le hh1)]

lemma one_le_centEnv_zero (γ : Fin p → ℝ) (h : ℝ) (a : Fin (p + 2)) : 1 ≤ centEnv (d := d) γ h a 0 := by
  induction a using Fin.cases with
  | zero => simp
  | succ b =>
    induction b using Fin.lastCases with
    | last => rw [centEnv_beta]; exact one_le_LambdaBar _ _ _
    | cast j => rw [centEnv_theta, mEnv_zero_at]

/-- `Δ_{h,aa} → 0` from the envelope system of the centred envelopes. -/
theorem centDelta_tendsto_zero {γ : Fin p → ℝ} {h : ℕ → ℝ} {Δ : ℕ → Fin (p + 2) → ℝ} {A : ℝ}
    (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) A) (a : Fin (p + 2)) :
    Tendsto (fun n => Δ n a) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hΔ0 n a), fun b hb => ?_⟩
  filter_upwards [(hES a).e3b (b / 2) (by linarith)] with n hn
  have h1 := one_le_centEnv_zero (d := d) γ (h n) a
  have := hn 0
  nlinarith [hΔ0 n a]

/-- `Δ_{h,ββ}log(1/h) → 0` from the envelope system (`Λ̄_h(0) = 1 + log(1/h)`). -/
theorem centDelta_log_tendsto_zero {γ : Fin p → ℝ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    {Δ : ℕ → Fin (p + 2) → ℝ} {A : ℝ} (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) A) :
    Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)) atTop (𝓝 0) := by
  have hl : ∀ n, 0 ≤ Real.log (1 / h n) := fun n =>
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (mul_nonneg (hΔ0 n _) (hl n)), fun b hb => ?_⟩
  filter_upwards [(hES (Fin.succ (Fin.last p))).e3b (b / 2) (by linarith)] with n hn
  have := hn 0
  simp only [centEnv_beta, LambdaBar_zero_at (d := d) (hh n) (hh1 n)] at this
  nlinarith [hΔ0 n (Fin.succ (Fin.last p))]

section centLocal

variable {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **`LocalM` for the `L²(C_h)` representation of `centModel`** (E–G case of `lem:pc-local`): envelopes
`M_a = C_sΔ_aaM^h_a` with `C_s = max(C_b,1)`, any radius `ρ`, from Assumptions E, F, the log-scale structure, the
design `x_j = hm_j ∈ D` (`D` bounded, `|D̄| > 0`) and the envelope system of `(M^h_a, Δ_aa)`. -/
theorem centModel_localM {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ ρ : ℕ → E × Fin 2 → ℝ,
      ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).l2Rep
          (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).DrN
          ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).D2rN (centD2N L x₀ h))
          (fun n a x => max Cb 1 * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
          ρ).LocalM := by
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  obtain ⟨Cb, hCb, hS⟩ := centModel_l2PcLocalSymbEnv hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
    (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES)
  refine ⟨Cb, hCb, fun ρ => ?_⟩
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  obtain ⟨c, C, hc, -, hb⟩ := hE.bounds
  obtain ⟨A, hA, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  exact M.l2Rep_localM_env hf0 hc (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hA (fun η => (hg η).1) (fun η => (hg η).2.2) hCb le_rfl hΔ0
    (fun n a => (continuous_centEnv (hh n) a).measurable) (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hES
    (hS (max Cb 1) ρ)

/-- **`LocalM` for `centModel` with the paper's norming** `Δ_h = diag(J_h)^{-1/2}` (`centDelta`), from Assumptions
E, F, the first part of G, the log-scale structure, the design, `h → 0` and `d ≥ 1`. -/
theorem centModel_localM_paper (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ ρ : ℕ → E × Fin 2 → ℝ,
      ((centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
          (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).l2Rep
          (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
            (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).DrN
          ((centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
            (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).D2rN (centD2N L x₀ h))
          (fun n a x => max Cb 1 * (centDelta Dd L x₀ h n a *
            P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) ρ).LocalM := by
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  exact centModel_localM hE hF hU hUc hx₀ hLS N η0 _ noise h m _ hh hh1 hm hDd hDd0 hgrid
    (centEnv_gridEnvSys_of_assF hF hd hh hh1 htend (centDelta_pos hF hd hh hh1 hDd0 ⟨CG, hCG⟩) hcD
      (fun n a => rfl) hCG)

end centLocal

end MLEJets.Bridge
