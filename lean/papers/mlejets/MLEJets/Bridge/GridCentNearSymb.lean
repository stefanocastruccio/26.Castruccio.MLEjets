import MLEJets.Bridge.GridCentGlobalGrid
import MLEJets.Bridge.P3PcLocalS
import MLEJets.Bridge.P3CentNuisRep
import GaussianLean.Traces.DesignInfoSet

/-!
# `thm:grid` (unknown smoothness), the near-region symbol and envelope inputs for the centred grid

Paper: `supp/part3.tex`, `lem:pc-symb`(b), `lem:pc-near` (folding paragraph: on the near region
`|β-β₀| < C₀/log(1/h)` the factor `(h(1+|ω|))^{-2(β-β₀)}` is controlled by `Λ̄_h`), `app:unknown` (envelopes
`M^h_τ = 1`, `M^h_{θ_j} = m_{γ_j}`, `M^h_β = Λ̄_h`).

* (moved) `abs_log_centRatio_le_K`, `centFold_ratio_le_K`, `centModel_ratio_bounds_K` (now in `P3CentRatio`) and
  `centModel_l2Rep_range_K` (now in `P3PcLocalS`): the ratio bounds of `lem:pc-symb`(b) with `|β-β₀|log(1/h) ≤ K₀`
  for any `K₀ ≥ 0` (the near region of the composition is `|β-β₀| < 2/log(1/h)`); the `K₀ = 1` statements there are
  corollaries of them;
* `centEnvNear`: **`P3EnvNear`** for `Mh = centEnv` and `L = log(1/h)` (`m_γ ≤ 1`, `Λ̄_h ≤ 1 + log(1+A) + log(1/h)` on
  `|ω| ≤ A`);
* `centPcSymbNear`: **`P3PcSymbNear`** for the centred grid on `P3near(2, centU Θ')`, `Dr = ∂_ur_u` (`DrN`) and
  `Mh = centEnv` (`F_{0,h} > 0`, `centModel_r_hasFDerivAt`, `centModel_ratio_bounds_K` with `K₀ = 2`).

 the `β`-part of the clipping is automatic on the near region for small `h`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d : ℕ}

section bounds

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

end bounds

section centModelRatio

variable {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

local notation "E" => EuclideanSpace ℝ (Fin d)

end centModelRatio

/-! ### `P3EnvNear` for the centred envelopes -/

lemma LambdaBar_le_of_norm_le {h A : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ A) :
    LambdaBar h (dualLattice h) ω ≤ 1 + Real.log (1 + A) + Real.log (1 / h) := by
  have hm : (0 : Fin d → ℝ) ∈ dualLattice h := ⟨0, by funext i; simp⟩
  set D := Metric.infDist ω (dualLattice h)
  have hD0 : 0 ≤ D := Metric.infDist_nonneg
  have hDA : D ≤ A := by
    have := Metric.infDist_le_dist_of_mem (x := ω) hm
    rw [dist_zero_right] at this; linarith
  unfold LambdaBar
  rw [Real.log_mul hh.ne' (by positivity)]
  have h1 : |Real.log h| = Real.log (1 / h) := by
    rw [abs_of_nonpos (Real.log_nonpos hh.le hh1), one_div, Real.log_inv]
  have h2 : 0 ≤ Real.log (1 + D) := Real.log_nonneg (by linarith)
  have h3 : Real.log (1 + D) ≤ Real.log (1 + A) := Real.log_le_log (by linarith) (by linarith)
  have := abs_add_le (Real.log h) (Real.log (1 + D))
  rw [h1, abs_of_nonneg h2] at this
  linarith

/-- **`P3EnvNear` for `M^h = centEnv`, `L = log(1/h)`** (`app:unknown`): on `C_h ∩ {|ω| ≤ A}`, `M^h_a ≥ 0`,
`M^h_τ = 1`, `M^h_{θ_j} = m_{γ_j} ≤ 1`, and `M^h_β = Λ̄_h ≤ 1 + log(1+A) + log(1/h) ≤ (2 + log(1+A))log(1/h)` once
`log(1/h) ≥ 1`. -/
theorem centEnvNear {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) :
    P3EnvNear (d := d) h (fun n a ω => centEnv γ (h n) a ω) (iBeta p) (fun n => Real.log (1 / h n)) := by
  intro A hA
  have hlA : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  refine ⟨2 + Real.log (1 + A), ?_⟩
  have hev : ∀ᶠ n in atTop, h n < Real.exp (-1) := htend.eventually (gt_mem_nhds (Real.exp_pos _))
  filter_upwards [hev] with n hn ω hω
  have hL1 : 1 ≤ Real.log (1 / h n) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log (hh n) hn
    rw [Real.log_exp] at this
    linarith
  refine ⟨fun a => centEnv_nonneg _ a ω, fun a ha => ?_, ?_⟩
  · revert ha
    refine Fin.cases (fun _ => ?_) (fun b => ?_) a
    · simp only [centEnv_tau]; linarith
    · refine Fin.lastCases (motive := fun b => Fin.succ b ≠ iBeta p → centEnv γ (h n) (Fin.succ b) ω ≤
        2 + Real.log (1 + A)) (fun hne => absurd rfl hne) (fun j _ => ?_) b
      rw [centEnv_theta]
      linarith [mEnv_le_one (h := h n) (hγ j) ω]
  · show centEnv γ (h n) (Fin.succ (Fin.last p)) ω ≤ _
    rw [centEnv_beta]
    have hωA : ‖ω‖ ≤ A := by simpa using (Metric.mem_closedBall.1 hω.2)
    have := LambdaBar_le_of_norm_le (hh n) (hh1 n) hωA
    nlinarith

/-! ### `P3PcSymbNear` for the centred grid -/

/-- `log(1/hₙ) → ∞` when `0 < hₙ → 0`. -/
lemma tendsto_log_inv_atTop {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
  have h' : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hh)
  have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h')
  refine this.congr fun n => ?_
  simp [Function.comp_def, one_div]

section Cent

variable {p r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)
  (Θ : Set (Jet p))
  (A : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)

/-- **`P3PcSymbNear` for the centred grid** (`lem:pc-symb`(b) on the near region, as used in `lem:pc-near`): on
`P3near(2, centU Θ')` with `Θ' ⊆ U ∩ B(ϑ₀,1)`, for small `h`: `F_{0,h} > 0` on `C_h`, `r_u` is differentiable in `u`
with derivative `∂_ur_u = DrN` (`centModel_r_hasFDerivAt`), and `|∂_ar_u| ≤ C_bΔ_aaM^h_a` with `M^h = centEnv`
(`centModel_ratio_bounds_K`, `|Δ_ββu_β|log(1/h) < 2`; the `β`-clipping `|β-β₀| < ε₀/2` holds once
`2/log(1/h) ≤ ε₀/2`). -/
theorem centPcSymbNear (htend : Tendsto h atTop (𝓝 0)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ dist x x₀ < 1) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      P3PcSymbNear (centGrid hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Θ A) h
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).fuN
        (fun n v ω => (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).DrN n v η0 (WithLp.toLp 2 ω, 0))
        (fun n a ω => centEnv γ (h n) a ω) Cb
        (P3near ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
          (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd L x₀ h))) := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ with hMdef
  obtain ⟨Cb, hCb, hR⟩ := centModel_ratio_bounds_K hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ
    hh hh1 hm 2 (by norm_num)
  refine ⟨Cb, hCb, fun _ => ?_⟩
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (4 / cmEps d x₀))
  filter_upwards [hLev] with n hn ω _
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL4 : 4 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  refine ⟨(M.F_zero_pos n (WithLp.toLp 2 ω)).ne', fun v hv => ?_⟩
  obtain ⟨hvU, hvβ⟩ := hv
  have hvβ' : |centDelta Dd L x₀ h n (iBeta p) * v (iBeta p)| < 2 / Real.log (1 / h n) := by
    rw [mul_one] at hvβ; exact hvβ
  have hβL : |centDelta Dd L x₀ h n (iBeta p) * v (iBeta p)| * Real.log (1 / h n) ≤ 2 :=
    ((lt_div_iff₀ hLpos).1 hvβ').le
  have h2L : 2 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL4
    linarith
  have hmem : M.pt n (WithLp.toLp 2 v) ∈ M.Θ' n := by
    obtain ⟨h1, h2⟩ := hΘ' _ hvU
    refine ⟨⟨h1, Metric.mem_ball.2 h2⟩, ?_⟩
    show |(jetOf (M.pt n (WithLp.toLp 2 v))).2.2 - x₀.2.2| < cmEps d x₀ / 2
    rw [centModel_beta_sub]
    exact hvβ'.trans h2L
  refine ⟨?_, fun a => (hR n v hmem hβL (WithLp.toLp 2 ω, 0)).1 a⟩
  exact centModel_r_hasFDerivAt hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm
    (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0) n v hmem (WithLp.toLp 2 ω, 0)

/-- **`P3PcKSpec` for the centred grid** (`lem:pc-K`, spectrum part, on the near region `|β-β₀| < 1/log(1/h)`): the
folded ratio `f_{u,h}/f_{0,h} ∈ [c, C]` there (`centModel_l2Rep_range`, the folding paragraph of `lem:pc-near`), so
`cΣ₀ ≤ Σ_u ≤ CΣ₀` (`Σ_u = Σ[f_{u,h}1_{C_h}]`, monotone in the weight: `dot_specCov_le`). Any sets `S`. -/
theorem centPcKSpec (htend : Tendsto h atTop (𝓝 0)) (S : ℕ → Set (P3Vec (p + 2))) :
    P3PcKSpec (centGrid hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Θ A)
      (fun n u => (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Sig n u η0)
      (P3near ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 S) := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ with hMdef
  intro _
  obtain ⟨c, C, hc, hcC, hr⟩ := centModel_l2Rep_range hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm
  refine ⟨c, C, hc, ?_⟩
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop 0
  filter_upwards [hLev] with n hLpos u hu v
  obtain ⟨-, hβ⟩ := hu
  have hβL : |centDelta Dd L x₀ h n (iBeta p) * WithLp.ofLp u (iBeta p)| * Real.log (1 / h n) ≤ 1 :=
    ((lt_div_iff₀ hLpos).1 hβ).le
  have hpt : ∀ ω, c * M.toFoldCov.F n 0 η0 ω ≤ M.toFoldCov.F n u η0 ω ∧
      M.toFoldCov.F n u η0 ω ≤ C * M.toFoldCov.F n 0 η0 ω := by
    intro ω
    obtain ⟨h1, h2⟩ := hr n (WithLp.ofLp u) hβL M.DrN (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0)
      (fun _ _ => 0) η0 (ω, 0)
    have hF0 : 0 < M.toFoldCov.F n 0 η0 ω := M.F_zero_pos n ω
    have e : 1 + (M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0)).r n
        (WithLp.ofLp u) η0 (ω, 0) = M.toFoldCov.F n u η0 ω / M.toFoldCov.F n 0 η0 ω := by
      show 1 + (M.toFoldCov.F n (WithLp.toLp 2 (WithLp.ofLp u)) η0 ω / M.toFoldCov.F n 0 M.toFoldCov.η0 ω - 1) = _
      rw [WithLp.toLp_ofLp, add_sub_cancel]; rfl
    rw [e] at h1 h2
    exact ⟨(le_div_iff₀ hF0).1 h1, (div_le_iff₀ hF0).1 h2⟩
  have hi : ∀ w, Integrable ((GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
      (M.toFoldCov.F n w η0)) := fun w =>
    (integrable_indicator_iff (GaussianLean.TaperGrid.measurableSet_Ch _)).2 (M.toFoldCov.F_int n w η0)
  have hind : ∀ (a b : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ), (∀ ω, a ω ≤ k * b ω) → ∀ ω,
      (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator a ω ≤
        k * (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator b ω := fun a b k hab ω => by
    by_cases hω : ω ∈ (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact hab ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have hind' : ∀ (a b : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ), (∀ ω, k * b ω ≤ a ω) → ∀ ω,
      k * (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator b ω ≤
        (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator a ω := fun a b k hab ω => by
    by_cases hω : ω ∈ (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact hab ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have hlo := GaussianLean.dot_specCov_le (M.toFoldCov.x n) ((hi 0).const_mul c) (hi u)
    (hind' _ _ c fun ω => (hpt ω).1) v
  have hhi := GaussianLean.dot_specCov_le (M.toFoldCov.x n) (hi u) ((hi 0).const_mul C)
    (hind _ _ C fun ω => (hpt ω).2) v
  rw [GaussianLean.specCov_const_mul] at hlo hhi
  erw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **(F1) on the near region `P3near(2, S)` at `H = {η₀}`** for the spectral atoms read on any `L²(C_h)`
representation of the centred model (`lem:pc-local`, (F1), with the range `f_{u,h}/f_{0,h} ∈ [c, C]` of
`centModel_l2Rep_range_K`, `K₀ = 2`; as in `P3_lem_pc_local_S` but on the near set instead of a ball). -/
theorem centHypF1Near (htend : Tendsto h atTop (𝓝 0)) (hN : ∀ n, 0 < N n)
    (A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
    (Dr D2r Me ρ) (S : ℕ → Set (P3Vec (p + 2))) :
    let M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
    let R := M.l2Rep Dr D2r Me ρ
    let P := M.toFoldCov.toCovData.toModel ((A0.withL2Spec R).withL2Local R d M.toFoldCov.toCovData.SigU)
    P.HypF1 (P3near P (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) S) {η0} := by
  intro M R P
  obtain ⟨c, C, hc, hcC, hr⟩ := centModel_l2Rep_range_K hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm 2 (by norm_num)
  have hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n) := fun n u η => by
    have h1 : Measurable (M.toFoldCov.F n (WithLp.toLp 2 u) η) :=
      P3FoldModelN.foldE_meas (M.fθ_meas n _ (M.ptS_mem n _)) _
    exact (((h1.comp measurable_fst).div ((M.F_zero_meas n).comp measurable_fst)).sub_const 1).aestronglyMeasurable
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop 0
  exact hypF1_l2Spec_of_range (D := M.toFoldCov.toCovData) hN A0 R d _ _ hc hcC hrm
    (hLev.mono fun n hLpos u hu x => by
      obtain ⟨-, hβ⟩ := hu
      have hβ' : |centDelta Dd L x₀ h n (iBeta p) * WithLp.ofLp u (iBeta p)| < 2 / Real.log (1 / h n) := by
        rw [mul_one] at hβ; exact hβ
      exact hr n u.ofLp ((lt_div_iff₀ hLpos).1 hβ').le Dr D2r Me ρ _ x)

/-- **(E) on the near region `P3near(2, centU Θ')` at `H = {η₀}`** (`lem:pc-local`, (E), on the near set) for the
`L²(C_h)` representation of the centred model with envelopes `M_a = C_sΔ_aaM^h_a`, `C_s ≥ max(C_b, 1)`, `C_b` the
ratio constant of `centModel_ratio_bounds_K` (`K₀ = 2`); `Θ' ⊆ U ∩ B(ϑ₀,1)`. -/
theorem centHypENear (htend : Tendsto h atTop (𝓝 0)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ dist x x₀ < 1) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs → ∀ (ρ : ℕ → EuclideanSpace ℝ (Fin d) × Fin 2 → ℝ)
      (A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N),
      let M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) ρ
      let P := M.toFoldCov.toCovData.toModel ((A0.withL2Spec R).withL2Local R d M.toFoldCov.toCovData.SigU)
      P.HypE (P3near P (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd L x₀ h)))
        {η0} := by
  obtain ⟨Cb, hCb, hR⟩ := centModel_ratio_bounds_K hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ
    hh hh1 hm 2 (by norm_num)
  refine ⟨Cb, hCb, fun Cs hCs ρ A0 => ?_⟩
  intro M R P
  have hCs1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hCbs : Cb ≤ Cs := (le_max_left _ _).trans hCs
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (4 / cmEps d x₀))
  filter_upwards [hLev] with n hn u hu η hη
  rw [Set.mem_singleton_iff.1 hη]
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL4 : 4 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨hvU, hvβ⟩ := hu
  set v : Fin (p + 2) → ℝ := WithLp.ofLp u
  have hvβ' : |centDelta Dd L x₀ h n (iBeta p) * v (iBeta p)| < 2 / Real.log (1 / h n) := by
    rw [mul_one] at hvβ; exact hvβ
  have hβL : |centDelta Dd L x₀ h n (iBeta p) * v (iBeta p)| * Real.log (1 / h n) ≤ 2 :=
    ((lt_div_iff₀ hLpos).1 hvβ').le
  have h2L : 2 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL4
    linarith
  have hmem : M.pt n (WithLp.toLp 2 v) ∈ M.Θ' n := by
    obtain ⟨h1, h2⟩ := hΘ' _ hvU
    refine ⟨⟨h1, Metric.mem_ball.2 h2⟩, ?_⟩
    show |(jetOf (M.pt n (WithLp.toLp 2 v))).2.2 - x₀.2.2| < cmEps d x₀ / 2
    rw [centModel_beta_sub]
    exact hvβ'.trans h2L
  intro x
  obtain ⟨hb1, hb2⟩ := hR n v hmem hβL x
  have hE0 : ∀ a, 0 ≤ centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1) := fun a =>
    mul_nonneg (hΔ n a).le (centEnv_nonneg _ a _)
  refine ⟨centModel_r_hasFDerivAt hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm
    _ _ ρ n v hmem x, fun a => centModel_DrN_hasFDerivAt hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm n v hmem x a, fun a => ?_, fun a b => ?_⟩
  · refine (hb1 a).trans ?_
    show Cb * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) ≤
      Cs * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1))
    exact mul_le_mul_of_nonneg_right hCbs (hE0 a)
  · refine (hb2 a b).trans ?_
    show Cb * ((centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) *
        (centDelta Dd L x₀ h n b * centEnv γ (h n) b (WithLp.ofLp x.1))) ≤
      (Cs * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1))) *
        (Cs * (centDelta Dd L x₀ h n b * centEnv γ (h n) b (WithLp.ofLp x.1)))
    have hab := mul_nonneg (hE0 a) (hE0 b)
    have : Cb ≤ Cs * Cs := hCbs.trans (le_mul_of_one_le_left (by linarith) hCs1)
    nlinarith [mul_le_mul_of_nonneg_right this hab]

/-- **`lem:pc-local`, E–G case, local part with any `C_s ≥ max(C_b,1)`** (as the last clause of
`P3_lem_pc_local_S`, with `centModel_localM_Cs` in place of `centModel_localM_paper`): under `Γₙ → Γ ≻ 0`,
(F2)–(F4), (E) on balls, (F5) and (B) at `η₀` for the atoms read on the `L²(C_h)` representation with envelopes
`M_a = C_sΔ_aaM^h_a` and radius `|ω|_∞` (no noise coordinate). -/
theorem P3_lem_pc_local_S_Cs (hnoise : noise = none) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (nobs : ℕ → ℝ) {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (hΓ : Γ.PosDef) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      ∀ A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N,
      let M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => Cs * (centDelta Dd L x₀ h n a *
          P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ x => ‖WithLp.ofLp x.1‖)
      let P := M.toFoldCov.toCovData.toModel ((A0.withL2Spec R).withL2Local R d M.toFoldCov.toCovData.SigU)
      Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) → P.Local nobs ∧ P.HypF5 ∧ P.baseB P.η0 := by
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔ hcD (fun n a => rfl) hCG
  obtain ⟨Cb, hCb, hLoc⟩ := centModel_localM_Cs hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh
    hh1 hm hDd hDd0 hgrid hES
  refine ⟨Cb, hCb, fun Cs hCs A0 => ?_⟩
  intro M R P hΓn
  have hCs1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hMm : ∀ (n : ℕ) (a : Fin (p + 2)), Measurable (fun ω : Fin d → ℝ => centEnv γ (h n) a ω) :=
    fun n a => (continuous_centEnv (hh n) a).measurable
  have hReg : R.Reg := M.l2Rep_reg_env Cs hMm (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
  obtain ⟨c0, C0, hc0, -, hb⟩ := hE.bounds
  obtain ⟨Aω, hAω, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2Rep_chrW_bounded hf0 hc0 (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hAω (fun η => (hg η).1) (fun η => (hg η).2.2)
  have hof : Measurable fun x : EuclideanSpace ℝ (Fin d) × Fin 2 => WithLp.ofLp x.1 :=
    (WithLp.measurable_ofLp _ _).comp measurable_fst
  have h5 : R.HF5 (C₀ * max (2 * 2 ^ d) 1) d := R.hF5_of_chrW hC₀ d (fun n => hof.norm)
    (Eventually.of_forall fun n x => hchr _ _ _ _ n x)
    (Eventually.of_forall fun n A hA => M.l2Rep_vol_norm _ _ _ n (zero_le_one.trans hA))
  have hW : R.WhitensCov M.toFoldCov.toCovData.SigU M.sqrtW :=
    P3FoldCov.l2Rep_whitens (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas) (hW := M.sqrtW_unit)
      (hWW := M.sqrtW_mul)
  have hMm' : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n) := fun n a =>
    (measurable_const.mul (measurable_const.mul
      ((hMm n a).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable
  exact P3CovData.l2Local_of_localM (A0.withL2Spec R) rfl hnoise hW (hLoc Cs hCs _) hReg hMm' h5 nobs hΓ hΓn

/-- On `P3near(2, centU Θ')` (`Θ' ⊆ U ∩ B(ϑ₀,1)`), for small `h`: `ϑ₀ + Δₙu ∈ Θ'ₙ` (the domain of `centModel`) and
`|Δ_ββu_β|log(1/h) ≤ 2`. Any atoms. -/
lemma centNear_mem (htend : Tendsto h atTop (𝓝 0)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ dist x x₀ < 1)
    (A1 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    ∀ᶠ n in atTop, ∀ u ∈ P3near ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
        A1) (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd L x₀ h)) n,
      (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).pt n u ∈
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2 := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (4 / cmEps d x₀))
  filter_upwards [hLev] with n hn u hu
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL4 : 4 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨hvU, hvβ⟩ := hu
  have hvβ' : |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| < 2 / Real.log (1 / h n) := by
    rw [mul_one] at hvβ; exact hvβ
  have h2L : 2 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL4
    linarith
  refine ⟨?_, ((lt_div_iff₀ hLpos).1 hvβ').le⟩
  obtain ⟨h1, h2⟩ := hΘ' _ hvU
  refine ⟨⟨h1, Metric.mem_ball.2 h2⟩, ?_⟩
  show |(jetOf (M.pt n (WithLp.toLp 2 (WithLp.ofLp u)))).2.2 - x₀.2.2| < cmEps d x₀ / 2
  rw [centModel_beta_sub]
  exact hvβ'.trans h2L

/-- **The nuisance atoms of the centred grid** (no nuisance: the region of (N) is `η = η₀`, `ϑ₀ + Δₙu ∈ Θ'ₙ`,
`|Δ_ββu_β|log(1/h) ≤ 2`, where `r_u` is `C²` in `u` with the bounds of `lem:pc-symb`(b)). -/
def centNuisAtoms (A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N :=
  { A0 with
    nuis1 := fun n u η => η = η0 ∧ (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).pt n u ∈
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2
    nuis2 := fun n u η => η = η0 ∧ (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).pt n u ∈
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2 }

/-- **The global verification on the near set for the centred grid** (`HypGlobalVerif` on `P3near(2, centU Θ')`
at `H = {η₀}`; `lem:pc-local` on the near set): (F1) (`centHypF1Near`), (F2) and (B) (`P3_lem_pc_local_S_Cs`,
under `Γₙ → Γ ≻ 0`), (E) (`centHypENear`), (N) (the region of `centNuisAtoms`, `centNear_mem`), for the atoms read
on the `L²(C_h)` representation with envelopes `M_a = C_sΔ_aaM^h_a`, any `C_s ≥ max(C_b,1)`. Hypotheses besides
the paper's: `Θ' ⊆ U ∩ B(ϑ₀,1)`, no noise coordinate. -/
theorem centHypGlobalVerif (hnoise : noise = none) (hN : ∀ n, 0 < N n) (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Θ' : Set (Jet p)} (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ dist x x₀ < 1)
    (nobs : ℕ → ℝ) {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (hΓ : Γ.PosDef) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      ∀ A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N,
      let M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => Cs * (centDelta Dd L x₀ h n a *
          P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ x => ‖WithLp.ofLp x.1‖)
      let A := ((centNuisAtoms hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ A0).withL2Spec R).withL2Local R d
        M.toFoldCov.toCovData.SigU
      let P := M.toFoldCov.toCovData.toModel A
      Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) →
        (centGrid hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Θ A).HypGlobalVerif nobs
          (P3near P (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd L x₀ h))) {η0} := by
  obtain ⟨Cb1, hCb1, hLoc⟩ := P3_lem_pc_local_S_Cs hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ hnoise hd htend
    hDd hDd0 hgrid hG nobs hΓ
  obtain ⟨Cb2, hCb2, hEn⟩ := centHypENear hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ htend hΘ'
  refine ⟨max Cb1 Cb2, le_max_of_le_left hCb1, fun Cs hCs A0 => ?_⟩
  intro M R A P hΓn _ _
  have hCs1 : max Cb1 1 ≤ Cs := le_trans (max_le_max (le_max_left _ _) le_rfl) hCs
  have hCs2 : max Cb2 1 ≤ Cs := le_trans (max_le_max (le_max_right _ _) le_rfl) hCs
  obtain ⟨hL, -, hB⟩ := hLoc Cs hCs1 (centNuisAtoms hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ A0) hΓn
  refine ⟨centHypF1Near hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ htend hN
      (centNuisAtoms hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ A0) _ _ _ _ _,
    hL.1, hEn Cs hCs2 _ (centNuisAtoms hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ A0), ?_,
    fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hB⟩
  filter_upwards [centNear_mem hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ htend hΘ' A] with n hn u hu η hη
  rw [Set.mem_singleton_iff.1 hη]
  exact ⟨⟨rfl, hn u hu⟩, ⟨rfl, hn u hu⟩⟩

end Cent

end MLEJets.Bridge
