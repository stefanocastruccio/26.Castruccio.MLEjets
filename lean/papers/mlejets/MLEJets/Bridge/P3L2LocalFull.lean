import MLEJets.Bridge.P3L2LocalEnv
import MLEJets.Bridge.L2LkVerify
/-!
# Part 3: `lem:pc-local` in paper form, (P) and (F1) on `𝒰_h` included (`L²` route)

* `P3Atoms.withL2Spec A R`: the atoms `A` with the spectral atoms read on the `L²` representation `R`:
  `specLo`/`specHi` the extreme eigenvalues of `I + ΠR_{u,η}Π`, `sigR = ‖ΠR_{u,η}Π‖`.
* `p3cubeHull_closedBall`: `U⁺ ⊆ 𝒰` for `U = {|u| ≤ T - √q}`, `𝒰 = {|u| ≤ T}` (unit cubes have diameter `√q`).
* `hypP_balls`: (P) for `𝒰ₙ = {|u| ≤ Tₙ}`, `Uₙ = {|u| ≤ Tₙ - √q}`, `H = H₁ = {η₀}`, whenever `Tₙ → ∞`.
* `P3FoldModelAB.Th`, `tendsto_Th`: `T_h = min{(max_aΔ_aa)^{-1/2}, log(1/h)} → ∞`.
* `P3FoldModelAB.l2RepN_range`, `hypF1_l2Spec`: (F1) on every `𝒰ₙ` (here `ϑ ↦ f_ϑ` is read inside `Θ'`), from the
  two-sided bounds `c ≤ f_{u,h}/f_{0,h} ≤ C` of Assumption A (`fold_ratio_bounds`) and `specOn_of_range`.
* `P3FoldModelAB.P3_lem_pc_local_paper`: (P), (F1) on `𝒰_h`, (F2)–(F4), (E), (F5) and (B) at `η₀` for the folded
  model with the paper's norming `Δ_h = diag(J_h)^{-1/2}`, from Assumptions A–C (first part of C), the design,
  (B2) at `θ₀`, no noise coordinate, and the lemma's proviso `Γₙ → Γ ≻ 0`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The spectral atoms read on an `L²` representation** `R`: the extreme eigenvalues of `I + ΠR_{u,η}Π` and
`σ(R_{u,η}) = ‖ΠR_{u,η}Π‖`; the other atoms are those of `A`. -/
noncomputable def P3Atoms.withL2Spec {X : Type*} [MeasurableSpace X] {N : ℕ → ℕ} (A : P3Atoms q r N)
    (R : L2Rep q (P3Vec r) N X) : P3Atoms q r N :=
  { A with
    specLo := fun n u η => ⨅ i, (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp η)).eigenvalues i)
    specHi := fun n u η => ⨆ i, (1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp η)).eigenvalues i)
    sigR := fun n u η => ‖R.Eη n u.ofLp η‖ }

/-! ### (P) for balls -/

/-- A point in a unit cube meeting `{|u| ≤ T - √q}` has `|x| ≤ T`. -/
lemma p3cubeHull_closedBall (T : ℝ) :
    P3cubeHull (Metric.closedBall (0 : P3Vec q) (T - √(q : ℝ))) ⊆ Metric.closedBall 0 T := by
  rintro x ⟨k, ⟨y, hy, hky⟩, hkx⟩
  rw [mem_closedBall_zero_iff] at hy ⊢
  have hxy : ‖x - y‖ ≤ √(q : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin q, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
          have h1 := hkx i; have h2 := hky i
          nlinarith
      _ = q := by simp
  calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ T := by linarith

/-- **(P)** for `𝒰ₙ = {|u| ≤ Tₙ}`, `Uₙ = {|u| ≤ Tₙ - √q}` and `H = H₁ = {η₀}`, when `Tₙ → ∞`. -/
theorem hypP_balls (M : P3Model q r) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    M.HypP (fun n => Metric.closedBall 0 (T n)) (fun n => Metric.closedBall 0 (T n - √(q : ℝ)))
      {M.η0} {M.η0} where
  calU_convex _ := convex_closedBall _ _
  calU_ball S := (hT.eventually_ge_atTop S).mono fun _ h => Metric.closedBall_subset_closedBall h
  U_ball S := ((tendsto_atTop_add_const_right _ (-√(q : ℝ)) hT).eventually_ge_atTop S).mono fun _ h =>
    Metric.closedBall_subset_closedBall (by simpa [sub_eq_add_neg] using h)
  U_cubes := Eventually.of_forall fun n => p3cubeHull_closedBall (T n)
  H_compact := isCompact_singleton
  H_convex := convex_singleton _
  η0_mem := rfl
  H1_sub := subset_rfl
  H1_closed := isClosed_singleton
  H1_ne := Set.singleton_nonempty _

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- `T_h = min{(max_aΔ_aa)^{-1/2}, log(1/h)}`. -/
noncomputable def Th (M : P3FoldModelAB q r d) (n : ℕ) : ℝ :=
  min ((⨆ a, M.Δ n a) ^ (-(1 : ℝ) / 2)) (Real.log (1 / M.h n))

/-- `T_h → ∞` when `hₙ → 0` and `Δₙ → 0` (`q ≥ 1`). -/
lemma tendsto_Th (hq : 0 < q) (h0 : Tendsto M.h atTop (𝓝 0))
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) : Tendsto M.Th atTop atTop := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hsup : Tendsto (fun n => ⨆ a, M.Δ n a) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      (M.Δ_pos n ⟨0, hq⟩).trans_le (le_ciSup (Set.finite_range _).bddAbove _)⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all.2 fun a => hΔ a (ε / 2) (by linarith)))
    refine ⟨N, fun n hn => ?_⟩
    have hle : (⨆ a, M.Δ n a) ≤ ε / 2 := ciSup_le fun a => hN n hn a
    have hpos : 0 < ⨆ a, M.Δ n a := (M.Δ_pos n ⟨0, hq⟩).trans_le (le_ciSup (Set.finite_range _).bddAbove _)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith
  have h1 : Tendsto (fun n => (⨆ a, M.Δ n a) ^ (-(1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 : ℝ) / 2 < 0)).comp hsup
  have hh : Tendsto M.h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall M.hh⟩
  have h2 : Tendsto (fun n => Real.log (1 / M.h n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)
  exact tendsto_atTop.2 fun b => ((h1.eventually_ge_atTop b).and (h2.eventually_ge_atTop b)).mono
    fun n h => le_min h.1 h.2

/-! ### (F1) on the concrete representation -/

lemma l2RepN_r_meas (Cs : ℝ) (n : ℕ) (v : Fin q → ℝ) (η : P3Vec r) :
    AEStronglyMeasurable ((M.l2RepN Cs).r n v η) ((M.l2RepN Cs).ν n) := by
  have e : (M.l2RepN Cs).r n v η = fun x : E × Fin 2 =>
      foldSum (M.h n) (M.fθ (M.ptS n (WithLp.toLp 2 v) η)) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) - 1 :=
    funext fun x => l2RepN_r Cs n v η x
  rw [e]
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  exact ((((measurable_foldSum (M.fθ_meas _ (M.ptS_mem n _ _)) _).comp hof).div
    ((measurable_foldSum (M.fθ_meas _ M.mem0) _).comp hof)).sub_const 1).aestronglyMeasurable

/-- The two-sided range of `1 + r_u = f_{u,h}/f_{0,h}` at `η₀` (Assumption A, every `u`). -/
lemma l2RepN_range (Cs : ℝ) : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ n (u : Fin q → ℝ) x, c ≤ 1 + (M.l2RepN Cs).r n u M.η0 x ∧ 1 + (M.l2RepN Cs).r n u M.η0 x ≤ C := by
  have hD := p3DensU_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) Set.univ (fun n u _ e _ => M.ptS_mem n _ e)
  have hK := fun n (u : Fin q → ℝ) (ω : Fin d → ℝ) =>
    fold_ratio_bounds hD.c_pos (hD.lo n u trivial M.η0 trivial) (hD.hi n u trivial M.η0 trivial)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (M.hh n) (M.hh1 n) ω
  obtain ⟨hf0, hl0, hu0⟩ := hK 0 0 0
  have hf := (fold_ratio_bounds hD.c_pos (hD.base_lo 0) (hD.base_hi 0) (hD.lo 0 0 trivial M.η0 trivial)
    (hD.hi 0 0 trivial M.η0 trivial) hD.s_gt (M.hh 0) (M.hh1 0) 0).1
  have hKc := (div_pos hf hf0).trans_le hu0
  have hK0 : 0 < foldOneConst M.C M.s d := by
    have := mul_pos hKc hD.c_pos; rwa [div_mul_cancel₀ _ hD.c_pos.ne'] at this
  refine ⟨_, _, div_pos hD.c_pos hK0, hl0.trans hu0, fun n u x => ?_⟩
  · rw [l2RepN_r, add_sub_cancel]
    obtain ⟨-, hl, hu⟩ := hK n u (WithLp.ofLp x.1)
    exact ⟨hl, hu⟩

/-- **(F1)** on every `Sₙ` at `H = {η₀}` for the concrete model with spectral atoms read on `M.l2RepN C_s`
(`Nₙ > 0`): Assumption A bounds `1 + r_u = f_{u,h}/f_{0,h}` (`l2RepN_range`), and `specOn_of_range`. -/
theorem hypF1_l2Spec (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.toFoldCov.toCovData.N) (Cs : ℝ) (dl : ℕ)
    (Sig : ∀ n, (Fin q → ℝ) → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (S : ℕ → Set (P3Vec q)) :
    (M.toFoldCov.toCovData.toModel
      ((A.withL2Spec (M.l2RepN Cs)).withL2Local (M.l2RepN Cs) dl Sig)).HypF1 S {M.η0} := by
  obtain ⟨c, C, hc, hcC, hr⟩ := M.l2RepN_range (q := q) (r := r) Cs
  obtain ⟨hspec, hnorm⟩ := (M.l2RepN Cs).specOn_of_range (𝒰 := fun _ => Set.univ) (H := {M.η0}) hcC
    (fun n u η => M.l2RepN_r_meas Cs n u η)
    (Eventually.of_forall fun n u _ η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hr n u)
  refine ⟨c, max C (max (C - 1) (1 - c)), hc, ?_⟩
  filter_upwards [hspec, hnorm] with n hs hn u _ η hη
  have : Nonempty (Fin (M.toFoldCov.toCovData.N n)) := ⟨⟨0, hN n⟩⟩
  have hs' := hs u.ofLp trivial η hη
  refine ⟨le_ciInf fun i => (hs' i).1, ciSup_le fun i => (hs' i).2.trans (le_max_left _ _),
    (hn u.ofLp trivial η hη).trans (le_max_right _ _)⟩

/-- **`lem:pc-local` (known smoothness) in paper form, `L²` route.** For the folded grid model of Assumptions A–B
(`M`, with the `C²` clause `AssBC2` and (B2) at `θ₀`) with the paper's norming `Δ_h = diag(J_h)^{-1/2}`
(`M' = M.withJNorm c_D`, `c_D = |D|/(2π)^d`), the design `xⱼ = hmⱼ ∈ D` (`D` bounded, `|D̄| > 0`, `Nₙ > 0`), the
regime `hₙ → 0`, `γ_a ≤ d/2` (Assumption B), the first part of Assumption C, no noise coordinate (known smoothness,
no nugget), base point the truth with no nuisance (`H = {η₀}`): with `T_h = min{(max_aΔ_aa)^{-1/2}, log(1/h)}`,
`𝒰_h = {|u| ≤ T_h}`, `U_h = {|u| ≤ T_h - √q}`, (P) and (F1) on `𝒰_h` hold, and, under the lemma's proviso
`Γₙ → Γ ≻ 0`, (F2)–(F4), (E), (F5) and (B) at `η₀`; atoms read on `M'.l2RepN (max C_b 1)`. -/
theorem P3_lem_pc_local_paper (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hd : 1 ≤ d) (h0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    P.HypP (fun n => Metric.closedBall 0 (M'.Th n)) (fun n => Metric.closedBall 0 (M'.Th n - √(q : ℝ)))
        {P.η0} {P.η0} ∧
      P.HypF1 (fun n => Metric.closedBall 0 (M'.Th n)) {P.η0} ∧
      (Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) → P.Local nobs ∧ P.HypF5 ∧ P.baseB P.η0) := by
  intro M' P
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := gridEnvSys_paper (M := M') hd h0 hγd (withJNorm_Δ hcD hC1) hC1
  refine ⟨hypP_balls P (tendsto_Th hq h0 (Δ_small hES)), hypF1_l2Spec (M := M') hN A _ d _ _, fun hΓn => ?_⟩
  exact pcLocal_paper (M := M') _ hB hDd hDd0 hgrid hAω hfω hfω' hES hnoise nobs hΓ hΓn

end P3FoldModelAB

end MLEJets.Bridge
