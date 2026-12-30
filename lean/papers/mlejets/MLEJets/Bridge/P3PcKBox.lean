import MLEJets.Bridge.P3PcKSymbAB
import MLEJets.Bridge.P3PcKGrid
import MLEJets.Bridge.P3L2LocalEnv
/-!
# Part 3: (K) on `Uₙ = Δₙ⁻¹(Θ - θ₀)` for the folded model (`lem:pc-K` with its hypotheses checked)

`P3_lem_pc_K_box`: for the concrete folded model (`P3FoldModelAB.toFoldCov.toCovData.toModel A`), `Θ` a box
`∏_b[lo_b,hi_b]` containing `ϑ₀` with `Θ × {η₀} ⊆ Θ'`, Assumption A (evenness on `Θ'`), Assumption B with (B2) on all
of `Θ'` (`P3AssB2On`), the paper's norming `Δ_h = diag(J_h)^{-1/2}` with the first part of Assumption C, the grid
design `G_h = hℤ^d ∩ D`, and Assumption D, the model satisfies (K) on `Uₙ = {u : ϑ₀ + Δₙu ∈ Θ}`.
The `r_θ` hypotheses of `P3_lem_pc_K_grid` are discharged by `rsym_bounds` (range by `fold_ratio_bounds`,
`∫_{C_h∩B(0,A)}(r² + m̄²)` bounded since `r` is bounded and `|Δₙₐu_a| ≤ hi_a - lo_a`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology GaussianLean GaussianLean.Poisson GaussianLean.TaperGrid
open GaussianLean.Skeleton MLEJets.PcLower

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

lemma ptS_η0 {n : ℕ} {u : P3Vec q} (hu : M.pt n u M.η0 ∈ M.Θ') : M.ptS n u M.η0 = M.pt n u M.η0 := by
  unfold P3FoldModelAB.ptS; rw [M.ηs_η0]; exact ite_eq_left hu

lemma ptS_zero_η0 (n : ℕ) : M.ptS n 0 M.η0 = (M.ϑ0, M.η0) := by
  rw [ptS_η0 (by rw [M.pt_zero]; exact M.mem0), M.pt_zero]

lemma foldE_fθ_pos {p} (hp : p ∈ M.Θ') (n : ℕ) (ω : E) : 0 < foldE (M.h n) (M.fθ p) ω :=
  foldSum_pos M.cLo_pos (M.sup_bounds hp).1 (M.sup_bounds hp).2 M.hAB.s_gt (M.hh n) _

/-- **`lem:pc-K` for the folded model on the box**: (K) on `Uₙ = Δₙ⁻¹(Θ - θ₀)`. -/
theorem P3_lem_pc_K_box (A : P3Atoms q r M.toFoldCov.toCovData.N)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ') (h0 : InBox lo hi M.ϑ0)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hD0 : volume Dd ≠ 0)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd → ∃ j, M.m n j = k)
    (hd : 1 ≤ d) (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d) {cD : ℝ}
    (hΔ : ∀ n a, M.Δ n a = (M.Jmat cD n a a) ^ (-(1 : ℝ) / 2))
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤ C * M.Jmat cD n a a)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q, InBox lo hi (M.pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ (M.pt n u M.η0)) ω / foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2) :
    (M.toFoldCov.toCovData.toModel A).HypK (fun n => {u | InBox lo hi (M.pt n u M.η0).1}) := by
  set D := M.toFoldCov.toCovData
  set b : P3Vec q × P3Vec r := (M.ϑ0, M.η0)
  set Fh : ℝ → E → ℝ := fun h => foldE h (M.fθ b)
  set s : ℕ → P3Vec q → E → ℝ := fun n u ω => M.F n u M.η0 ω / M.F n 0 M.η0 ω - 1 with hsdef
  have hF0 : ∀ n, M.F n 0 M.η0 = Fh (M.h n) := fun n => by
    show foldE (M.h n) (M.fθ (M.ptS n 0 M.η0)) = _; rw [ptS_zero_η0]
  have hFu : ∀ n u, InBox lo hi (M.pt n u M.η0).1 → M.F n u M.η0 = foldE (M.h n) (M.fθ (M.pt n u M.η0)) :=
    fun n u hu => by
      have hm : M.pt n u M.η0 ∈ M.Θ' := hΘ _ hu
      show foldE (M.h n) (M.fθ (M.ptS n u M.η0)) = _; rw [ptS_η0 hm]
  have hFpos : ∀ n u ω, 0 < M.F n u M.η0 ω := fun n u ω => foldE_fθ_pos (M.ptS_mem n u M.η0) n ω
  -- the symbol on the box is `S ∘ ofLp`
  have hsS : ∀ n u, InBox lo hi (M.pt n u M.η0).1 → s n u = fun ω => M.Ssym n u (WithLp.ofLp ω) :=
    fun n u hu => by
      funext ω
      simp only [hsdef, hFu n u hu, hF0]
      exact (M.rsym_bounds hB2 hΘ h0 hu).1 _
  obtain ⟨hlo, hhi⟩ := M.sup_bounds M.mem0
  have hK1 : 0 ≤ M.K1 Aω := mul_nonneg (le_max_of_le_left M.hAB.A_nonneg) M.K0_nonneg
  have hAω := hB2.Aω_nonneg
  set C2 := M.K1 Aω * (2 + Aω) with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  set cr := M.cLo / foldOneConst M.C M.s d
  set Cr := foldOneConst M.C M.s d / M.cLo
  have hcr : 0 < cr := div_pos M.cLo_pos (by
    have := (M.foldE_fθ_pos M.mem0 0 0); unfold foldE at this
    exact lt_of_lt_of_le this (by
      have h := (fold_one M.cLo_pos hlo hhi M.hAB.s_gt (M.hh 0) (M.hh1 0) 0).2
      exact h.trans (mul_le_of_le_one_right (foldOneConst_nonneg M.C_nonneg) (mEnv_le_one M.s_nonneg _))))
  have hrange : ∀ n u ω, cr ≤ 1 + s n u ω ∧ 1 + s n u ω ≤ Cr := fun n u ω => by
    obtain ⟨l', h'⟩ := M.sup_bounds (M.ptS_mem n u M.η0)
    obtain ⟨l0, h0'⟩ := M.sup_bounds (M.ptS_mem n 0 M.η0)
    obtain ⟨-, h1, h2⟩ := fold_ratio_bounds M.cLo_pos l' h' l0 h0' M.hAB.s_gt (M.hh n) (M.hh1 n) (WithLp.ofLp ω)
    simp only [hsdef, add_sub_cancel]
    exact ⟨h1, h2⟩
  have hsabs : ∀ n u ω, |s n u ω| ≤ 1 + |Cr| := fun n u ω => by
    obtain ⟨h1, h2⟩ := hrange n u ω
    have := le_abs_self Cr
    rw [abs_le]; constructor <;> linarith
  -- `|Δₙₐu_a| ≤ hi_a - lo_a` on the box
  have hdv : ∀ n u, InBox lo hi (M.pt n u M.η0).1 → ∀ a, |M.dvec n u a| ≤ hi a - lo a := fun n u hu a => by
    obtain ⟨h1, h2⟩ := h0 a
    obtain ⟨h3, h4⟩ := hu a
    have e : (M.pt n u M.η0).1.ofLp a = M.ϑ0.ofLp a + M.dvec n u a := rfl
    rw [e] at h3 h4
    rw [abs_le]; constructor <;> linarith
  have hdvabs : ∀ n u a, |M.dvec n u a| = |WithLp.ofLp u a| * M.Δ n a := fun n u a => by
    unfold dvec; rw [abs_mul, abs_of_pos (M.Δ_pos n a), mul_comm]
  have henvB : ∀ n u, InBox lo hi (M.pt n u M.η0).1 → ∀ ω : E,
      envBar (fun a => mEnv (M.h n) (M.γ a)) (fun a => M.Δ n a) (WithLp.ofLp u) ω ≤ ∑ a, (hi a - lo a) :=
    fun n u hu ω => Finset.sum_le_sum fun a _ => by
      have := mEnv_le_one (h := M.h n) (M.hAB.γ_nonneg a) (WithLp.ofLp ω)
      have := mEnv_nonneg (M.h n) (M.γ a) (WithLp.ofLp ω)
      have := hdv n u hu a; rw [hdvabs] at this
      calc |WithLp.ofLp u a| * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp ω))
          = |WithLp.ofLp u a| * M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp ω) := by ring
        _ ≤ |WithLp.ofLp u a| * M.Δ n a * 1 := by
            gcongr; exact mul_nonneg (abs_nonneg _) (M.Δ_pos n a).le
        _ ≤ hi a - lo a := by linarith
  have hc := P3CovData.isCovAt_toModel D A
  refine P3_lem_pc_K_grid (d := d) hc (h := M.h) (s := s) (Me := fun n a => mEnv (M.h n) (M.γ a)) (Δ := M.Δ) Fh
    (gridHyp_foldE M.cLo_pos hlo hhi M.hAB.s_gt (M.fθ_meas _ M.mem0))
    (gridGrad_foldE M.cLo_pos hlo hhi M.hAB.s_gt hAω (hB2.hf b M.mem0) (fun η =>
      (hB2.hf' b M.mem0 η).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (euclidInv_le_wEnv η) hAω) (M.f_nonneg M.mem0 η))))
    (fun h ω => foldE_neg_of_even (heven b M.mem0) ω) M.m M.hm hDm hDd hD0 hDf hgrid M.hh hh0
    (fun n => ?_) (Eventually.of_forall fun n u _ => ?_) (fun n a => (M.Δ_pos n a).le)
    (fun n a ω => mEnv_nonneg _ _ _) (fun n a => continuous_mEnv _ _) (Finset.sum_nonneg fun b _ => M.hAB.γ_nonneg b)
    (gridEnvSys_paper hd hh0 hγd hΔ hC1) hcr hC2
    (Eventually.of_forall fun n u _ ω => hrange n u ω)
    (Eventually.of_forall fun n u _ => ?_) (Eventually.of_forall fun n u _ ω => ?_)
    (Eventually.of_forall fun n u hu ω => ?_) (fun n u y => fderiv ℝ (s n u) y)
    (Eventually.of_forall fun n u hu y hy => ?_) (Eventually.of_forall fun n u hu y hy => ?_) (fun R => ?_) ?_
  · -- `Σ₀`
    show specCov volume (fun j => M.h n • zE (M.m n j)) ((Ch (M.h n) : Set E).indicator (M.F n 0 M.η0)) = _
    rw [hF0]; rfl
  · -- `Σ_u`
    show specCov volume (fun j => M.h n • zE (M.m n j)) ((Ch (M.h n) : Set E).indicator (M.F n u M.η0)) = _
    congr 2
    funext ω
    simp only [hsdef, add_sub_cancel, ← hF0]
    rw [div_mul_cancel₀ _ (hFpos n 0 ω).ne']
  · -- measurability
    exact ((foldE_meas (M.fθ_meas _ (M.ptS_mem n u M.η0)) _).div
      (foldE_meas (M.fθ_meas _ (M.ptS_mem n 0 M.η0)) _)).sub_const 1
  · -- evenness
    simp only [hsdef]
    show foldE (M.h n) (M.fθ (M.ptS n u M.η0)) (-ω) / foldE (M.h n) (M.fθ (M.ptS n 0 M.η0)) (-ω) - 1 =
      foldE (M.h n) (M.fθ (M.ptS n u M.η0)) ω / foldE (M.h n) (M.fθ (M.ptS n 0 M.η0)) ω - 1
    rw [foldE_neg_of_even (heven _ (M.ptS_mem n u M.η0)), foldE_neg_of_even (heven _ (M.ptS_mem n 0 M.η0))]
  · -- `|r_u| ≤ C₂m̄_u`
    rw [hsS n u hu]
    refine ((M.rsym_bounds hB2 hΘ h0 hu).2.1 _).trans ?_
    unfold envBar
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hdvabs]
    have := mEnv_nonneg (M.h n) (M.γ a) (WithLp.ofLp ω)
    have : M.K1 Aω ≤ C2 := le_mul_of_one_le_right hK1 (by linarith)
    have := mul_nonneg (abs_nonneg (WithLp.ofLp u a)) (M.Δ_pos n a).le
    calc |WithLp.ofLp u a| * M.Δ n a * M.K1 Aω * mEnv (M.h n) (M.γ a) (WithLp.ofLp ω)
        ≤ |WithLp.ofLp u a| * M.Δ n a * C2 * mEnv (M.h n) (M.γ a) (WithLp.ofLp ω) := by gcongr
      _ = _ := by ring
  · -- the derivative
    obtain ⟨hyC, hy1⟩ := hy
    have hyn := norm_ofLp_le_of_mem_Ch hyC (M.hh n)
    have hy0 : WithLp.ofLp y ≠ 0 := by
      intro h0'
      have : y = 0 := by simpa using congrArg (WithLp.toLp 2) h0'
      rw [this, norm_zero] at hy1; linarith
    obtain ⟨D', hD', -⟩ := (M.rsym_bounds hB2 hΘ h0 hu).2.2 _ hyn hy0
    have h' : HasFDerivAt (s n u) (D'.comp ofLpCLM) y := by
      rw [hsS n u hu]; exact hD'.comp y ofLpCLM.hasFDerivAt
    rw [h'.fderiv]; exact h'.hasFDerivWithinAt
  · -- the gradient bound
    obtain ⟨hyC, hy1⟩ := hy
    have hyn := norm_ofLp_le_of_mem_Ch hyC (M.hh n)
    have hy0 : WithLp.ofLp y ≠ 0 := by
      intro h0'
      have : y = 0 := by simpa using congrArg (WithLp.toLp 2) h0'
      rw [this, norm_zero] at hy1; linarith
    obtain ⟨D', hD', hD'b⟩ := (M.rsym_bounds hB2 hΘ h0 hu).2.2 _ hyn hy0
    have h' : HasFDerivAt (s n u) (D'.comp ofLpCLM) y := by
      rw [hsS n u hu]; exact hD'.comp y ofLpCLM.hasFDerivAt
    rw [h'.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) norm_ofLpCLM_le).trans (hD'b.trans ?_)
    unfold envBar
    rw [mEnv_eq_wEnv (M.hh n) hyn, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hdvabs, mEnv_eq_wEnv (M.hh n) hyn, hC2def]
    exact le_of_eq (by ring)
  · -- the integrals over `C_h ∩ B(0,R)`
    set K2 := (1 + |Cr|) ^ 2 + (∑ a, (hi a - lo a)) ^ 2
    refine ⟨K2 * volume.real (Metric.ball (0 : E) R), Eventually.of_forall fun n u hu => ?_⟩
    have hfin : volume ((Ch (M.h n) : Set E) ∩ Metric.ball 0 R) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
    have hW0 : 0 ≤ ∑ a, (hi a - lo a) := Finset.sum_nonneg fun a _ => by
      obtain ⟨h1, h2⟩ := h0 a; linarith
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := K2) hfin fun ω _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      have e1 := hsabs n u ω
      have e2 := henvB n u hu ω
      have e3 := envBar_nonneg (Me := fun a => mEnv (M.h n) (M.γ a)) (Δ := fun a => M.Δ n a)
        (fun a x => mEnv_nonneg _ _ _) (fun a => (M.Δ_pos n a).le) (WithLp.ofLp u) ω
      rw [abs_of_nonneg (by positivity)]
      have : s n u ω ^ 2 ≤ (1 + |Cr|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
      have : envBar (fun a => mEnv (M.h n) (M.γ a)) (fun a => M.Δ n a) (WithLp.ofLp u) ω ^ 2 ≤
          (∑ a, (hi a - lo a)) ^ 2 := pow_le_pow_left₀ e3 e2 2
      linarith
    · have hK2 : 0 ≤ K2 := by positivity
      exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right measure_ball_lt_top.ne) hK2
  · -- Assumption D
    obtain ⟨c, C, hc0, hev⟩ := hAssD
    refine ⟨c, C, hc0, hev.mono fun n hn u hu => ?_⟩
    refine (hn u hu).trans (le_of_eq ?_)
    refine setIntegral_congr_fun (measurableSet_Ch _) fun ω _ => ?_
    simp only [hsdef, hFu n u hu, hF0]
    rfl

end P3FoldModelAB

end MLEJets.Bridge
