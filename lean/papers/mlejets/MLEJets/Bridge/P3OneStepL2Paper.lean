import MLEJets.Bridge.P3OneStepL2
import MLEJets.Bridge.ComposePart3Uniform
import MLEJets.Bridge.Part3SymbDiff

/-!
# Part 3: `thm:onestep` and `prop:uniform` (known smoothness, no nuisance) from the paper's hypotheses

* `P3PcUnifDiff.congr`: the differentiation input `P3PcUnifDiff` transfers along functions that agree on an open
  neighbourhood of each ball (general);
* `P3FoldModelAB.JwU`: the Whittle information `J_h(θ_u) = (c_D/2)∫_{C_h}s_{θ_u}s_{θ_u}ᵀ` of the folded model
  (`θ_u = θ₀ + Δₙu`, read in `Θ'`); `JwU_zero`: `J_h(θ₀) = Jmat`;
* `P3FoldModelAB.whittleCont`: `sup_{|u|≤T}|Δ(J_h(θ_u) - J_h(θ₀))Δ| → 0` (`p3WhittleCont_of_link` on an auxiliary
  grid record carrying `JwU`; (B1)–(B2) at `θ_u` from Assumptions A–B via `p3PcUnifDens_of_assAB`, differentiation under
  the lattice sum via `p3PcUnifDiff_of_assAB`);
* `P3FoldModelAB.calUΘ_convex`, `calUΘ_ball`: `𝒰ₙ = Δₙ⁻¹(Θ'-θ₀)` is convex and contains every ball eventually;
* `P3FoldModelAB.P3_thm_onestep_noNuis_paper` (**`thm:onestep`**, known smoothness, no nuisance) and
  `P3FoldModelAB.P3_prop_uniform_noNuis_paper` (**`prop:uniform`**, same case).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

section Congr

variable {d q r : ℕ} {P : P3Model q r} {h : ℕ → ℝ}
  {fu fu' : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ}
  {du du' : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {d2u d2u' : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ}
  {Df : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2f : ℕ → Fin q → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {ηs : P3Vec r}

/-- `P3PcUnifDiff` transfers along functions agreeing on an open neighbourhood of every ball (eventually). -/
theorem P3PcUnifDiff.congr (hd : P3PcUnifDiff P h fu' du' d2u' Df D2f ηs)
    (hag : ∀ T : ℝ, ∀ᶠ n in atTop, ∃ S : Set (Fin q → ℝ), IsOpen S ∧ Metric.closedBall 0 T ⊆ S ∧
      ∀ w ∈ S, fu n w ηs = fu' n w ηs ∧ (∀ a, du n w ηs a = du' n w ηs a) ∧
        ∀ a b, d2u n w ηs a b = d2u' n w ηs a b) :
    P3PcUnifDiff P h fu du d2u Df D2f ηs := by
  intro T
  filter_upwards [hd T, hag T] with n hn hS ω hω v hv
  obtain ⟨S, hSo, hTS, heq⟩ := hS
  obtain ⟨h1, h2, h3⟩ := hn ω hω v hv
  have hSv : S ∈ 𝓝 v := hSo.mem_nhds (hTS hv)
  refine ⟨h1.congr_of_eventuallyEq (Filter.mem_of_superset hSv fun w hw => by
      show foldSum (h n) (fu n w ηs) ω = foldSum (h n) (fu' n w ηs) ω
      rw [(heq w hw).1]), fun a => by rw [(heq v (hTS hv)).2.1 a]; exact h2 a, fun a => ⟨?_, fun b => ?_⟩⟩
  · exact (h3 a).1.congr_of_eventuallyEq (Filter.mem_of_superset hSv fun w hw => by
      show foldSum (h n) (du n w ηs a) ω = foldSum (h n) (du' n w ηs a) ω
      rw [(heq w hw).2.1 a])
  · rw [(heq v (hTS hv)).2.2 a b]; exact (h3 a).2 b

end Congr

section ScoreGamma

variable {q r : ℕ}

lemma continuous_P3act' : Continuous (P3act (q := q)) :=
  ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin q)).toLinearEquiv.toLinearMap).continuous_of_finiteDimensional

/-- **The uniform score expansion with the limit `Γ`** (the score display of `prop:uniform`): from the uniform score
expansion with `Γₙ` in coordinates (`UnifScoreApprox`) and `Γₙ → Γ`,
`sup_{|u|≤T}|Δ∇ℓₙ(θ_u) - Zₙ + Γu| → 0` in probability. -/
theorem P3Model.scoreUnif_Gamma {M : P3Model q r} {η : P3Vec r} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hU : AsymptoticStats.UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0))
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (T ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖M.score n u η ω - M.Z n M.η0 ω + P3act Γ u‖}) atTop (𝓝 0) := by
  have hA : Tendsto (fun n => ‖P3act (M.Γn n M.η0) - P3act Γ‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_P3act'.tendsto Γ).comp hΓn)
  set c := √(q : ℝ) + 1 with hcdef
  have hc : 0 < c := by positivity
  unfold AsymptoticStats.UnifScoreApprox at hU
  have hU' := hU T (ε / 2 / c) (by positivity)
  have hev : ∀ᶠ n in atTop, ‖P3act (M.Γn n M.η0) - P3act Γ‖ * max T 0 < ε / 2 := by
    have := hA.mul_const (max T 0)
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with n hn
  refine measure_mono fun ω hω => ?_
  obtain ⟨u, hu, hεu⟩ := hω
  refine ⟨u.ofLp, (norm_le_norm_toLp u.ofLp).trans (by simpa using hu), ?_⟩
  set x := M.score n u η ω - M.Z n M.η0 ω + P3act (M.Γn n M.η0) u
  have e1 : M.score n u η ω - M.Z n M.η0 ω + P3act Γ u = x - (P3act (M.Γn n M.η0) - P3act Γ) u := by
    rw [show (P3act (M.Γn n M.η0) - P3act Γ) u = P3act (M.Γn n M.η0) u - P3act Γ u from rfl]
    simp only [x]; abel
  have hTu : ‖u‖ ≤ max T 0 := hu.trans (le_max_left _ _)
  have h2 : ‖(P3act (M.Γn n M.η0) - P3act Γ) u‖ < ε / 2 :=
    lt_of_le_of_lt ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hTu (norm_nonneg _))) hn
  have h3 : ε / 2 ≤ ‖x‖ := by
    rw [e1] at hεu
    have := norm_sub_le x ((P3act (M.Γn n M.η0) - P3act Γ) u)
    linarith
  have hx : ‖x‖ ≤ c * ‖WithLp.ofLp x‖ := by
    have h := norm_toLp_le_sqrt (WithLp.ofLp x)
    rw [WithLp.toLp_ofLp] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have e2 : WithLp.ofLp x = WithLp.ofLp (M.score n (WithLp.toLp 2 u.ofLp) η ω) -
      (WithLp.ofLp (M.Z n M.η0 ω) - M.Γn n M.η0 *ᵥ u.ofLp) := by
    simp only [x, WithLp.toLp_ofLp, WithLp.ofLp_add, WithLp.ofLp_sub, ofLp_P3act]; abel
  rw [← e2, div_le_iff₀ hc]
  linarith

end ScoreGamma

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- `f_{θ_u,η}` (read in `Θ'`). -/
noncomputable def fuS (n : ℕ) (v : Fin q → ℝ) (e : P3Vec r) : (Fin d → ℝ) → ℝ :=
  M.fθ (M.ptS n (WithLp.toLp 2 v) e)

/-- `∂_af_{θ_u,η}` (read in `Θ'`). -/
noncomputable def duS (n : ℕ) (v : Fin q → ℝ) (e : P3Vec r) (a : Fin q) : (Fin d → ℝ) → ℝ :=
  M.dθ (M.ptS n (WithLp.toLp 2 v) e) a

/-- `∂_a∂_bf_{θ_u,η}` (read in `Θ'`). -/
noncomputable def d2uS (n : ℕ) (v : Fin q → ℝ) (e : P3Vec r) (a b : Fin q) : (Fin d → ℝ) → ℝ :=
  M.d2θ (M.ptS n (WithLp.toLp 2 v) e) a b

/-- **The Whittle information at `θ_u = θ₀ + Δₙu`**: `J_h(θ_u,η)_{ab} = (c_D/2)∫_{C_h}s_{θ_u,a}s_{θ_u,b}`,
`s_{θ,a} = (∂_af_θ)_h/f_{θ,h}` (at `θ_u ∈ Θ'`, which holds on `𝒰ₙ`). -/
noncomputable def JwU (cD : ℝ) (n : ℕ) (u : P3Vec q) (e : P3Vec r) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0,
    p3SymU M.h M.fuS M.duS e n u.ofLp a ω * p3SymU M.h M.fuS M.duS e n u.ofLp b ω

/-- An auxiliary grid record carrying the Whittle information `JwU` (its other atoms are not used). -/
noncomputable def whittleGrid (P : P3Model q r) (cD : ℝ) : P3Grid P where
  Jw := M.JwU cD
  AssAB _ := True
  AssABunif := True
  AssC1 := True
  envSys := True
  symb := True
  idInt _ _ := 0
  AssH _ := True
  AssH2 := True
  bandK := True
  AssKiii := True

variable {M}

/-- `J_h(θ₀,η₀)` is the Whittle information `Jmat` of Assumption C. -/
lemma JwU_zero (cD : ℝ) (n : ℕ) : M.JwU cD n 0 M.η0 = M.Jmat cD n := by
  ext a b
  simp only [JwU, Jmat, sym0, p3Sym, p3SymU, fuS, duS, of_apply, WithLp.ofLp_zero, WithLp.toLp_zero,
    M.ptS_zero_eta0]

/-- The folded Whittle symbols at `θ_u` lie in `L²(C_h)` (bounded by Assumptions A–B, measurable). -/
lemma memL2_symU (e : P3Vec r) (n : ℕ) (u : Fin q → ℝ) (a : Fin q) :
    MemLp (p3SymU M.h M.fuS M.duS e n u a) 2 (volume.restrict (gridCube (d := d) (M.h n) 0)) := by
  have hD := p3DensU_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) Set.univ (fun n u _ e _ => M.ptS_mem n _ e)
  exact memLp_two_foldSum_div hD.c_pos (hD.lo n u trivial e trivial) (hD.hi n u trivial e trivial) hD.s_gt
    (hD.γ_nonneg a) (M.hh n) (M.hh1 n) hD.A_nonneg (hD.d1 n u trivial e trivial a)
    (M.fθ_meas _ (M.ptS_mem n _ e)) (M.dθ_meas _ (M.ptS_mem n _ e) a) (MLEJets.volume_gridCube_ne_top _ 0)

/-- **Whittle continuity at `η₀`** (proof of `prop:uniform`): `sup_{|u|≤T}|Δ(J_h(θ_u) - J_h(θ₀))Δ| → 0` from
Assumptions A–B (with the `C²` clause) and the envelope system of the norming. -/
theorem whittleCont (hB : M.AssBC2) (P : P3Model q r) (hPΔ : P.Δ = M.Δ) {cD Ae : ℝ} (hcD : 0 ≤ cD)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Ae)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ a b,
      |P3norm (P.Δ n) (M.JwU cD n u M.η0 - M.JwU cD n 0 M.η0) a b| ≤ ε := by
  have U : P3GridUnifLink (M.whittleGrid P cD) M.η0 M.h M.fuS M.duS cD :=
    ⟨hcD, fun n u a => memL2_symU M.η0 n u a, fun _ _ _ _ => rfl⟩
  have hdens : P3PcUnifDens M.fuS M.duS M.d2uS M.γ M.η0 :=
    p3PcUnifDens_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) M.η0
      (fun n => M.ptS_mem n _ _) (fun n => by simp only [WithLp.toLp_zero]; exact M.ptS_zero n _)
      (fun T => Eventually.of_forall fun n u _ => M.ptS_mem n _ _)
  have hd0 := p3PcUnifDiff_of_assAB M.hABc hB P M.h M.hh M.θc M.η0 (fun T => by rw [hPΔ]; exact ball_sub_Uc hΔ T)
  have hdiff := hd0.congr (fu := M.fuS) (du := M.duS) (d2u := M.d2uS) fun T => by
    filter_upwards [ball_sub_Uc hΔ T] with n hn
    refine ⟨M.Uc n, M.isOpen_Uc hB n, hn, fun w hw => ?_⟩
    have hp := M.ptS_eq hw
    rw [hPΔ]
    exact ⟨by simp only [fuS, hp]; rfl, fun a => by simp only [duS, hp]; rfl,
      fun a b => by simp only [d2uS, hp]; rfl⟩
  have hES' : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => P.Δ n a) Ae := by
    rw [hPΔ]; exact hES
  exact p3WhittleCont_of_link (G := M.whittleGrid P cD) U M.hh M.hh1 (fun n a => by rw [hPΔ]; exact (M.Δ_pos n a).le)
    hES' hdens hdiff

/-- `𝒰ₙ = Δₙ⁻¹(Θ'-θ₀)` (at `η₀`) is convex when `Θ'` is. -/
lemma calUΘ_convex (hconv : Convex ℝ M.Θ') (n : ℕ) : Convex ℝ (M.calUΘ n) := by
  intro u hu v hv a b ha hb hab
  have := hconv hu hv ha hb hab
  show M.pt n (a • u + b • v) M.η0 ∈ M.Θ'
  convert this using 1
  refine Prod.ext ?_ ?_
  · ext i
    simp [pt_fst]
    have : a * M.ϑ0.ofLp i + b * M.ϑ0.ofLp i = M.ϑ0.ofLp i := by rw [← add_mul, hab, one_mul]
    linear_combination -this
  · simp only [pt_snd, Prod.snd_add, Prod.smul_snd, ← add_smul, hab, one_smul]

/-- `𝒰ₙ` contains every ball eventually (`Θ'` open, `Δₙ → 0`). -/
lemma calUΘ_ball (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ M.calUΘ n := by
  filter_upwards [ball_sub_Uc hΔ T] with n hn u hu
  have hu' : u.ofLp ∈ M.Uc n := hn (by
    rw [mem_closedBall_zero_iff] at hu ⊢
    exact (norm_le_norm_toLp u.ofLp).trans (by simpa using hu))
  show M.pt n u M.η0 ∈ M.Θ'
  have e := M.pt_toLp n u.ofLp M.η0
  rw [WithLp.toLp_ofLp] at e
  rw [e]; exact hu'

/-- **`thm:onestep` (known smoothness, no nuisance), `L²` route, from the paper's hypotheses.** Folded model `M` without
nuisance (`r = 0`), Assumptions A–C (`M.hAB` on `Θ'` with the `C²` clause `hB`, (A3') `hfω`/`hfω'`, (B2) at `θ₀`
`hgω`/`hgω'`, evenness `hfe`/`hde`, `γ_a ≤ d/2`; `hC1`, `hC2`, `hΓ`), `Θ'` open (`M.isOpen`) convex (`hconv`), the
design `G_h = hℤ^d ∩ D` (`D` measurable, bounded, `|D̄| > 0`, `|∂D| = 0`), `h → 0`; standing: `q ≥ 1`, `d ≥ 1`,
`Nₙ > 0`, no noise coordinate. Norming `Δ_h = diag(J_h)^{-1/2}` (`M' = M.withJNorm c_D`). For a pilot
`ũ = Δₙ⁻¹(θ̃-θ₀) = O_P(1)` under `P₀` and `Î ∈ {Iₙ(ũ), J_h(θ̃)}` (exact or Whittle information at the pilot), the
one-step estimator `T = ũ + (ΔÎΔ)⁻¹Δ∇ℓₙ(ũ)` (`T = ũ` if `θ̃ ∉ Θ'` or `Î` singular) satisfies
`T = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `T ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_onestep_noNuis_paper (M : P3FoldModelAB q 0 d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q 0 M.N) (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hconv : Convex ℝ M.Θ') (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      P3OP (P.QM P.η0) ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) P.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      P.IsOneStep P.η0 M'.calUΘ ut Ihat T →
      P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
        TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD M' P ut Ihat T hpilot hIh hT
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  obtain ⟨hL, hHC, hΓn, -, -, hinfo⟩ := onestep_ingredients_noNuis M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ := p3JwUnif_of_whittleCont (G := M'.whittleGrid P cD) (ηs := P.η0)
    (whittleCont (M := M') hB P rfl hcD.le hES hΔs)
    ((tendsto_const_nhds (x := (0 : Matrix (Fin q) (Fin q) ℝ))).congr fun n => by
      show (0 : Matrix (Fin q) (Fin q) ℝ) = P3norm (P.Δ n) (M'.JwU cD n 0 P.η0 - M'.JwU cD n 0 P.η0)
      rw [sub_self]; ext i j; simp [P3norm_apply])
    (by
      have e : (fun n => P3norm (P.Δ n) (P.Info n 0 P.η0 - M'.JwU cD n 0 P.η0)) =
          fun n => P.Γn n P.η0 - P3norm (M'.Δ n) (M.Jmat cD n) := funext fun n => by
        rw [P3norm_sub, show P.η0 = M'.η0 from rfl, JwU_zero]; rfl
      show Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 P.η0 - M'.JwU cD n 0 P.η0)) atTop (𝓝 0)
      rw [e]; simpa using hΓn.sub hC2)
  have hU := hypUniformWhittle_of_unif (G := M'.whittleGrid P cD) (nobs := nobs) hJ (hinfo P.η0 hHC)
  have hadm : P.AdmissibleI P.η0 ut Ihat := by
    intro i j
    rcases hIh with rfl | rfl
    · simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      intro ε hε; simp [hε.ne']
    · exact P3_oP_of_OP_unif (P.QM P.η0) (fun n u => P3norm (P.Δ n) (M'.JwU cD n u M'.η0 - P.Info n u P.η0) i j)
        ut (fun T ε hε => (hU hL T ε hε).mono fun n hn u hu => hn u hu i j) hpilot
  exact P3_thm_onestep_noNuis_adm M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ M'.calUΘ (calUΘ_convex (M := M') hconv)
    (calUΘ_ball (M := M') hΔs) ut Ihat T hpilot hadm hT

/-- **`prop:uniform` (known smoothness, no nuisance), `L²` route, from the paper's hypotheses** (those of
`P3_thm_onestep_noNuis_paper`): with `θ_u = θ₀ + Δₙu`, for every `T`, under `P₀`,
`sup_{|u|≤T}|Δ∇ℓₙ(θ_u) - Zₙ + Γu| → 0` in probability, and `sup_{|u|≤T}` of the entries of `ΔIₙ(θ_u)Δ - Γ` and of
`ΔJ_h(θ_u)Δ - Γ` tends to `0`. -/
theorem P3_prop_uniform_noNuis_paper (M : P3FoldModelAB q 0 d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q 0 M.N) (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hconv : Convex ℝ M.Θ') (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => P.QM P.η0 {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖P.score n u P.η0 ω - P.Z n P.η0 ω + P3act Γ u‖}) atTop (𝓝 0)) ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (P.Info n u P.η0) - Γ) i j| ≤ ε ∧ |(P3norm (P.Δ n) (M'.JwU cD n u M'.η0) - Γ) i j| ≤ ε) := by
  intro cD M' P
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  obtain ⟨hL, hHC, hΓn, -, hscore, hinfo⟩ := onestep_ingredients_noNuis M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
  have hJ := p3JwUnif_of_whittleCont (G := M'.whittleGrid P cD) (ηs := P.η0)
    (whittleCont (M := M') hB P rfl hcD.le hES hΔs)
    ((tendsto_const_nhds (x := (0 : Matrix (Fin q) (Fin q) ℝ))).congr fun n => by
      show (0 : Matrix (Fin q) (Fin q) ℝ) = P3norm (P.Δ n) (M'.JwU cD n 0 P.η0 - M'.JwU cD n 0 P.η0)
      rw [sub_self]; ext i j; simp [P3norm_apply])
    (by
      have e : (fun n => P3norm (P.Δ n) (P.Info n 0 P.η0 - M'.JwU cD n 0 P.η0)) =
          fun n => P.Γn n P.η0 - P3norm (M'.Δ n) (M.Jmat cD n) := funext fun n => by
        rw [P3norm_sub, show P.η0 = M'.η0 from rfl, JwU_zero]; rfl
      show Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 P.η0 - M'.JwU cD n 0 P.η0)) atTop (𝓝 0)
      rw [e]; simpa using hΓn.sub hC2)
  refine ⟨fun T ε hε => P3Model.scoreUnif_Gamma (M := P) ((hscore P.η0 hHC).unifScoreApprox hc.toP3IsCovAt.isGaussian.toModel)
    hΓn T ε hε, fun T ε hε => ?_⟩
  have hI := hinfo P.η0 hHC T (ε / 2) (by positivity)
  have hJ' := hJ T (ε / 2) (by positivity)
  have hT0 : Tendsto (fun n => P.Γn n P.η0 - Γ) atTop (𝓝 0) := by simpa using hΓn.sub_const Γ
  have hG : ∀ᶠ n in atTop, ∀ i j, |(P.Γn n P.η0 - Γ) i j| ≤ ε / 2 := eventually_all.2 fun i => eventually_all.2 fun j => by
    have hij : Tendsto (fun n => (P.Γn n P.η0 - Γ) i j) atTop (𝓝 0) := by
      exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hT0
    exact (hij.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < ε / 2 by positivity))).mono fun n hn => by
      simpa [Real.dist_eq] using hn
  filter_upwards [hI, hJ', hG] with n h1 h2 h3 u hu i j
  have a1 := abs_le.1 (h1 u hu i j); have a3 := abs_le.1 (h3 i j)
  have a2 := abs_le.1 (show |(P3norm (P.Δ n) (M'.JwU cD n u M'.η0) - P.Γn n P.η0) i j| ≤ ε / 2 from h2 u hu i j)
  simp only [Matrix.sub_apply] at a1 a2 a3 ⊢
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

end P3FoldModelAB

end MLEJets.Bridge
