import MLEJets.Bridge.GridCompanionPilotJ

/-!
# The companion design with the taper hitting the grid only eventually; the paper's domain `D`

`GridDesignPaper.chi_hit` asks that the grid `h_N ℤ^d` meet `{χ ≠ 0}` for every `N`. The companion paper only asks
`χ ≢ 0` with `supp χ` a closed subset of `int D`; then the grid meets `{χ ≠ 0}` for all small `h` only.

* `GridDesignPaperEv`, `GridModelPaperEv`: the companion design/model with `chi_hit` only eventually in `N`.
* `GridDesign.shift`, `GridModelPaperEv.exists_shift`: dropping the first `N₀` stages gives a `GridModelPaper`.
* **`grid_rates_J_compRate_ev`**: companion Theorem 5(a) (all coordinates `O_P` of their rates) under
  `GridModelPaperEv` (reindexing; `O_P` only sees large `N`).
* `eventually_chi_hit`: a continuous `χ` with `χ x₀ ≠ 0` meets the grid `h_N ℤ^d` eventually when `h_N → 0⁺`.
* `exists_taper_interior_paper`: the paper's `D` (bounded, `|D̄| > 0`, `D ⊆ cl(int D)`) carries a smooth taper with
  compact support in `int D`, inside a cube, `χ ≢ 0`.
* **`P3FoldModelABH.compPilotJ_OP_ev`**, **`grid_paper_F_unified_companion_ev`**: the known-`ν` (b) clause with the
  companion pilot under `GridModelPaperEv`.
* **`MaternNuisD3.grid_paper_F_unified_matern_companion_paperD`**: the Matérn (`1 ≤ d ≤ 3`) instance with the paper's
  `D` (`D ⊆ cl(int D)`, no ball about `0`): a taper in `int D` exists, and the pilot clause holds with no taper
  hypothesis.

All class 1 (no `sorry`, no `axiom`).
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

noncomputable section

namespace Microergodic

variable {d J : ℕ}

/-- **The companion's grid design, with the grid meeting `{χ ≠ 0}` only for large `N`.** -/
structure GridDesignPaperEv (D : GridDesign d J) : Prop where
  L_pos : 0 < D.L
  K0_pos : 0 < D.K₀
  c_pos : 0 < D.c
  c_lt_one : D.c < 1
  h_pos : ∀ N, 0 < D.h N
  h_tendsto : Tendsto D.h atTop (𝓝 0)
  chi_smooth : ContDiff ℝ (⊤ : ℕ∞) D.χ
  chi_compact : HasCompactSupport D.χ
  chi_cube : ∃ a : Freq d, tsupport D.χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + D.L}
  pts_inj : ∀ N, Function.Injective (D.pts N)
  pts_cover : ∀ N (m : Fin d → ℤ), D.χ (gridPt (D.h N) m) ≠ 0 → ∃ i, D.pts N i = m
  /-- the grid meets `{χ ≠ 0}` for all large `N` -/
  chi_hit_ev : ∀ᶠ N in atTop, ∃ m : Fin d → ℤ, D.χ (gridPt (D.h N) m) ≠ 0

/-- **The companion model, with `chi_hit` only eventually.** -/
structure GridModelPaperEv (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  design : GridDesignPaperEv D
  basis : AssC D.b e β γ γR
  density : AssAB f D.b μ β γR
  d_pos : 0 < d
  two_beta : (d : ℝ) < 2 * β
  gamma_zero : γ 0 = 0
  gamma_mono : StrictMono γ
  gamma_le : ∀ j, γ j ≤ d / 2
  gammaR : (d : ℝ) / 2 < γR

/-- The design with the first `N₀` stages dropped. -/
def GridDesign.shift (D : GridDesign d J) (N₀ : ℕ) : GridDesign d J where
  L := D.L
  K₀ := D.K₀
  c := D.c
  h := fun N => D.h (N + N₀)
  n := fun N => D.n (N + N₀)
  pts := fun N => D.pts (N + N₀)
  χ := D.χ
  b := D.b

/-- Every `GridModelPaper` is a `GridModelPaperEv`. -/
theorem GridModelPaper.toEv {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR) :
    GridModelPaperEv D f μ e β γ γR where
  design := ⟨M.design.L_pos, M.design.K0_pos, M.design.c_pos, M.design.c_lt_one, M.design.h_pos,
    M.design.h_tendsto, M.design.chi_smooth, M.design.chi_compact, M.design.chi_cube, M.design.pts_inj,
    M.design.pts_cover, Eventually.of_forall M.design.chi_hit⟩
  basis := M.basis
  density := M.density
  d_pos := M.d_pos
  two_beta := M.two_beta
  gamma_zero := M.gamma_zero
  gamma_mono := M.gamma_mono
  gamma_le := M.gamma_le
  gammaR := M.gammaR

/-- **Dropping the first stages gives the companion model.** -/
theorem GridModelPaperEv.exists_shift {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaperEv D f μ e β γ γR) :
    ∃ N₀, GridModelPaper (D.shift N₀) f μ e β γ γR := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 M.design.chi_hit_ev
  refine ⟨N₀, ⟨⟨M.design.L_pos, M.design.K0_pos, M.design.c_pos, M.design.c_lt_one,
    fun N => M.design.h_pos (N + N₀), ?_, M.design.chi_smooth, M.design.chi_compact, M.design.chi_cube,
    fun N => M.design.pts_inj (N + N₀), fun N => M.design.pts_cover (N + N₀),
    fun N => hN₀ (N + N₀) (Nat.le_add_left _ _)⟩, M.basis, M.density, M.d_pos, M.two_beta, M.gamma_zero,
    M.gamma_mono, M.gamma_le, M.gammaR⟩⟩
  exact (tendsto_add_atTop_iff_nat (f := D.h) N₀).2 M.design.h_tendsto

/-- `O_P` of a reindexed family transfers back. -/
theorem isBigOP_of_shift {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {E : Type*} [SeminormedAddCommGroup E] {X : ∀ N, Ω N → E} {r : ℕ → ℝ} (N₀ : ℕ)
    (H : IsBigOP (fun N => P (N + N₀)) atTop (fun N => X (N + N₀)) (fun N => r (N + N₀))) :
    IsBigOP P atTop X r := by
  intro δ hδ
  obtain ⟨M, hM⟩ := H δ hδ
  obtain ⟨a, ha⟩ := eventually_atTop.1 hM
  refine ⟨M, eventually_atTop.2 ⟨a + N₀, fun b hb => ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + N₀ := ⟨b - N₀, by omega⟩
  exact ha k (by omega)

/-- **Companion Theorem 5(a) (every coordinate at its rate) with `χ` hitting the grid only eventually.** -/
theorem grid_rates_J_compRate_ev (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaperEv D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (j : Fin (J + 1)) :
    IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j) (fun N => compRate d γ (D.h N) j) := by
  obtain ⟨N₀, Ms⟩ := M.exists_shift
  exact isBigOP_of_shift N₀ (grid_rates_J_compRate (D.shift N₀) f μ e β γ γR Ms
    (Ω := fun N => Ω (N + N₀)) (P := fun N => P (N + N₀)) (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀)) j)

/-- **A continuous function nonzero at `x₀` is nonzero at a point of `h_N ℤ^d` for all large `N`** (`h_N → 0⁺`):
the rounding `h_N ⌊x₀/h_N⌉` tends to `x₀`. -/
theorem eventually_chi_hit {χ : Freq d → ℝ} (hχ : Continuous χ) {x₀ : Freq d} (hx₀ : χ x₀ ≠ 0) {h : ℕ → ℝ}
    (hpos : ∀ N, 0 < h N) (htend : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ N in atTop, ∃ m : Fin d → ℤ, χ (gridPt (h N) m) ≠ 0 := by
  set y : ℕ → Freq d := fun N => gridPt (h N) (fun i => round (x₀ i / h N))
  have hy : Tendsto y atTop (𝓝 x₀) := by
    have hc : Tendsto (fun N => fun i : Fin d => h N * (round (x₀ i / h N) : ℝ)) atTop
        (𝓝 (WithLp.ofLp x₀)) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      have hb : Tendsto (fun N => h N / 2) atTop (𝓝 0) := by simpa using htend.div_const 2
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hb)
      have hN := hpos N
      have h1 := abs_sub_round (x₀ i / h N)
      rw [Real.norm_eq_abs]
      have e : h N * (round (x₀ i / h N) : ℝ) - WithLp.ofLp x₀ i = -(h N * (x₀ i / h N - round (x₀ i / h N))) := by
        field_simp; ring
      rw [e, abs_neg, abs_mul, abs_of_pos hN]
      nlinarith
    have := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _).comp hc
    simpa [y, gridPt, latticePt, Function.comp_def] using this
  have hev := (hχ.tendsto x₀).comp hy |>.eventually (isOpen_ne.mem_nhds hx₀)
  exact hev.mono fun N hN => ⟨_, hN⟩

end Microergodic

namespace MLEJets.Bridge

/-- **The paper's domain carries an interior taper**: if `D` has `|D̄| > 0` and `D ⊆ cl(int D)` (`sec:setting`),
there is a smooth, compactly supported `χ` with `tsupport χ ⊆ int D`, inside a cube of side `L > 0`, and
`χ(x₀) ≠ 0` at some `x₀` (`χ ≢ 0`, the companion's condition). -/
theorem exists_taper_interior_paper {d : ℕ} {Dd : Set (Freq d)} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hcl : Dd ⊆ closure (interior Dd)) :
    ∃ (χ : Freq d → ℝ) (Lc : ℝ), 0 < Lc ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc}) ∧ tsupport χ ⊆ interior Dd ∧
      ∃ x₀, χ x₀ ≠ 0 := by
  have hne : (closure Dd).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, measure_empty, ENNReal.toReal_zero] at hDd0
    exact lt_irrefl _ hDd0
  have hint : (interior Dd).Nonempty := by
    obtain ⟨x, hx⟩ := closure_nonempty_iff.1 hne
    exact closure_nonempty_iff.1 ⟨x, hcl hx⟩
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  obtain ⟨χ, hχ, hsupp, -, h1, -⟩ := GaussianLean.Taper.exists_taper x₀ hr
  refine ⟨χ, 2 * r, by positivity, hχ.smooth, hχ.compact, ⟨WithLp.toLp 2 fun i => x₀ i - r, fun x hx i => ?_⟩,
    hsupp.trans hball, x₀, by rw [h1]; exact one_ne_zero⟩
  have hd : dist x x₀ < r := hsupp hx
  have hi : |x i - x₀ i| ≤ ‖x - x₀‖ := by simpa using abs_apply_le_norm (x - x₀) i
  rw [← dist_eq_norm] at hi
  have := abs_lt.1 (lt_of_le_of_lt hi hd)
  simp only [PiLp.toLp_apply]
  constructor <;> linarith [this.1, this.2]

end MLEJets.Bridge

/-! ## The companion pilot under `GridModelPaperEv` -/

namespace MLEJets.Bridge

variable {q r d J : ℕ}

namespace P3FoldModelABH

variable {M : P3FoldModelABH q r d} {L K₀ c : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- `sig_eq_companionJ` under `GridModelPaperEv` (the covariance does not see the taper). -/
theorem sig_eq_companionJ_ev (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (Mc : GridModelPaperEv (M.compDesignJ L K₀ c χ b) M.fC μ e β γ γR) (cD : ℝ) (n : ℕ) :
    (M.toAB.withJNorm cD).toFoldCov.toCovData.Sig n 0 (M.toAB.withJNorm cD).toFoldCov.toCovData.η0 =
      (M.compDesignJ L K₀ c χ b).S M.fC n := by
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  set M' := M.toAB.withJNorm cD
  have hF : M'.F n 0 M'.η0 = foldE (M.h n) (CompanionLoc.gE M.fC) := by
    rw [M.gE_fC hfe]
    show foldE (M'.h n) (M'.fθ (M'.ptS n 0 M'.η0)) = _
    rw [M'.ptS_zero_eta0]
    show foldE (M.h n) (M.toAB.fθ (M.ϑ0, M.η0)) = _
    rw [P3FoldModelABH.toAB_fθ _ M.η0_mem]
  show specCov volume (fun j => M'.h n • zE (M'.m n j)) ((Ch (M'.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (M'.F n 0 M'.η0)) = _
  rw [hF]
  show specCov volume (fun j => M.h n • zE (M.m n j)) ((Ch (M.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (foldE (M.h n) (CompanionLoc.gE M.fC))) = _
  rw [specCov_grid_eq_covMat (CompanionLoc.dotB d) (M.hh n) CompanionLoc.dotB_apply (M.m n)
    (Ms.foldDens_gE (M.hh n) (M.hh1 n))]
  exact (CompanionLoc.gridCov_eq_covMat (Ms.density.integrable Ms.two_beta) (M.h n) (M.m n)).symm

/-- `hasLaw_stageJ` under `GridModelPaperEv`. -/
theorem hasLaw_stageJ_ev (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (Mc : GridModelPaperEv (M.compDesignJ L K₀ c χ b) M.fC μ e β γ γR) (cD : ℝ)
    (A : P3Atoms q r (M.toAB.withJNorm cD).toFoldCov.toCovData.N) (n : ℕ) :
    HasLaw (fun ω : (M.toAB.withJNorm cD).toFoldCov.toCovData.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((M.compDesignJ L K₀ c χ b).n n))))
      (multivariateGaussian 0 ((M.compDesignJ L K₀ c χ b).S M.fC n))
      (((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).η0) := by
  set Dc := (M.toAB.withJNorm cD).toFoldCov.toCovData
  have hmeas : Measurable (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  refine ⟨hmeas.aemeasurable, ?_⟩
  show (Measure.infinitePi fun n => Dc.law n 0 Dc.η0).map
    (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) = _
  have e : (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) =
      (WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ fun ω : Dc.Ω => ω n := rfl
  rw [e, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_pi_apply n),
    Measure.infinitePi_map_eval]
  unfold P3CovData.law
  rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
  have e2 : ((WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ WithLp.ofLp) = id := by
    funext x; simp
  rw [e2, Measure.map_id]
  exact congrArg _ (sig_eq_companionJ_ev hfe Mc cD n)

/-- **The companion pilot is `O_P(1)` under the truth, with `χ` hitting the grid only eventually.** -/
theorem compPilotJ_OP_ev (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (Mc : GridModelPaperEv (M.compDesignJ L K₀ c χ b) M.fC μ e β γ γR) (cD : ℝ)
    {g : (Fin (J + 1) → ℝ) → P3Vec q} (hg : M.LinkOK cD μ γ g)
    (A : P3Atoms q r (M.toAB.withJNorm cD).toFoldCov.toCovData.N) :
    P3OP (((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).η0)
      (M.compPilotJ L K₀ c χ b cD g) := by
  set Pm := (M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A
  set D := M.compDesignJ L K₀ c χ b
  have hR := fun j => grid_rates_J_compRate_ev D M.fC μ e β γ γR Mc (Ω := fun _ => Pm.Ω)
    (P := fun _ => Pm.QM Pm.η0)
    (fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin (D.n N))))
    (fun N => hasLaw_stageJ_ev hfe Mc cD A N) j
  intro ε hε
  have hδ : (0 : ENNReal) < ENNReal.ofReal (ε / (J + 1)) := by
    rw [ENNReal.ofReal_pos]; positivity
  choose Mj hMj using fun j => hR j _ hδ
  obtain ⟨K', hK'⟩ := hg (∑ j, |Mj j|)
  refine ⟨K', ((Filter.eventually_all.2 hMj).and hK').mono fun n ⟨hn, hL⟩ => ?_⟩
  have hsub : {ω | K' < ‖M.compPilotJ L K₀ c χ b cD g n ω‖} ⊆
      ⋃ j, {ω | Mj j * ‖compRate d γ (D.h n) j‖ < ‖D.est n (WithLp.toLp 2 (ω n) :
        EuclideanSpace ℝ (Fin (D.n n))).ofLp j - μ j‖} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hc
    have hx : ∀ j, |D.est n (ω n) j - μ j| ≤ (∑ j, |Mj j|) * ‖compRate d γ (M.h n) j‖ := by
      intro j
      have h1 := hc j
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Mj j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))
    exact absurd (hL _ hx) (not_le.2 hω)
  calc Pm.QM Pm.η0 {ω | K' < ‖M.compPilotJ L K₀ c χ b cD g n ω‖}
      ≤ ∑ j, Pm.QM Pm.η0 {ω | Mj j * ‖compRate d γ (D.h n) j‖ < ‖D.est n (WithLp.toLp 2 (ω n) :
        EuclideanSpace ℝ (Fin (D.n n))).ofLp j - μ j‖} := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _j : Fin (J + 1), ENNReal.ofReal (ε / (J + 1)) := Finset.sum_le_sum fun j _ => hn j
    _ = ENNReal.ofReal ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; push_cast; field_simp

end P3FoldModelABH

end MLEJets.Bridge

/-! ## The general `AssHSU` family, `χ` hitting the grid eventually -/

namespace MLEJets.Bridge

open Set GaussianLean.L2Compression MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section unified

variable {p r d : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`grid_paper_F_unified_companion` with the companion model `GridModelPaperEv`**: the taper need only meet the
grid for all small `h` (any `χ ≢ 0` supported in `int D`), not at every stage. -/
theorem grid_paper_F_unified_companion_ev (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (As : P3Atoms (p + 1) r N) (nobs : ℕ → ℝ)
    -- the companion's conditions, for the slice density at the truth
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR : ℝ}
    (Mc : GridModelPaperEv ((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).compDesignJ
      Lc K₀ cc χ b) (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).fC μ e β γc γR)
    {g : (Fin (J + 1) → ℝ) → P3Vec (p + 1)}
    (hg : (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).LinkOK
      ((volume (closure Dd)).toReal / (2 * π) ^ d) μ γc g) :
    type_of% (fun (ηs : P3Vec r) (hηs : ηs ∈ H) Ihat T =>
      (grid_paper_F_unified'' hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
        A As nobs).1.2.2 ηs hηs
        ((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).compPilotJ Lc K₀ cc χ b
          ((volume (closure Dd)).toReal / (2 * π) ^ d) g) Ihat T
        (P3FoldModelABH.compPilotJ_OP_ev ((hH.E η0 hH.η0_mem).even x₀ hx₀) Mc _ hg _)
        (P3FoldModelABH.compPilotJ_stage _ _ _)) :=
  fun (ηs : P3Vec r) (hηs : ηs ∈ H) Ihat T =>
      (grid_paper_F_unified'' hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
        A As nobs).1.2.2 ηs hηs
        ((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).compPilotJ Lc K₀ cc χ b
          ((volume (closure Dd)).toReal / (2 * π) ^ d) g) Ihat T
        (P3FoldModelABH.compPilotJ_OP_ev ((hH.E η0 hH.η0_mem).even x₀ hx₀) Mc _ hg _)
        (P3FoldModelABH.compPilotJ_stage _ _ _)

end unified

end MLEJets.Bridge


/-! ## The Matérn instance with the paper's domain -/

namespace MLEJets.Bridge.MaternGrid

open Metric

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d)

/-- The companion design conditions on the MLE-jets grid, with the taper meeting the grid only eventually. -/
theorem design_compDesign_ev {L K₀ c : ℝ} {χ : Freq d → ℝ} {b : Fin 1 → Freq d → ℝ} {Dd : Set (Freq d)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχev : ∀ᶠ N in atTop, ∃ m : Fin d → ℤ, χ (gridPt (P.h N) m) ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k) :
    GridDesignPaperEv (P.compDesign L K₀ c χ b) where
  L_pos := hL
  K0_pos := hK₀
  c_pos := hc0
  c_lt_one := hc1
  h_pos := P.hh
  h_tendsto := hh0
  chi_smooth := hχs
  chi_compact := hχc
  chi_cube := hcube
  pts_inj := P.hm
  pts_cover N m hm := by
    have h1 : gridPt (P.h N) m ∈ Dd := hχD (subset_tsupport _ hm)
    rw [gridPt, latticePt_eq_smul_zE] at h1
    exact (hgrid N m).1 h1
  chi_hit_ev := hχev

/-- **The companion model for the Matérn density with the taper meeting the grid only eventually.** -/
theorem gridModelEv_matern (hd : 1 ≤ d) (hd3 : d ≤ 3) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχev : ∀ᶠ N in atTop, ∃ m : Fin d → ℤ, χ (gridPt (P.h N) m) ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k) :
    GridModelPaperEv (P.compDesign L K₀ c χ P.bM) P.fC P.μM eM P.pw (fun _ => 0) 2 where
  design := P.design_compDesign_ev hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχev hgrid
  basis := P.assC_bM (by omega)
  density := P.assAB_fC
  d_pos := by omega
  two_beta := by unfold pw; have := P.ν_pos; linarith
  gamma_zero := rfl
  gamma_mono := fun i j h => absurd h (by rw [Fin.lt_def]; have := i.isLt; have := j.isLt; omega)
  gamma_le _ := by positivity
  gammaR := by
    have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
    linarith

end MaternParams

end MLEJets.Bridge.MaternGrid

namespace MLEJets.Bridge

open Set GaussianLean.L2Compression MLEJets.Partials19b MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternNuisD3

variable {d : ℕ} {τ₀ β₀ : ℝ} {c η0 : P3Vec 1} {ρ ρ' : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The companion model for the Matérn slice, taper meeting the grid eventually.** -/
theorem slM_companion_model_ev (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
    (hη0 : η0 ∈ Metric.closedBall c ρ) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))
    (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {Dd : Set (Freq d)}
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {L K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχev : ∀ᶠ n in atTop, ∃ k : Fin d → ℤ, χ (gridPt (h n) k) ≠ 0) :
    GridModelPaperEv ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).compDesignJ L K₀ cc χ
        (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).bM)
      (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).fC (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).μM
      MaternParams.eM (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).pw (fun _ => 0) 2 := by
  rw [slM_fC]
  exact (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).gridModelEv_matern hd hd3 hL hK₀ hc0 hc1 htend hχs hχc
    hcube hχD hχev hgrid

/-- **Main-text `thm:grid`(b), known `ν`, Matérn `1 ≤ d ≤ 3`, with the paper's domain**: `D` bounded, with null
boundary, `|D̄| > 0` and `D ⊆ cl(int D)` (`sec:setting`; no ball about `0`). There is a smooth taper `χ ≢ 0`
with compact support in `int D`, inside a cube of side `Lc` (the companion's taper condition), such that the
companion pilot `Δₙ⁻¹(log μ̂^h_n - τ₀)` (`K₀ = 1`, `c = 1/2`) makes the one-step estimator, with observed or Whittle
information at any working range `a* ∈ H`, efficient under every range `a ∈ H` (`grid_paper_F_unified_companion_ev`
for `nassHSU`; the companion model is `slM_companion_model_ev`, the link `slM_linkOK`). No taper hypothesis. -/
theorem grid_paper_F_unified_matern_companion_paperD (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).toAssHS (nU_isOpen β₀)
      (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).F η0 (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).η0_mem)
        hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ) (hcl : Dd ⊆ closure (interior Dd)) :
    ∃ (χ : Freq d → ℝ) (Lc : ℝ) (hLc : 0 < Lc) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
      (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
      (hχD : tsupport χ ⊆ interior Dd) (hχne : ∃ x, χ x ≠ 0)
      (Mc : GridModelPaperEv ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).compDesignJ Lc 1 (1 / 2) χ
        (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).bM)
      (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).fC (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).μM
      MaternParams.eM (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).pw (fun _ => 0) 2),
      type_of% (grid_paper_F_unified_companion_ev (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀)
        (nU_convex β₀) (nX0_mem τ₀ β₀) hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
        (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)
        (nhG2 hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh htend) (gram2_posDef hd hβ) A As nobs Mc
        (slM_linkOK hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hDd0)) := by
  obtain ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀⟩ := exists_taper_interior_paper hDd0 hcl
  have hev := Microergodic.eventually_chi_hit hχs.continuous hx₀ hh htend
  have Mc := slM_companion_model_ev (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hev
  exact ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, ⟨x₀, hx₀⟩, Mc,
    grid_paper_F_unified_companion_ev (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀)
        (nU_convex β₀) (nX0_mem τ₀ β₀) hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
        (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)
        (nhG2 hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh htend) (gram2_posDef hd hβ) A As nobs Mc
        (slM_linkOK hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hDd0)⟩

end MaternNuisD3

end MLEJets.Bridge
