import MLEJets.Bridge.P2CNuisD3H_52c

/-!
# `thm:part2`(c): (d3) over a compact nuisance set for the (c) model, `d ≤ 3`, up to the stochastic Lipschitz bound

* **`affModelK_nuisRem_pt_52c`**: for the (c) model in `d ≤ 3` (prop:nlorders designs) the nuisance remainder
  `Rₙ(u,η) = Lₙ(u,η) − Lₙ(0,η) − (Lₙ(u,η₀) − Lₙ(0,η₀))` tends to `0` in `P₀`-probability at every `(u,η)`
  (LAN at `η` and `η₀`, `(c1)`, `(c2)`, transfer by the contiguity `(c3)`, all from `affModelK_c_eta_51p`), in the
  coordinates of the covariance data `affCovK`;
* **`affModelK_d3H_52c`**: (d3H) over a compact `H` from (d3) at `η₀` (`affModelK_hd3_K2r`) and the stochastic
  Lipschitz bound of `Rₙ` on `{‖u‖ ≤ T} × H` (input `hlip`, `lem:lk-sup` for the gradient);
* **`affFamilyK_nlbeta_c_jointH_lip_52c`**: joint ML over `Θr × H`, `H` compact, `d ≤ 3`, with inputs (FarH), (ChH)
  and `hlip`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open AsymptoticStats (ConvP BddP)

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **The nuisance remainder at a fixed `(u,η)`, in the model's coordinates** (`d ≤ 3`). -/
theorem affModelK_nuisRem_M_52c (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (u : P2Vec (2 + 1)) (η : P2Vec r) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => M.L n u η ω - M.L n 0 η ω - (M.L n u M.η0 ω - M.L n 0 M.η0 ω)) := by
  intro M
  set G := (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss
  obtain ⟨hΓ, hZ, hcon, hLAN, -⟩ := affModelK_c_eta_51p a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi
    hxD A0 hK hfill w Cn η
  obtain ⟨-, -, -, hLAN0, -⟩ := affModelK_c_eta_51p a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi
    hxD A0 hK hfill w Cn η0
  have hbdd : ∃ T, ∀ n : ℕ, ‖(fun _ : ℕ => u) n‖ ≤ T := ⟨‖u‖, fun _ => le_rfl⟩
  -- the LAN remainders
  set Aη : ℕ → M.Ω → ℝ := fun n ω => M.L n u η ω - M.L n 0 η ω -
    (inner ℝ u (M.Z n η ω) - (1 / 2) * P2qf (M.Γn n η) u) with hAη
  set A0' : ℕ → M.Ω → ℝ := fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
    (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P2qf (M.Γn n M.η0) u) with hA0
  have h1 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM η) (fun n ω => ‖Aη n ω‖) :=
    (tendstoInMeasure_zero_iff_convP_norm _ _).1 (hLAN.1 (fun _ => u) hbdd)
  have h1' : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖Aη n ω‖) := by
    refine G.convP_stage_transfer' _ hcon.1 (fun n ω ω' h => ?_) h1
    show ‖M.logLikY n u η (WithLp.toLp 2 (ω n)) - M.logLikY n 0 η (WithLp.toLp 2 (ω n)) -
        (inner ℝ u (M.score n 0 η ω) - (1 / 2) * P2qf (M.Γn n η) u)‖ =
      ‖M.logLikY n u η (WithLp.toLp 2 (ω' n)) - M.logLikY n 0 η (WithLp.toLp 2 (ω' n)) -
        (inner ℝ u (M.score n 0 η ω') - (1 / 2) * P2qf (M.Γn n η) u)‖
    have hs : M.score n 0 η ω = M.score n 0 η ω' := G.isStageStat_score _ (fun _ => 0) η n ω ω' h
    rw [h, hs]
  have h2 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖A0' n ω‖) :=
    (tendstoInMeasure_zero_iff_convP_norm _ _).1 (hLAN0.1 (fun _ => u) hbdd)
  have h3 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖M.Z n η ω - M.Z n M.η0 ω‖) :=
    (tendstoInMeasure_zero_iff_convP_norm _ _).1 hZ
  have h4 : Tendsto (fun n => P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u) atTop (𝓝 0) := by
    have hc : Continuous fun A : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ => P2qf A u := by
      unfold P2qf; fun_prop
    have := (hc.tendsto 0).comp hΓ
    simp only [Function.comp_def] at this
    have e : P2qf (0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) u = 0 := by simp [P2qf]
    rw [e] at this
    refine this.congr fun n => ?_
    rw [P2qf_sub]
  have hsum := ((h1'.add h2).add (h3.const_mul ‖u‖)).add
    (ConvP.of_tendsto (P := fun _ => M.QM M.η0) (h4.abs.const_mul (1 / 2) |>.trans_eq (by simp) :
      Tendsto (fun n => (1 / 2) * |P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u|) atTop (𝓝 0)))
  refine hsum.of_abs_le fun n ω => ?_
  have e : M.L n u η ω - M.L n 0 η ω - (M.L n u M.η0 ω - M.L n 0 M.η0 ω) =
      Aη n ω - A0' n ω + inner ℝ u (M.Z n η ω - M.Z n M.η0 ω) -
        (1 / 2) * (P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u) := by
    simp only [hAη, hA0, inner_sub_right]; ring
  rw [e]
  have hi : |inner ℝ u (M.Z n η ω - M.Z n M.η0 ω)| ≤ ‖u‖ * ‖M.Z n η ω - M.Z n M.η0 ω‖ :=
    abs_real_inner_le_norm _ _
  have hn1 := abs_norm (Aη n ω)
  have hn2 := abs_norm (A0' n ω)
  have hpos : 0 ≤ ‖Aη n ω‖ + ‖A0' n ω‖ + ‖u‖ * ‖M.Z n η ω - M.Z n M.η0 ω‖ +
      (1 / 2) * |P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u| := by positivity
  rw [abs_of_nonneg hpos]
  have t1 := abs_sub (Aη n ω - A0' n ω + inner ℝ u (M.Z n η ω - M.Z n M.η0 ω))
    ((1 / 2) * (P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u))
  have t2 := abs_add_le (Aη n ω - A0' n ω) (inner ℝ u (M.Z n η ω - M.Z n M.η0 ω))
  have t3 := abs_sub (Aη n ω) (A0' n ω)
  have t4 : |(1 / 2) * (P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u)| =
      (1 / 2) * |P2qf (M.Γn n η) u - P2qf (M.Γn n M.η0) u| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs] at hn1 hn2 ⊢
  simp only [Real.norm_eq_abs] at hpos ⊢
  linarith



set_option maxHeartbeats 400000 in
/-- The model's pathwise log-likelihood is that of the covariance data `affCovK`, `P₀`-a.s. -/
lemma affModelK_L_eq_logLik (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) :
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∀ᵐ ω ∂(M.QM M.η0), ∀ (u : Fin (2 + 1) → ℝ) (η : P2Vec r),
      M.L n (WithLp.toLp 2 u) η ω = Cv.logLik n u η (WithLp.toLp 2 (M.data n ω)) := by
  intro Cv M
  filter_upwards [(affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).likPath n] with ω hω
  intro u η
  exact hω (WithLp.toLp 2 u) η


set_option maxHeartbeats 400000 in
lemma affCovK_nuisRem_eq (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r) (y) :
    LK.nuisRem (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper n u η y =
      (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n u η y -
        (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n 0 η y -
      ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n u
          (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0 y -
        (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n 0
          (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0 y) := rfl

set_option maxHeartbeats 400000 in
/-- **The nuisance remainder at a fixed `(u,η)` tends to zero, in the coordinates of the covariance data `affCovK`**
(`d ≤ 3`, prop:nlorders designs): the input `hpt` of `nuisRem_unif_of_pt_lip`. -/
theorem affModelK_nuisRem_pt_52c (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => LK.Pb (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀ n
      {y | ε ≤ |LK.nuisRem (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper n u η y|}) atTop (𝓝 0) := by
  have hM := affModelK_nuisRem_M_52c a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill w Cn
    (WithLp.toLp 2 u) η
  have hg : ∀ n, AEMeasurable (fun ω => WithLp.toLp 2 ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).data n ω)) ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).QM (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      ((affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).covLik.data_meas n)
  have hlog : ∀ n (u' : Fin (2 + 1) → ℝ) (η' : P2Vec r), Measurable (fun y => (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n u' η' y) :=
    fun n u' η' => by
    unfold CovData.logLik
    exact Real.measurable_log.comp ((GaussianLean.Density.measurable_mvGaussianPDFReal _).div
      (GaussianLean.Density.measurable_mvGaussianPDFReal _))
  have hX : ∀ n, Measurable (fun y => LK.nuisRem (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper n u η y) := fun n => by
    have := ((hlog n u η).sub (hlog n 0 η)).sub ((hlog n u (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0).sub (hlog n 0 (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0))
    have e : (fun y => LK.nuisRem (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper n u η y) =
        ((fun y => (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n u η y) - fun y =>
            (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n 0 η y) -
          ((fun y => (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n u
                (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0 y) - fun y =>
            (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).logLik n 0
              (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0 y) :=
      funext fun y => affCovK_nuisRem_eq a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n u η y
    rw [e]; exact this
  have hconv : ConvP (fun n => ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).QM (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0).map (fun ω => WithLp.toLp 2 ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).data n ω)))
      (fun n y => LK.nuisRem (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper n u η y) := by
    refine (AsymptoticStats.convP_map_iff hg hX).2 ?_
    refine hM.congr_abs (Eventually.of_forall fun n => ?_)
    filter_upwards [affModelK_L_eq_logLik a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n] with ω hω
    have e1 := hω u η
    have e2 := hω 0 η
    have e3 := hω u (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0
    have e4 := hω 0 (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0
    rw [WithLp.toLp_zero] at e2 e4
    rw [affCovK_nuisRem_eq, e1, e2, e3, e4]
  have hmap : ∀ n, ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).QM (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η0).map (fun ω => WithLp.toLp 2 ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).data n ω)) =
      LK.Pb (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀ n := fun n =>
    (affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).covLik.map_data n
  have := hconv ε hε
  simp only [hmap] at this
  exact this


set_option maxHeartbeats 1000000 in
/-- **(d3H) for the (c) model over a compact `H`, `d ≤ 3`, from the stochastic Lipschitz bound of the nuisance
remainder** (prop:nlorders designs): (d3) at `η₀` is `affModelK_hd3_K2r`, the pointwise remainder
`affModelK_nuisRem_pt_52c`; the only input is `hlip` (`lem:lk-sup` for the gradient of `Rₙ` on
`{‖u‖ ≤ T} × H`, supp/tool_lik.tex l.318–320). -/
theorem affModelK_d3H_52c (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {H : Set (P2Vec r)} (hHc : IsCompact H)
    (hlip : ∀ (T : ℝ) (ε : ENNReal), 0 < ε → ∃ Mc : ℝ, ∀ᶠ n in atTop,
      LK.Pb (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀ n {y | ∃ p ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
        ∃ p' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
          Mc * dist p p' < |LK.nuisRem (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper n p.1 p.2 y -
            LK.nuisRem (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper n p'.1 p'.2 y|} ≤ ε) :
    AsymptoticStats.UnifQuadApproxOn (LK.Pb (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀)
      (fun n u η y => (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.L n u η y - (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.L n 0 η y) (fun n => (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.Z n (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀)
      (fun n => (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.Γ n (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀) H := by
  refine LK.unifQuadApproxOn_of_base_nuisRem (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper ?_
    (LK.nuisRem_unif_of_pt_lip (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper hHc (fun u η _ ε hε => affModelK_nuisRem_pt_52c a ha hdm hmβ Wq τ0 η0
      hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill w Cn u η ε hε) hlip)
  exact affModelK_hd3_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK hfill w Cn

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), joint ML over `Θr × H`, `H` compact, `d ≤ 3`, with (KH) and (d3H) reduced**: existence of a
stage-statistic joint maximiser, and the efficiency of every joint maximiser from (FarH), (ChH) and the stochastic
Lipschitz bound `hlip` of the nuisance remainder (prop:nlorders designs, the paper's raw `Θ × S`). -/
theorem affFamilyK_nlbeta_c_jointH_lip_52c (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    -- (FarH)
    P2FarBound M (P2far M 1 L 2 U H) →
    -- (LipH): the stochastic Lipschitz bound of the nuisance remainder
    (∀ (T : ℝ) (ε : ENNReal), 0 < ε → ∃ Mc : ℝ, ∀ᶠ n in atTop,
      LK.Pb C.toExper C.toExper.η₀ n {y | ∃ p ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
        ∃ p' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
          Mc * dist p p' < |LK.nuisRem C.toExper n p.1 p.2 y - LK.nuisRem C.toExper n p'.1 p'.2 y|} ≤ ε) →
    -- (ChH)
    (∀ {c' : ℝ}, 0 < c' → ∀ {ε : ENNReal}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      ProbabilityTheory.multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M 1 L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
            (C.chaosMat n u η).trace)|} ≤ ε) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro M C U hfar hlip hfarC
  exact affFamilyK_nlbeta_c_jointH_d3_52c a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill
    hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hη0 haH hfar
    (affModelK_d3H_52c a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill w Cn hHc hlip)
    hfarC

set_option maxHeartbeats 4000000 in
/-- **`affFamilyK_nlbeta_c_jointH_lip_52c` under EVERY `P_{ϑ₀,η}`** ("whatever the value of the nuisance",
`thm:part2`(b) carried to (c)): every joint maximiser over `Θr × H` that is a statistic of the stage data satisfies
`Expand ϑ̂ η` for every `η` (transfer by `(c3)` and `(c2)` under `P_η`, `affModelK_c_eta_51p`). Same inputs. -/
theorem affFamilyK_nlbeta_c_jointH_lip_eta_52c (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    -- (FarH)
    P2FarBound M (P2far M 1 L 2 U H) →
    -- (LipH): the stochastic Lipschitz bound of the nuisance remainder
    (∀ (T : ℝ) (ε : ENNReal), 0 < ε → ∃ Mc : ℝ, ∀ᶠ n in atTop,
      LK.Pb C.toExper C.toExper.η₀ n {y | ∃ p ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
        ∃ p' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
          Mc * dist p p' < |LK.nuisRem C.toExper n p.1 p.2 y - LK.nuisRem C.toExper n p'.1 p'.2 y|} ≤ ε) →
    -- (ChH)
    (∀ {c' : ℝ}, 0 < c' → ∀ {ε : ENNReal}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      ProbabilityTheory.multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M 1 L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
            (C.chaosMat n u η).trace)|} ≤ ε) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh → ∀ η, M.Expand uh η := by
  intro M C U hfar hlip hfarC
  obtain ⟨hex, hexp⟩ := affFamilyK_nlbeta_c_jointH_lip_52c a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi
    hxD A0 hK hfill hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hη0 haH hfar hlip hfarC
  refine ⟨hex, fun uh eh hmax hst η => ?_⟩
  have hT0 := hexp uh eh hmax
  obtain ⟨hinfo, -, -, -⟩ := affFamilyK_nlbeta_b_nlorders_paper_51m a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ
    hL hD hDi hxD A0 hK hfill hcK' hKn w Cn hw hCn
  obtain ⟨-, -, hcon, -, hZ⟩ := affModelK_c_eta_51p a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi
    hxD A0 hK hfill w Cn η
  obtain ⟨-, c, C', hc, hev⟩ := hinfo
  exact (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.expand_transfer_stat _ hcon.2 hZ (K := c⁻¹)
    (hev.mono fun n hn v => P2_inv_bound hc hn.2.2 v) hst hT0

end MLEJets.NlBetaW
