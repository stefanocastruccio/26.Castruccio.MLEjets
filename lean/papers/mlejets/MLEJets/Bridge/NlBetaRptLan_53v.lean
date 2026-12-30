import MLEJets.Bridge.NlBetaKEquiH_53o
import MLEJets.Bridge.SemiparIvLaw_53l
import MLEJets.Bridge.NlBetaNoisyCore_52m
import MLEJets.Bridge.NlBetaNoisyStabNatEv_52u
import MLEJets.Bridge.P2CNuisD3HAff_52c

/-!
# LAN at `(ϑ₀,η)` for a general `NlBetaFamily` and the pointwise nuisance remainder (Rpt)

Paper: `supp/part2.tex` l.69–72 (`thm:lk-main`(c4): local asymptotic normality at every `η ∈ H`), l.601–602 ("at
`(ϑ₀,η)`, `η ∈ H`, … (V1)–(V3) hold with the same constants"); `supp/tool_lik.tex` l.318–320 (the nuisance remainder
`Rₙ(u,η) → 0` at fixed `(u,η)`, from (c1)–(c4)).

* `V3G_53v`, `V3G_transfer_53v`: the (V3) orders with a general reference density `g ≤ λf₀` (`λ ≥ 1`) follow from
  those with `f₀` (`min(C₀,λx) ≤ λmin(C₀,x)`), the general form of 53l's `aug_V3Orders_53l`.
* `rebase_V3Orders_53v`: the (V3) orders of the family REBASED at `η ∈ H` (reference density `f_{ϑ₀,η}`), for the
  norming of the truth; `f_{ϑ₀,η} ≤ e^{B_H}f₀` (the nuisance bracket of `QuNearF`).
* **`lan_eta_53v`**: **LAN at `(ϑ₀,η)` for every `η ∈ H`, general family, any admissible norming** (in particular the
  natural norming of the truth): `nlbeta_lan_gen_53l` run on the rebased family (`rebaseFam_52m`), whose model has
  the same likelihood, scores and informations; `QuNearF` of the rebased family is `rebase_quNearF_52m`, `QuNearF2`
  does not see the reference nuisance.
* **`nuisRem_M_53v`**: the nuisance remainder at fixed `(u,η)`, in the model's coordinates, tends to `0` under `P₀`
  (as 52c's `affModelK_nuisRem_M_52c`: LAN at `η` and at `η₀`, (c1)–(c3) of `nlbeta_stab_eta_nat_ev_52u`, the LAN
  remainder at `η` moved to `P₀` by contiguity, the score being a stage statistic).
* `nuisRem_pt_of_M_53v` (generic): the same in the coordinates of the covariance data `hc.cov` of any
  `P2IsCovModel`.
* **`nuisRem_pt_53v`**: (Rpt) in exactly the form of the input of `nlbeta_c_jointH_paper_Rpt_53o`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy
open AsymptoticStats (ConvP)
open scoped InnerProductSpace

variable {d : ℕ}

/-- **(Rpt) in the coordinates of the covariance data of any `P2IsCovModel`** from its form in the model's
coordinates under `P₀` (as `affModelK_nuisRem_pt_52c`). -/
theorem nuisRem_pt_of_M_53v {q r : ℕ} {M : P2Model q r}
    {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hc : P2IsCovModel M Sig dSig SigN dSigN) (u : Fin q → ℝ) (η : P2Vec r)
    (hM : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => M.L n (WithLp.toLp 2 u) η ω - M.L n 0 η ω -
        (M.L n (WithLp.toLp 2 u) M.η0 ω - M.L n 0 M.η0 ω)))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => LK.Pb hc.cov.toExper hc.cov.toExper.η₀ n
      {y | ε ≤ |LK.nuisRem hc.cov.toExper n u η y|}) atTop (𝓝 0) := by
  have hg : ∀ n, AEMeasurable (fun ω => WithLp.toLp 2 (M.data n ω)) (M.QM M.η0) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hc.covLik.data_meas n)
  have hlog : ∀ n (u' : Fin q → ℝ) (η' : P2Vec r), Measurable (fun y => hc.cov.logLik n u' η' y) :=
    fun n u' η' => by
    unfold CovData.logLik
    exact Real.measurable_log.comp ((GaussianLean.Density.measurable_mvGaussianPDFReal _).div
      (GaussianLean.Density.measurable_mvGaussianPDFReal _))
  have hX : ∀ n, Measurable (fun y => LK.nuisRem hc.cov.toExper n u η y) := fun n => by
    have := ((hlog n u η).sub (hlog n 0 η)).sub ((hlog n u M.η0).sub (hlog n 0 M.η0))
    exact this
  have hconv : ConvP (fun n => (M.QM M.η0).map (fun ω => WithLp.toLp 2 (M.data n ω)))
      (fun n y => LK.nuisRem hc.cov.toExper n u η y) := by
    refine (AsymptoticStats.convP_map_iff hg hX).2 ?_
    refine hM.congr_abs (Eventually.of_forall fun n => ?_)
    filter_upwards [hc.likPath n] with ω hω
    have e1 := hω (WithLp.toLp 2 u) η
    have e2 := hω 0 η
    have e3 := hω (WithLp.toLp 2 u) M.η0
    have e4 := hω 0 M.η0
    show |hc.cov.logLik n u η (WithLp.toLp 2 (M.data n ω)) - hc.cov.logLik n 0 η (WithLp.toLp 2 (M.data n ω)) -
        (hc.cov.logLik n u M.η0 (WithLp.toLp 2 (M.data n ω)) -
          hc.cov.logLik n 0 M.η0 (WithLp.toLp 2 (M.data n ω)))| =
      |M.L n (WithLp.toLp 2 u) η ω - M.L n 0 η ω - (M.L n (WithLp.toLp 2 u) M.η0 ω - M.L n 0 M.η0 ω)|
    rw [e1, e2, e3, e4]
    simp only [WithLp.ofLp_toLp, WithLp.ofLp_zero]
  have hmap : ∀ n, (M.QM M.η0).map (fun ω => WithLp.toLp 2 (M.data n ω)) =
      LK.Pb hc.cov.toExper hc.cov.toExper.η₀ n := fun n => hc.covLik.map_data n
  have := hconv ε hε
  simp only [hmap] at this
  exact this

/-- Gaussian covariance data with the reference nuisance replaced by `e`. -/
def updη0_53v {q r : ℕ} (D : P2GaussCovData q r) (e : P2Vec r) : P2GaussCovData q r := { D with η0 := e }

/-- **LAN at `η` does not see the reference nuisance** of Gaussian covariance data: changing `η₀` shifts the
log-likelihood by a quantity that does not depend on `u` (so neither the likelihood ratios at `η`, nor the scores and
informations at `η`, change). -/
theorem lan_upd_53v {q r : ℕ} (D : P2GaussCovData q r) (e : P2Vec r) (A : P2Atoms q r D.N) (η : P2Vec r)
    (h : ((updη0_53v D e).toModel A).LAN η) : (D.toModel A).LAN η := by
  have hlog : ∀ n (u : P2Vec q) (η' : P2Vec r) (y : EuclideanSpace ℝ (Fin (D.N n))),
      (updη0_53v D e).logLikY n u η' y = D.logLikY n u η' y +
        (Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 D.η0) y) -
          Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 e) y)) := by
    intro n u η' y
    show Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n u η') y) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 e) y) =
      Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n u η') y) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 D.η0) y) +
        (Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 D.η0) y) -
          Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 e) y))
    ring
  have hdl : ∀ n (u : P2Vec q) (a : Fin q) (y : EuclideanSpace ℝ (Fin (D.N n))),
      deriv (fun t : ℝ => (updη0_53v D e).logLikY n (u + t • EuclideanSpace.single a 1) η y) 0 =
        deriv (fun t : ℝ => D.logLikY n (u + t • EuclideanSpace.single a 1) η y) 0 := by
    intro n u a y
    simp only [hlog]
    exact deriv_add_const _
  have hL : ∀ n (u : P2Vec q) (ω : ((updη0_53v D e).toModel A).Ω), ((updη0_53v D e).toModel A).L n u η ω - ((updη0_53v D e).toModel A).L n 0 η ω =
      (D.toModel A).L n u η ω - (D.toModel A).L n 0 η ω := by
    intro n u ω
    show Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n u η) (WithLp.toLp 2 (ω n))) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 e) (WithLp.toLp 2 (ω n))) -
        (Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 η) (WithLp.toLp 2 (ω n))) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 e) (WithLp.toLp 2 (ω n)))) =
      Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n u η) (WithLp.toLp 2 (ω n))) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 D.η0) (WithLp.toLp 2 (ω n))) -
        (Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 η) (WithLp.toLp 2 (ω n))) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 D.η0) (WithLp.toLp 2 (ω n))))
    ring
  have hZ : ∀ n, ((updη0_53v D e).toModel A).Z n η = (D.toModel A).Z n η := fun n => by
    funext ω
    simp only [P2Model.Z]
    have e1 := P2GaussCovData.score_zero (updη0_53v D e) (A : P2Atoms q r (updη0_53v D e).N) n η ω
    have e2 := P2GaussCovData.score_zero D A n η ω
    exact e1.trans e2.symm
  have hΓ : ∀ n, ((updη0_53v D e).toModel A).Γn n η = (D.toModel A).Γn n η := fun n => by
    have e1 := ((updη0_53v D e).isCovModel_toModel (A : P2Atoms q r (updη0_53v D e).N)).Γn_eqN n η
    have e2 := (D.isCovModel_toModel A).Γn_eqN n η
    exact e1.trans e2.symm
  have hQ : ((updη0_53v D e).toModel A).QM η = (D.toModel A).QM η := rfl
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun u hu => ?_, fun φ Γ hφ hΓφ => ?_⟩
  · have := h1 u hu
    simp only [hL, hZ, hΓ] at this
    exact this
  · have hΓ' : Tendsto (fun n => ((updη0_53v D e).toModel A).Γn (φ n) η) atTop (𝓝 Γ) := by
      simpa only [hΓ] using hΓφ
    have := h2 φ Γ hφ hΓ'
    simp only [hZ, hQ] at this
    exact this

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- The (V3) orders of `V3Orders_53l` with a general reference density `g` in place of `f₀`. -/
def V3G_53v (g : EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ →
    (∀ᶠ n in atTop, ∀ a, Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * g ω / σ0sq)) ∧
      Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * g ω / σ0sq))) ∧
    (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * g ω / σ0sq) ≤ C') ∧
    (∀ a, Tendsto (fun n => Δ n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * g ω / σ0sq)) atTop (𝓝 0))

include hσ in
/-- **Transfer of the (V3) orders to a dominated reference density** `0 ≤ g ≤ λf₀`, `λ ≥ 1` (the argument of 53l's
`aug_V3Orders_53l`, for any `g`). -/
theorem V3G_transfer_53v {g : EuclideanSpace ℝ (Fin d) → ℝ} (hgm : Measurable g) {lam : ℝ} (hl : 1 ≤ lam)
    (hf : ∀ ω, 0 ≤ g ω ∧ g ω ≤ lam * P.f0 ω) (γ : Fin q → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hω : P.V3G_53v L K σ0sq P.f0 γ Δ) : P.V3G_53v L K σ0sq g γ Δ := by
  have hm : ∀ (C₀ : ℝ), 0 ≤ C₀ → ∀ (n : ℕ) ω, 0 ≤ min C₀ ((K n : ℝ) * g ω / σ0sq) ∧
      min C₀ ((K n : ℝ) * g ω / σ0sq) ≤ lam * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) :=
    fun C₀ hC₀ n ω => by
      have hσ' := hσ
      have hx0 : 0 ≤ (K n : ℝ) * P.f0 ω / σ0sq := by
        have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 ω)).le; unfold f0; positivity
      refine ⟨le_min hC₀ (by have := (hf ω).1; positivity), ?_⟩
      refine le_trans (min_le_min_left _ ?_) (min_mul_le_53l hC₀ hl hx0)
      rw [mul_div_assoc', mul_left_comm]
      gcongr
      exact (hf ω).2
  have hFm : ∀ n a, Measurable (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a) := fun n a => by
    unfold envF_52m
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact (P.measurable_menvC _ (fun j => by
        unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _) L n _).mul
        ((measurable_const.add measurable_norm).pow_const _)
  have hmm : ∀ (C₀ : ℝ) (n : ℕ), Measurable fun ω => min C₀ ((K n : ℝ) * g ω / σ0sq) := fun C₀ n =>
    measurable_const.min ((measurable_const.mul hgm).div_const _)
  intro C₀ hC₀
  obtain ⟨hint, ⟨C', hC'⟩, hlim⟩ := hω C₀ hC₀
  have hdom : ∀ (k : ℕ), Even k → ∀ n a ω,
      0 ≤ P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * g ω / σ0sq) ∧
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * g ω / σ0sq) ≤
      lam * (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := fun k hk n a ω => by
    have he := hk.pow_nonneg (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω)
    obtain ⟨m1, m2⟩ := hm C₀ hC₀ n ω
    refine ⟨mul_nonneg he m1, ?_⟩
    calc _ ≤ P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
          (lam * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := mul_le_mul_of_nonneg_left m2 he
      _ = _ := by ring
  have hintA : ∀ (k : ℕ), Even k → ∀ n a, Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) → Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * g ω / σ0sq)) := fun k hk n a hI =>
    (hI.const_mul lam).mono' (((hFm n a).pow_const k).mul (hmm C₀ n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hdom k hk n a ω).1]; exact (hdom k hk n a ω).2)
  have hintle : ∀ (k : ℕ), Even k → ∀ n a, Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) →
      0 ≤ ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * g ω / σ0sq) ∧
      ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * g ω / σ0sq) ≤
      lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) := fun k hk n a hI => by
    refine ⟨integral_nonneg fun ω => (hdom k hk n a ω).1, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono (hintA k hk n a hI) (hI.const_mul lam) fun ω => (hdom k hk n a ω).2
  refine ⟨hint.mono fun n hn a => ⟨hintA 2 even_two n a (hn a).1, hintA 4 (by decide) n a (hn a).2⟩,
    ⟨lam * C', ?_⟩, fun a => ?_⟩
  · filter_upwards [hC', hint] with n hn hi a
    obtain ⟨i1, i2⟩ := hintle 2 even_two n a (hi a).1
    calc Δ n a ^ 2 * ∫ ω, _ ≤ Δ n a ^ 2 * (lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
          (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) :=
          mul_le_mul_of_nonneg_left i2 (sq_nonneg _)
      _ = lam * (Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
          (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := by ring
      _ ≤ lam * C' := mul_le_mul_of_nonneg_left (hn a) (by linarith)
  · have h0 := (hlim a).const_mul lam
    rw [mul_zero] at h0
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [hint] with n hi
      exact mul_nonneg (by positivity) (hintle 4 (by decide) n a (hi a).2).1
    · filter_upwards [hint] with n hi
      obtain ⟨i1, i2⟩ := hintle 4 (by decide) n a (hi a).2
      calc Δ n a ^ 4 * ∫ ω, _ ≤ Δ n a ^ 4 * (lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
            (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) :=
            mul_le_mul_of_nonneg_left i2 (by positivity)
        _ = _ := by ring

variable (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))

include hσ in
/-- **The (V3) orders of the family rebased at `η*`**, for the norming `Δ` of the truth: `f_{ϑ₀,η*} ≤ e^{B}f₀` with
`B ≥ ℓ_{ϑ₀,η*} − ℓ_{ϑ₀,η₀}`. -/
theorem rebase_V3Orders_53v (ηs : P2Vec r) {c0' C0' Cβ' : ℝ} (hc0 : 0 < c0')
    (hlo : ∀ ω, c0' * (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ Real.exp (P.ℓ P.ϑ0 ηs ω))
    (hhi : ∀ ω, Real.exp (P.ℓ P.ϑ0 ηs ω) ≤ C0' * (1 + ‖ω‖) ^ (-(2 * P.β0)))
    (hsβ : ∀ ω, |P.Dℓ P.ϑ0 ηs ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ')
    {B : ℝ} (hB : ∀ ω, P.ℓ P.ϑ0 ηs ω - P.ℓ P.ϑ0 P.η0 ω ≤ B) (γ : Fin q → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hω : P.V3Orders_53l L K σ0sq γ Δ) :
    (P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).V3Orders_53l L K σ0sq γ Δ := by
  have hg : Measurable fun ω => Real.exp (P.ℓ P.ϑ0 ηs ω) :=
    (P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).f0_meas
  have hl : 1 ≤ Real.exp (max B 0) := Real.one_le_exp (le_max_right _ _)
  have hf : ∀ ω, 0 ≤ Real.exp (P.ℓ P.ϑ0 ηs ω) ∧
      Real.exp (P.ℓ P.ϑ0 ηs ω) ≤ Real.exp (max B 0) * P.f0 ω := fun ω => by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    unfold f0
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hB ω, le_max_left B 0])
  have := P.V3G_transfer_53v L K σ0sq hσ hg hl hf γ Δ hω
  exact this

set_option maxHeartbeats 4000000 in
/-- **LAN at `(ϑ₀,η)` for EVERY `η ∈ H`, general family** (`thm:lk-main`(c4), `prop:nlbeta`(b) at `(ϑ₀,η)`): any
norming `Δ` with the rates of `nlbeta_lan_gen_53l` and the (V3) orders at the truth (e.g. the natural norming under
ass:infoeps). Route: `nlbeta_lan_gen_53l` for the family rebased at `η` (same likelihood, scores and informations;
its (V3) orders from `rebase_V3Orders_53v`, `QuNearF` from `rebase_quNearF_52m`). -/
theorem lan_eta_53v {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {Cnz : ℝ} (hnz : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hω : P.V3Orders_53l L K σ0sq γ Δ)
    (A : P2Atoms (q + 1) r K) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {η : P2Vec r} (hη : η ∈ H) :
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).LAN η := by
  obtain ⟨Cη, RH, hnb⟩ := h.nuis
  have hηH' : η ∈ H' := hnb.sub hη
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  set Ps := NlBetaAss_52m.rebaseFam_52m P h η hηH' with hPs
  have hNs : Ps.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R (C + Real.log 2) (2 * BH) :=
    P.rebase_quNearF_52m η h.c_pos _ _ _ hN hη
  have hN2P := h.quNearF2log_52m
  have hN2 : Ps.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) (C + Real.log 2) D2ℓ :=
    ⟨hN2P.D2, hN2P.F2⟩
  have hωs : Ps.V3Orders_53l L K σ0sq γ Δ :=
    P.rebase_V3Orders_53v L K σ0sq hσ η h.c_pos _ _ _ (B := BH)
      (fun ω => (abs_le.1 (hN.nuis η hη ω)).2) γ Δ hω
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m Ps.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := Ps.band_props_52m L Δ hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := Ps.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    Δ hΔ σ0sq hσ 1 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hωs hnz
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  set Cs := max (CsN R (C + Real.log 2) (2 * BH)) 1 with hCsdef
  have hloc := Ps.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hNs hN2 hwm (fun n => le_max_right _ _)
    one_pos le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := Ps.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hwm hint2 hint4
  have hlan : ((Ps.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).LAN ((Ps.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 := by
    refine lan_of_rep_53l _ A (Ps.noisyBase L K xd Δ hΔ σ0sq hσ) _ rfl
      (Ps.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ _ _ _) (fun n a => ?_)
      (fun n a => (Ps.noisyDF_meas_int L Δ n Ps.η0 a).1)
      (fun n a => (Ps.noisyDF_meas_int L Δ n Ps.η0 a).2) hloc hreg
    simp only [L2Rep.D]
    congr 1
    funext z
    exact Ps.noisyDrB_zero_52m L K xd Δ hΔ σ0sq hσ n a z
  have hlan' : ((updη0_53v (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss η).toModel A).LAN η := hlan
  exact lan_upd_53v _ η A η hlan'

end NlBetaFamily

end MLEJets.NlBeta
