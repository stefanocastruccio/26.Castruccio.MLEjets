import MLEJets.DeriveScoreHS
import MLEJets.DeriveP23Info

/-!
# `P2Model.ScoreCubeWithin`, `P3Model.ScoreCubeWithin` from the paper's hypotheses

The Part 2/3 analogue of `scoreHSBounds_of_paperHyps` / `scoreUnifHS_of_repC2` (`MLEJets.DeriveScoreHS`,
`MLEJets.DeriveScoreHSC1`): the local score hypothesis `M.ScoreCubeWithin (p*CovZ M Sig) (p*CovD M Sig dSig) η* (q+2)`
(the hypothesis `hscore` of the `_paper` theorems using field `b`) is derived at every `η*` with `HypC` from the
paper's hypotheses, as in Part 1.

The skeleton's score `M.score n u η` is tied to the covariances by the link field `P*IsCovModel.score_eqN` (the
analogue of `IsCovExper.sc_eq`: the score is the `u`-gradient of the pathwise log-likelihood `P*Model.L`), so it is
the score field of the covariance data `hc.cov` evaluated at the data, and the whitened data `p*CovZ` are the data of
the whitened experiment `whitened hc.cov.toExper hc.cov`. The analysis is then Part 1's: (B) at `η*` with the `C²`
of (E) (`P*RepMatches.bpt`) gives a representation of `Σₙ(·,η*)` whitened at `η*` only, frozen to base point `η*`
(`FinRep.freeze`), i.e. `RepC2At hc.cov η* …` (whose whitening hypothesis is `FinRep.WhitensAt`, at the base point
only); (c) at `η*` in `W`-invariant form (`NuisCondEigen hc.cov η*`) is obtained from the main representation `F` as
in `nuisCondEigen_of_paperHyps`, with the (a)-conditions at `η*` from the frozen data (`lanCond_of_repAt`); (c1) is
the first conjunct of the derived field `c`.

## Main results

* `lanCond_of_repAt`, `nuisCondEigen_of_lan`: the `η*`-whitened (a)-conditions from a representation at `η*` only,
  and `NuisCondEigen` from them and `F.HypCM`, (E) at `(0,η*)`.
* `p2CovD_eq_Dw`, `p2ScoreCubeWithin_of_exper`, `p2ScoreCubeWithin_of_paperHyps` (and `P3`): **`M.ScoreCubeWithin`
  at every `η*` with `HypC`** from `P*IsCovModel`, `P*PaperHyp0`, `P*RepMatches` and (c1).

This module imports the heavy Part 1 score analysis (`MLEJets.DeriveScoreHS`) and is imported only by the leaf
`MLEJets.DeriveP23Paper`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.DeriveScoreHS (scoreHSBounds_sel)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {C : CovData m q N}

/-- **Part (a) conditions at `η` from a representation at `η` only**: if `V'V'ᵀ = Σₙ(0,η)`,
`V'⁻¹Σₙ(u,η)V'⁻ᵀ = I + Φ'ᵀdiag(r'_u)Φ'` (symbols at the base point of `F'`, which is arbitrary), `F'.LocalM` and
`Σ'(η)` is the `u`-derivative at `(0,η)`, then the `η`-whitened `Ew`, `Dw` satisfy (H1)–(H3) and `‖Dw‖ → 0`
(`lanCond_of_rep` for the data and the representation frozen at `η`). -/
theorem lanCond_of_repAt {η : N} {F' : FinRep q N m} {V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hV : ∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = C.Sig n 0 η)
    (hrep : ∀ n u, (V' n)⁻¹ * C.Sig n u η * ((V' n)⁻¹)ᵀ = 1 + symMat (F'.Φ n) (F'.r n u F'.η₀))
    (hL : F'.LocalM) (hd : ∀ n a, HasDerivAt (fun t : ℝ => C.Sig n (t • Pi.single a 1) η) (C.dSig n η a) 0) :
    LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a) ∧
      ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0) :=
  lanCond_of_rep (C := C.freeze η) (F := F'.freeze η) (FinRep.freeze_whitens hV hrep) (fun n _ a => hd n a)
    (FinRep.freeze_localM hL η)

variable {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **`NuisCondEigen` from the (a)-conditions at `η` and the paper's hypotheses of (c) for `F`** (the proof of
`nuisCondEigen_of_paperHyps`, with the representation of (B) at `η` replaced by its output `hlan`). -/
theorem nuisCondEigen_of_lan (h0 : PaperHyp0 C F V) {η : N}
    (hC' : ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ), F.HypCM lam w C₀ d η)
    (henvE : ∀ᶠ n in atTop, F.Ept n 0 η)
    (hlan : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a) ∧
      ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0)) :
    NuisCondEigen C η := by
  obtain ⟨lam, w, C₀, d, hC⟩ := hC'
  have hW := h0.whitens
  have hQ : ∀ n, IsOrth (C.wh n C.η₀ * V n) := fun n => by
    have := (hW n).2.1; rw [h0.η₀_eq] at this
    exact isOrth_whiten (C.wh_whiten n C.η₀) this
  have hBη := F.beta_eq_of_deriv (η := η) C.Sig C.dSig V (fun n u => (hW n).2.2 u η)
    (fun n a => h0.deriv n η a) henvE
  have hB0 := F.beta_eq_of_deriv (η := F.η₀) C.Sig C.dSig V (fun n u => (hW n).2.2 u F.η₀)
    (fun n a => h0.deriv n F.η₀ a) (by
      filter_upwards [h0.loc.2.2.2 0] with n hn
      exact hn 0 (Metric.mem_closedBall_self le_rfl) F.η₀ rfl)
  have hS : ∀ n, C.W n η * (C.W n η)ᵀ = cj (C.wh n C.η₀ * V n) (1 + F.Eeta n η) := fun n => by
    rw [C.W_mul_transpose, FinRep.Eeta, ← (hW n).2.2 0 η, cj, conj_cancel (hW n).1]
  have hWD : ∀ n a, C.W n η * C.Dw n η a * (C.W n η)ᵀ = C.wh n C.η₀ * C.dSig n η a * (C.wh n C.η₀)ᵀ :=
    fun n a => by
      have hu := C.isUnit_det_wh n η
      have hu' : IsUnit ((C.wh n η)⁻¹).det := by rw [det_nonsing_inv]; exact hu.ringInverse
      have e : C.Dw n η a = ((C.wh n η)⁻¹)⁻¹ * C.dSig n η a * (((C.wh n η)⁻¹)⁻¹)ᵀ := by
        rw [nonsing_inv_nonsing_inv _ hu]; rfl
      rw [e, CovData.W, conj_cancel hu']
  obtain ⟨hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_conj F hC (fun n => C.wh n C.η₀ * V n) hQ
    (fun n => C.W n η) (fun n a => C.Dw n η a) (fun n a => C.Dw n C.η₀ a) (fun n => C.isUnit_det_W n η) hS
    (by
      filter_upwards [hBη] with n hn a
      rw [hWD, ← hn a, cj, conj_cancel (hW n).1])
    (by
      filter_upwards [hB0] with n hn a
      show C.wh n C.η₀ * C.dSig n C.η₀ a * (C.wh n C.η₀)ᵀ = _
      rw [show F.D n a = F.Beta n a F.η₀ from rfl, ← hn a, cj, conj_cancel (hW n).1, h0.η₀_eq])
  exact ⟨hlan.1, hspec, htrF, htrM, hshift, hΔ, hlan.2⟩

end Generic

/-! ### Part 2 -/

section P2

open GaussianLean.Skeleton

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- The covariances at `η₀` of `P2IsCovAt` are those of the model at every nuisance value at `η₀`. -/
lemma P2IsCovModel.Sig_eq_SigN (hc : P2IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (u : P2Vec q) :
    Sig n u = SigN n u M.η0 :=
  (hc.Sig_eq n u).symm.trans (hc.SigN_eq n u M.η0)

/-- The `η₀`-whitening of the covariance data is `Σₙ(0)^{-1/2}`. -/
lemma P2IsCovModel.wh_eq (hc : P2IsCovModel M Sig dSig SigN dSigN) (n : ℕ) :
    hc.cov.wh n hc.cov.η₀ = invSqrt (Sig n 0) := by
  rw [CovData.wh, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero, ← hc.Sig_eq_SigN]

/-- **The derivative matrices of the identification at `η₀` are those of the covariance data**:
`p2CovD = Dw(η₀)` (uniqueness of the derivative of `t ↦ Σₙ(teₐ)`: `Δₙₐ Σ'ₐ` by `P2PaperHyp0.deriv`, `Σ'ₐ(η₀)` by
`P2RepMatches.derivN`). -/
lemma p2CovD_eq_Dw (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (hM : P2RepMatches M nobs SigN dSigN F V) :
    p2CovD M Sig dSig = fun n a => hc.cov.Dw n hc.cov.η₀ a := by
  funext n a
  have hd1 := h0.deriv n a
  simp only [hc.Sig_eq_SigN] at hd1
  have e := hd1.unique (hM.derivN M.η0 n a)
  rw [p2CovD_eq, e]
  show _ = hc.cov.wh n hc.cov.η₀ * dSigN n M.η0 a * (hc.cov.wh n hc.cov.η₀)ᵀ
  rw [hc.wh_eq]

/-- **Transfer of the local score condition** from the whitened Gaussian experiment of the covariance data to the
skeleton: the score of `M` is (by the link `score_eqN`) the score field of `hc.cov` at the data, i.e. the score field
of the whitened experiment at the whitened data `p2CovZ`, for every `ω` and `u`. -/
theorem p2ScoreCubeWithin_of_exper (hc : P2IsCovModel M Sig dSig SigN dSigN)
    (hD : p2CovD M Sig dSig = fun n a => hc.cov.Dw n hc.cov.η₀ a) {ηs : P2Vec r} {s : ℝ}
    (h : (whitened hc.cov.toExper hc.cov).ScoreCubeWithin (fun n a => hc.cov.Dw n hc.cov.η₀ a) ηs s) :
    M.ScoreCubeWithin (p2CovZ M Sig) (p2CovD M Sig dSig) ηs s := by
  obtain ⟨Mq, Mq', c, c', hrem, hreg, hs1, hsq, hl0, hl1⟩ := h
  rw [hD]
  refine ⟨fun n v x => (whitened hc.cov.toExper hc.cov).sc n v ηs x, Mq, Mq', c, c',
    fun n => Eventually.of_forall fun ω u => ?_, hrem, hreg, hs1, hsq, hl0, hl1⟩
  have hz : (hc.cov.gEquiv n).symm (p2CovZ M Sig n ω) = WithLp.toLp 2 (M.data n ω) := by
    rw [CovData.gEquiv_symm_apply, hc.wh_eq]
    simp only [p2CovZ, wdata]
    rw [AsymptoticStats.toEuclideanCLM_toEuclideanCLM, nonsing_inv_mul _ (isUnit_det_invSqrt (hc.Sig_pd n 0)),
      map_one]
    rfl
  show M.score n u ηs ω =
    WithLp.toLp 2 (hc.cov.scoreField n u.ofLp ηs ((hc.cov.gEquiv n).symm (p2CovZ M Sig n ω)))
  rw [hz, hc.score_eqN]
  congr 1
  funext a
  exact hc.deriv_logLikY n u ηs _ a

/-- **`hscore` for Part 2 from the paper's hypotheses** (the analogue of `scoreUnifHS_of_paperHyps`): at every `η*`
with `HypC`, (B) at `η*` with the `C²` of (E) (`P2RepMatches.bpt`, frozen at `η*`: `RepC2At`), (c) at `η*`
(`NuisCondEigen`, `nuisCondEigen_of_lan` with `hcond_of_p2RepMatches`) and (c1) give `ScoreHSBounds`
(`scoreHSBounds_sel`), hence `ScoreUnifHS` (`scoreUnifHS_of_repC2`) and `ScoreCubeWithin` with `s = q + 2`
(`Exper.ScoreUnifHS.toWithin`), transferred to the skeleton by the score link (`p2ScoreCubeWithin_of_exper`). -/
theorem p2ScoreCubeWithin_of_paperHyps (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (hM : P2RepMatches M nobs SigN dSigN F V)
    (hc1 : ∀ ηs, M.HypC nobs ηs → Tendsto (fun n => M.Γn n ηs - M.Γn n M.η0) atTop (𝓝 0)) :
    ∀ ηs, M.HypC nobs ηs → M.ScoreCubeWithin (p2CovZ M Sig) (p2CovD M Sig dSig) ηs (q + 2) := by
  intro ηs hH
  have hP := hcond_of_p2RepMatches hM h0.η₀_eq (fun n η => hc.SigN_pd n 0 η) ηs hH
  obtain ⟨-, F', V', hV', hrep', hL', hC2⟩ := hM.bpt ηs hH.2.2.2.2
  have h0' : PaperHyp0 hc.cov F V :=
    ⟨h0.η₀_eq, whitensCov_of_p2RepMatches h0 hM fun _ _ _ => rfl, fun n η a => hM.derivN η n a, h0.loc⟩
  have hV : ∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = hc.cov.Sig n 0 ηs := fun n =>
    ⟨(hV' n).1, by rw [hc.cov_Sig_zero]; exact (hV' n).2⟩
  have hlan := lanCond_of_repAt (C := hc.cov) hV (fun n u => hrep' n u) hL' (fun n a => hM.derivN ηs n a)
  have hη : NuisCondEigen hc.cov ηs := nuisCondEigen_of_lan h0' hP.hypC hP.envE hlan
  have hc1' : ∀ i j, Tendsto (fun n => hc.cov.info n ηs i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp (hc1 ηs hH) |>.congr
      fun n => by simp [hc.Γn_eq_info]; rfl
  have hR : ∃ (F'' : FinRep q (P2Vec r) M.N) (V'' : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
      RepC2At hc.cov ηs F'' V'' :=
    ⟨F'.freeze ηs, V', rfl, fun n => ⟨(hV n).1, (hV n).2, fun u => hrep' n u⟩, FinRep.freeze_localM hL' ηs, hC2⟩
  exact p2ScoreCubeWithin_of_exper hc (p2CovD_eq_Dw hc h0 hM)
    (scoreUnifHS_of_repC2 hc.cov.isCovExper_toExper hR (scoreHSBounds_sel h0'.deriv hR hη hc1')).toWithin

end P2

/-! ### Part 3 -/

section P3

open GaussianLean.Skeleton

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- The covariances at `η₀` of `P3IsCovAt` are those of the model at every nuisance value at `η₀`. -/
lemma P3IsCovModel.Sig_eq_SigN (hc : P3IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (u : P3Vec q) :
    Sig n u = SigN n u M.η0 :=
  (hc.Sig_eq n u).symm.trans (hc.SigN_eq n u M.η0)

/-- The `η₀`-whitening of the covariance data is `Σₙ(0)^{-1/2}`. -/
lemma P3IsCovModel.wh_eq (hc : P3IsCovModel M Sig dSig SigN dSigN) (n : ℕ) :
    hc.cov.wh n hc.cov.η₀ = invSqrt (Sig n 0) := by
  rw [CovData.wh, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero, ← hc.Sig_eq_SigN]

/-- `p3CovD = Dw(η₀)` (as `p2CovD_eq_Dw`). -/
lemma p3CovD_eq_Dw (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V) :
    p3CovD M Sig dSig = fun n a => hc.cov.Dw n hc.cov.η₀ a := by
  funext n a
  have hd1 := h0.deriv n a
  simp only [hc.Sig_eq_SigN] at hd1
  have e := hd1.unique (hM.derivN M.η0 n a)
  rw [p3CovD_eq, e]
  show _ = hc.cov.wh n hc.cov.η₀ * dSigN n M.η0 a * (hc.cov.wh n hc.cov.η₀)ᵀ
  rw [hc.wh_eq]

/-- **Transfer of the local score condition** to the Part 3 skeleton (as `p2ScoreCubeWithin_of_exper`). -/
theorem p3ScoreCubeWithin_of_exper (hc : P3IsCovModel M Sig dSig SigN dSigN)
    (hD : p3CovD M Sig dSig = fun n a => hc.cov.Dw n hc.cov.η₀ a) {ηs : P3Vec r} {s : ℝ}
    (h : (whitened hc.cov.toExper hc.cov).ScoreCubeWithin (fun n a => hc.cov.Dw n hc.cov.η₀ a) ηs s) :
    M.ScoreCubeWithin (p3CovZ M Sig) (p3CovD M Sig dSig) ηs s := by
  obtain ⟨Mq, Mq', c, c', hrem, hreg, hs1, hsq, hl0, hl1⟩ := h
  rw [hD]
  refine ⟨fun n v x => (whitened hc.cov.toExper hc.cov).sc n v ηs x, Mq, Mq', c, c',
    fun n => Eventually.of_forall fun ω u => ?_, hrem, hreg, hs1, hsq, hl0, hl1⟩
  have hz : (hc.cov.gEquiv n).symm (p3CovZ M Sig n ω) = WithLp.toLp 2 (M.data n ω) := by
    rw [CovData.gEquiv_symm_apply, hc.wh_eq]
    simp only [p3CovZ, wdata]
    rw [AsymptoticStats.toEuclideanCLM_toEuclideanCLM, nonsing_inv_mul _ (isUnit_det_invSqrt (hc.Sig_pd n 0)),
      map_one]
    rfl
  show M.score n u ηs ω =
    WithLp.toLp 2 (hc.cov.scoreField n u.ofLp ηs ((hc.cov.gEquiv n).symm (p3CovZ M Sig n ω)))
  rw [hz, hc.score_eqN]
  congr 1
  funext a
  exact hc.deriv_logLikY n u ηs _ a

/-- **`hscore` for Part 3 from the paper's hypotheses** (as `p2ScoreCubeWithin_of_paperHyps`). -/
theorem p3ScoreCubeWithin_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hc1 : ∀ ηs, M.HypC nobs ηs → Tendsto (fun n => M.Γn n ηs - M.Γn n M.η0) atTop (𝓝 0)) :
    ∀ ηs, M.HypC nobs ηs → M.ScoreCubeWithin (p3CovZ M Sig) (p3CovD M Sig dSig) ηs (q + 2) := by
  intro ηs hH
  have hP := hcond_of_p3RepMatches hM h0.η₀_eq (fun n η => hc.SigN_pd n 0 η) ηs hH
  obtain ⟨-, F', V', hV', hrep', hL', hC2⟩ := hM.bpt ηs hH.2.2.2.2
  have h0' : PaperHyp0 hc.cov F V :=
    ⟨h0.η₀_eq, whitensCov_of_p3RepMatches h0 hM fun _ _ _ => rfl, fun n η a => hM.derivN η n a, h0.loc⟩
  have hV : ∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = hc.cov.Sig n 0 ηs := fun n =>
    ⟨(hV' n).1, by rw [hc.cov_Sig_zero]; exact (hV' n).2⟩
  have hlan := lanCond_of_repAt (C := hc.cov) hV (fun n u => hrep' n u) hL' (fun n a => hM.derivN ηs n a)
  have hη : NuisCondEigen hc.cov ηs := nuisCondEigen_of_lan h0' hP.hypC hP.envE hlan
  have hc1' : ∀ i j, Tendsto (fun n => hc.cov.info n ηs i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp (hc1 ηs hH) |>.congr
      fun n => by simp [hc.Γn_eq_info]; rfl
  have hR : ∃ (F'' : FinRep q (P3Vec r) M.N) (V'' : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
      RepC2At hc.cov ηs F'' V'' :=
    ⟨F'.freeze ηs, V', rfl, fun n => ⟨(hV n).1, (hV n).2, fun u => hrep' n u⟩, FinRep.freeze_localM hL' ηs, hC2⟩
  exact p3ScoreCubeWithin_of_exper hc (p3CovD_eq_Dw hc h0 hM)
    (scoreUnifHS_of_repC2 hc.cov.isCovExper_toExper hR (scoreHSBounds_sel h0'.deriv hR hη hc1')).toWithin

end P3

end MLEJets.Bridge
