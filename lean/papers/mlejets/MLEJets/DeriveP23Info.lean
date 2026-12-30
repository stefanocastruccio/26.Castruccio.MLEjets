import MLEJets.DeriveSupInfo
import MLEJets.Bridge.ConditionsInputsD1KL

/-!
# `P2Model.InfoUnif`, `P3Model.InfoUnif` from the paper's hypotheses

The Part 2/3 analogue of `infoUnif_of_paperHyps` (`MLEJets.DeriveSupInfo`): the uniform information approximation
`sup_{‖u‖≤T}|ΔIₙ(u,η*)Δ - Γₙ(η₀)| → 0` at every `η*` with `HypC` (the hypothesis `hinfo` of the `_paper` theorems
using field `b`) is derived from (b) at the base point `(ϑ₀,η*)` and (c1), as in Part 1.

The skeleton's `P2Model.Info n u η` is an opaque atom; the link field `P2IsCovModel.Info_eqN` (a modelling
identity, the analogue of `IsCovExper.I_eq`: `ΔIₙ(u,η)Δ` is the covariance under `N(0,Σₙ(u,η))` of the `u`-gradient of
the skeleton's Gaussian log-likelihood ratio `P2Model.logLikY`) gives `P2InfoMatches M hc.cov`
(`P2IsCovModel.infoMatches`, proved): the information at every `(u,η)` is the information field `C.infoField` of the
covariance data. The representation of (B) at `η*` (`P2RepMatches.bpt`) is given only at `η*`, in its own
base point; it is turned into a whitening representation of the covariance data frozen at `η*` (`CovData.freeze`,
`FinRep.freeze`), whose information field is that of `C` at `η*` (`CovData.infoField_freeze`: the score field does
not depend on the reference law of the log-likelihood ratio). The analysis is then Part 1's
`infoField_sub_info_unif`.

## Main results

* `CovData.freeze`, `FinRep.freeze`, `FinRep.freeze_whitens`, `FinRep.freeze_localM`, `CovData.infoField_freeze`.
* `P2InfoMatches`, `P3InfoMatches` (proved, `P*IsCovModel.infoMatches`, with `P*IsCovModel.logLikY_eq`,
  `P*IsCovModel.deriv_logLikY`), `p2InfoUnif_of_paperHyps`, `p3InfoUnif_of_paperHyps`: **`M.InfoUnif η*`
  for every `η*` with `HypC`** from `P*IsCovModel`, `P*PaperHyp0`, `P*RepMatches` and (c1) at `η*`
  (`Γₙ(η*) - Γₙ(η₀) → 0`, the first conjunct of the derived field `c`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton.LK GaussianLean.Density

set_option linter.unusedSectionVars false

section Freeze

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- The covariance data frozen at `η`: `Σ'ₙ(u,e) = Σₙ(u,η)`, `Σ''(e) = Σ'(η)`, base point `η`. -/
noncomputable def CovData.freeze (C : CovData m q N) (η : N) : CovData m q N where
  Sig n u _ := C.Sig n u η
  dSig n _ a := C.dSig n η a
  η₀ := η
  Sig_pd n u _ := C.Sig_pd n u η
  dSig_symm n _ a := C.dSig_symm n η a

/-- A representation frozen at its own base point and relabelled at `η`: `r'(u,e) = r(u,η₀)`. -/
def FinRep.freeze (F : FinRep q N m) (η : N) : FinRep q N m where
  K := F.K
  Φ := F.Φ
  Φ_iso := F.Φ_iso
  η₀ := η
  r n u _ := F.r n u F.η₀
  r_zero := F.r_zero
  Dr n u _ := F.Dr n u F.η₀
  D2r n a u _ := F.D2r n a u F.η₀
  μ := F.μ
  M := F.M
  ρ := F.ρ

/-- The local hypotheses are unchanged by freezing (they only involve the base point). -/
lemma FinRep.freeze_localM [NormedAddCommGroup N] [NormedSpace ℝ N] {F : FinRep q N m} (h : F.LocalM) (η : N) :
    (F.freeze η).LocalM := by
  obtain ⟨h2, h3, h4, hE⟩ := h
  exact ⟨fun T ε hε => (h2 T ε hε).mono fun n hn u hu _ _ a => hn u hu F.η₀ rfl a, h3, h4,
    fun T => (hE T).mono fun n hn u hu _ _ => hn u hu F.η₀ rfl⟩

/-- The frozen representation whitens the frozen covariance data when the representation identity holds at `η`. -/
lemma FinRep.freeze_whitens {C : CovData m q N} {F : FinRep q N m} {η : N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = C.Sig n 0 η)
    (hrep : ∀ n u, (V n)⁻¹ * C.Sig n u η * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u F.η₀)) :
    (F.freeze η).WhitensCov (C.freeze η).Sig V :=
  fun n => ⟨(hV n).1, (hV n).2, fun u _ => hrep n u⟩

/-- The score field depends only on the covariances along `u` (not on the reference law of the likelihood ratio). -/
lemma CovData.scoreField_congr {C₁ C₂ : CovData m q N} {n : ℕ} {e₁ e₂ : N}
    (h : ∀ v, C₁.Sig n v e₁ = C₂.Sig n v e₂) (u : Fin q → ℝ) (y : EuclideanSpace ℝ (Fin (m n))) :
    C₁.scoreField n u e₁ y = C₂.scoreField n u e₂ y := by
  funext a
  have key : ∀ (C : CovData m q N) (e : N), (fun t : ℝ => C.logLik n (u + t • Pi.single a 1) e y) =
      fun t => Real.log (mvGaussianPDFReal (C.Sig n (u + t • Pi.single a 1) e) y) -
        Real.log (mvGaussianPDFReal (C.Sig n 0 C.η₀) y) := fun C e => funext fun t => by
    simp only [CovData.logLik]
    rw [Real.log_div (mvGaussianPDFReal_pos (C.Sig_pd n _ e) y).ne'
      (mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y).ne']
  simp only [CovData.scoreField]
  rw [key C₁ e₁, key C₂ e₂, deriv_sub_const, deriv_sub_const]
  simp only [h]

/-- The information field of the frozen data at `η` is that of `C` at `η`. -/
lemma CovData.infoField_freeze (C : CovData m q N) (η : N) (n : ℕ) (u : Fin q → ℝ) :
    (C.freeze η).infoField n u η = C.infoField n u η := by
  ext a b
  simp only [CovData.infoField, of_apply]
  have h := CovData.scoreField_congr (C₁ := C.freeze η) (C₂ := C) (n := n) (e₁ := η) (e₂ := η) (fun v => rfl) u
  simp only [h]
  rfl

end Freeze

/-- `u + t eₐ` in Euclidean coordinates is `toLp (u.ofLp + t • Pi.single a 1)`. -/
lemma toLp_ofLp_add_smul_single {q : ℕ} (u : EuclideanSpace ℝ (Fin q)) (t : ℝ) (a : Fin q) :
    WithLp.toLp 2 (u.ofLp + t • Pi.single a 1) = u + t • EuclideanSpace.single a (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

/-- **(b) at `η*` with (c1) gives the uniform information approximation, entrywise** (generic form): if a
representation `F'` (base point arbitrary) whitens `C` at `η*` only (`V'V'ᵀ = Σ(0,η*)`,
`V'⁻¹Σ(u,η*)V'⁻ᵀ = I + Φᵀdiag(r'_{u})Φ`), with `F'.LocalM`, `Σ'(η*)` the `u`-derivatives at `(0,η*)` and
`Γₙ(η*) - Γₙ(η₀) → 0` (`Γ = C.info`), then `sup_{‖u‖≤T}|Iₙ(u,η*) - Γₙ(η₀)| → 0` entrywise. -/
theorem infoField_unif_of_rep {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {C : CovData m q N} {ηs : N} {F' : FinRep q N m} {V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hV : ∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = C.Sig n 0 ηs)
    (hrep : ∀ n u, (V' n)⁻¹ * C.Sig n u ηs * ((V' n)⁻¹)ᵀ = 1 + symMat (F'.Φ n) (F'.r n u F'.η₀))
    (hL : F'.LocalM) (hd : ∀ n a, HasDerivAt (fun t : ℝ => C.Sig n (t • Pi.single a 1) ηs) (C.dSig n ηs a) 0)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n ηs i j - C.info n C.η₀ i j) atTop (𝓝 0)) (T ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ i j, |C.infoField n u ηs i j - C.info n C.η₀ i j| ≤ ε := by
  have hW := FinRep.freeze_whitens (F := F') hV hrep
  have hd' : (C.freeze ηs).IsDeriv := fun n _ a => hd n a
  have h1 : ∀ᶠ n in atTop, ∀ i j, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
      |(C.freeze ηs).toExper.I n u ηs i j - (C.freeze ηs).toExper.Γ n ηs i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      DeriveSup.infoField_sub_info_unif (C.freeze ηs).isCovExper_toExper hd' hW (FinRep.freeze_localM hL ηs) T
        (ε / 2) (by linarith) i j
  have h2 : ∀ᶠ n in atTop, ∀ i j, |C.info n ηs i j - C.info n C.η₀ i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have := (hc1 i j).abs
      rw [abs_zero] at this
      exact this.eventually (ge_mem_nhds (by linarith))
  filter_upwards [h1, h2] with n hn1 hn2 u hu i j
  have e1 : (C.freeze ηs).toExper.I n u ηs i j = C.infoField n u ηs i j := by
    show (C.freeze ηs).infoField n u ηs i j = _
    rw [CovData.infoField_freeze]
  have e2 : (C.freeze ηs).toExper.Γ n ηs i j = C.info n ηs i j := rfl
  have h := hn1 i j u hu
  rw [e1, e2] at h
  have := abs_sub_le (C.infoField n u ηs i j) (C.info n ηs i j) (C.info n C.η₀ i j)
  linarith [hn2 i j]

/-! ### Part 2 -/

section P2

open GaussianLean.Skeleton

variable {q r : ℕ}

/-- **The skeleton's information at `(u,η)` is the information field of the covariance data** (the analogue
of `IsCovExper.I_eq`; the Fisher information of `N(0,Σₙ(ϑ₀+Δu,η))` in the local coordinates):
`ΔIₙ(u,η)Δ = C.infoField n u η`. For `C = hc.cov` it is proved from the link field `P2IsCovModel.Info_eqN`
(`P2IsCovModel.infoMatches`). -/
def P2InfoMatches (M : P2Model q r) (C : CovData M.N q (P2Vec r)) : Prop :=
  ∀ n (u : P2Vec q) η, P2norm (M.Δ n) (M.Info n u η) = C.infoField n u.ofLp η

variable {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- `Γₙ(η)` of a `P2IsCovModel` is the information of its covariance data. -/
lemma P2IsCovModel.Γn_eq_info (hc : P2IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (η : P2Vec r) :
    M.Γn n η = hc.cov.info n η := by
  rw [hc.Γn_eqN]
  ext a b
  simp only [CovData.info, hc.cov_Sig_zero]
  rfl

/-- The skeleton's Gaussian log-likelihood ratio of a data vector is that of the covariance data `hc.cov`. -/
lemma P2IsCovModel.logLikY_eq (hc : P2IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (u : Fin q → ℝ) (η : P2Vec r)
    (y : EuclideanSpace ℝ (Fin (M.N n))) : M.logLikY n (WithLp.toLp 2 u) η y = hc.cov.logLik n u η y := by
  have e : hc.cov.Sig n u η = SigN n (WithLp.toLp 2 u) η := rfl
  simp only [P2Model.logLikY, CovData.logLik, e, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero, hc.SigN_eq]
  rw [Real.log_div (mvGaussianPDFReal_pos (hc.SigN_pd n _ η) _).ne' (mvGaussianPDFReal_pos (hc.SigN_pd n 0 M.η0) _).ne']

/-- The partial derivative in `u_a` of the skeleton's log-likelihood ratio of a data vector is the score field of the
covariance data. -/
lemma P2IsCovModel.deriv_logLikY (hc : P2IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (u : P2Vec q) (η : P2Vec r)
    (y : EuclideanSpace ℝ (Fin (M.N n))) (a : Fin q) :
    deriv (fun t : ℝ => M.logLikY n (u + t • EuclideanSpace.single a 1) η y) 0 = hc.cov.scoreField n u.ofLp η y a := by
  simp only [CovData.scoreField]
  congr 1
  funext t
  rw [← toLp_ofLp_add_smul_single, hc.logLikY_eq]

/-- **The link `P2InfoMatches` is proved** from the information link field `P2IsCovModel.Info_eqN` (the analogue of
`IsCovExper.I_eq`): the information field of the skeleton is that of the covariance data. -/
theorem P2IsCovModel.infoMatches (hc : P2IsCovModel M Sig dSig SigN dSigN) : P2InfoMatches M hc.cov := by
  intro n u η
  rw [hc.Info_eqN]
  ext a b
  simp only [CovData.infoField, of_apply, hc.deriv_logLikY]
  rfl

/-- **`hinfo` for Part 2 from the paper's hypotheses** (the analogue of `infoUnif_of_paperHyps`): with
`P2InfoMatches` (proved, `P2IsCovModel.infoMatches`), at every `η*` with `HypC`, (B) at `η*` (through `P2RepMatches.bpt`, `hcond_of_p2RepMatches`) and
(c1) at `η*` (`hc1`) give `M.InfoUnif η*`. -/
theorem p2InfoUnif_of_paperHyps (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (hM : P2RepMatches M nobs SigN dSigN F V)
    (hc1 : ∀ ηs, M.HypC nobs ηs → Tendsto (fun n => M.Γn n ηs - M.Γn n M.η0) atTop (𝓝 0)) :
    ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs := by
  intro ηs hH T ε hε
  have hP := hcond_of_p2RepMatches hM h0.η₀_eq (fun n η => hc.SigN_pd n 0 η) ηs hH
  obtain ⟨F', V', hV', hrep', hL'⟩ := hP.repB
  have hc1' : ∀ i j, Tendsto (fun n => hc.cov.info n ηs i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp (hc1 ηs hH) |>.congr
      fun n => by simp [hc.Γn_eq_info]; rfl
  have hV : ∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = hc.cov.Sig n 0 ηs := fun n =>
    ⟨(hV' n).1, by rw [hc.cov_Sig_zero]; exact (hV' n).2⟩
  have hu := infoField_unif_of_rep (C := hc.cov) hV (fun n u => hrep' n u) hL' (fun n a => hP.deriv n a) hc1' T ε hε
  filter_upwards [hu] with n hn u hu i j
  rw [hc.infoMatches n u ηs, show M.Γn n M.η0 = hc.cov.info n hc.cov.η₀ from hc.Γn_eq_info n M.η0]
  refine hn u.ofLp ((norm_le_norm_toLp u.ofLp).trans (by simpa using hu)) i j

end P2

/-! ### Part 3 -/

section P3

open GaussianLean.Skeleton

variable {q r : ℕ}

/-- **The skeleton's information at `(u,η)` is the information field of the covariance data** (Part 3, as
`P2InfoMatches`; proved for `hc.cov` by `P3IsCovModel.infoMatches`). -/
def P3InfoMatches (M : P3Model q r) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ n (u : P3Vec q) η, P3norm (M.Δ n) (M.Info n u η) = C.infoField n u.ofLp η

variable {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- `Γₙ(η)` of a `P3IsCovModel` is the information of its covariance data. -/
lemma P3IsCovModel.Γn_eq_info (hc : P3IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (η : P3Vec r) :
    M.Γn n η = hc.cov.info n η := by
  rw [hc.Γn_eqN]
  ext a b
  simp only [CovData.info, hc.cov_Sig_zero]
  rfl

/-- The skeleton's Gaussian log-likelihood ratio of a data vector is that of the covariance data `hc.cov`. -/
lemma P3IsCovModel.logLikY_eq (hc : P3IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r)
    (y : EuclideanSpace ℝ (Fin (M.N n))) : M.logLikY n (WithLp.toLp 2 u) η y = hc.cov.logLik n u η y := by
  have e : hc.cov.Sig n u η = SigN n (WithLp.toLp 2 u) η := rfl
  simp only [P3Model.logLikY, CovData.logLik, e, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero, hc.SigN_eq]
  rw [Real.log_div (mvGaussianPDFReal_pos (hc.SigN_pd n _ η) _).ne' (mvGaussianPDFReal_pos (hc.SigN_pd n 0 M.η0) _).ne']

/-- The partial derivative in `u_a` of the skeleton's log-likelihood ratio of a data vector is the score field of the
covariance data. -/
lemma P3IsCovModel.deriv_logLikY (hc : P3IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (u : P3Vec q) (η : P3Vec r)
    (y : EuclideanSpace ℝ (Fin (M.N n))) (a : Fin q) :
    deriv (fun t : ℝ => M.logLikY n (u + t • EuclideanSpace.single a 1) η y) 0 = hc.cov.scoreField n u.ofLp η y a := by
  simp only [CovData.scoreField]
  congr 1
  funext t
  rw [← toLp_ofLp_add_smul_single, hc.logLikY_eq]

/-- **The link `P3InfoMatches` is proved** from the information link field `P3IsCovModel.Info_eqN` (the analogue of
`IsCovExper.I_eq`): the information field of the skeleton is that of the covariance data. -/
theorem P3IsCovModel.infoMatches (hc : P3IsCovModel M Sig dSig SigN dSigN) : P3InfoMatches M hc.cov := by
  intro n u η
  rw [hc.Info_eqN]
  ext a b
  simp only [CovData.infoField, of_apply, hc.deriv_logLikY]
  rfl

/-- **`hinfo` for Part 3 from the paper's hypotheses** (as `p2InfoUnif_of_paperHyps`). -/
theorem p3InfoUnif_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hc1 : ∀ ηs, M.HypC nobs ηs → Tendsto (fun n => M.Γn n ηs - M.Γn n M.η0) atTop (𝓝 0)) :
    ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs := by
  intro ηs hH T ε hε
  have hP := hcond_of_p3RepMatches hM h0.η₀_eq (fun n η => hc.SigN_pd n 0 η) ηs hH
  obtain ⟨F', V', hV', hrep', hL'⟩ := hP.repB
  have hc1' : ∀ i j, Tendsto (fun n => hc.cov.info n ηs i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp (hc1 ηs hH) |>.congr
      fun n => by simp [hc.Γn_eq_info]; rfl
  have hV : ∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = hc.cov.Sig n 0 ηs := fun n =>
    ⟨(hV' n).1, by rw [hc.cov_Sig_zero]; exact (hV' n).2⟩
  have hu := infoField_unif_of_rep (C := hc.cov) hV (fun n u => hrep' n u) hL' (fun n a => hP.deriv n a) hc1' T ε hε
  filter_upwards [hu] with n hn u hu i j
  rw [hc.infoMatches n u ηs, show M.Γn n M.η0 = hc.cov.info n hc.cov.η₀ from hc.Γn_eq_info n M.η0]
  refine hn u.ofLp ((norm_le_norm_toLp u.ofLp).trans (by simpa using hu)) i j

end P3

end MLEJets.Bridge
