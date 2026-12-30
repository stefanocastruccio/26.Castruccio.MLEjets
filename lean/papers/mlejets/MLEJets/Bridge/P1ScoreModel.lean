import MLEJets.Bridge.P1ScoreFamily
import MLEJets.Bridge.P3FieldEquivD18
import MLEJets.Bridge.IdentifyFieldP1
import GaussianLean.Tapers.SpectralRates
import GaussianLean.Lattice.BallPowerDiverge

/-!
# Part 1: the model of a `P1ScoreFamily`, and `thm:genlan` with the model/skeleton links derived

* `CovData.info_posSemidef`: the Gaussian information `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)` is positive semidefinite;
  `CovData.info_of_scale`, `P1ScoreFamily.info_scale`: `Γₙ = ΔₙIₙΔₙ` (chain rule in `ϑ = ϑ₀ + Δu`).
* `P1ScoreFamily.fieldEquiv`: the laws of the field on a bounded `D` at `(ϑ₀,η)`, `η ∈ H'`, and at the truth are
  equivalent (spectral Feldman–Hájek, `fieldLaw_trim_equiv_of_powerLaw`).
* `P1ScoreFamily.model`: the Part 1 `Model` of the family on a design (`Iₙ` the information about `ϑ`,
  `Δₙ = diag(Iₙ)^{-1/2}`, `𝒰ₙ = Δₙ⁻¹(U − ϑ₀)`, …); `locSet_convex`, `balls_locSet`, `cubeHull_locSet` (hypothesis (P)),
  `L2_model` (`lem:gdhs`(d)), `Jm_tendsto` (`J_{n,a} → ∞` for `2γ_a ≤ d`).
* `genlan_P1Score_model`: `thm:genlan` on the model, inputs left: `FieldThm`, `InfoAss`, and the setting.
* `instFamily_setting`: the setting hypotheses hold for the non-degenerate `instFamily`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false

/-- **The Gaussian information `Γₙ(η) = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)` is positive semidefinite** (a Gram matrix,
`quadComb_sq_sum`). -/
theorem CovData.info_posSemidef {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (n : ℕ) (η : N) :
    (C.info n η).PosSemidef := by
  rw [C.info_eq n η, ← quadScoreCov_half_eq_gInfo (fun n a => C.Dw n η a) n (fun a => C.Dw_symm n η a)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b; simp [AsymptoticStats.quadScoreCov, Matrix.conjTranspose_apply, mul_comm]
  · simp only [star_trivial]
    rw [← AsymptoticStats.quadComb_sq_sum]
    positivity

/-- The information of covariance data with the same `Σₙ(0,η)` and derivatives scaled by `δ`:
`Γ' = diag(δ) Γ diag(δ)`. -/
theorem CovData.info_of_scale {m : ℕ → ℕ} {q : ℕ} {N : Type*} {C C' : CovData m q N} (n : ℕ) (η : N)
    (δ : Fin q → ℝ) (hS : C'.Sig n 0 η = C.Sig n 0 η) (hD : ∀ a, C'.dSig n η a = δ a • C.dSig n η a) :
    C'.info n η = diagonal δ * C.info n η * diagonal δ := by
  ext a b
  rw [mul_diagonal, diagonal_mul]
  simp only [CovData.info, of_apply, hS, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d)

/-- The unit norming `Δ ≡ 1` (the parameter `ϑ` itself). -/
def one : ℕ → Fin q → ℝ := fun _ _ => 1

lemma Sig_cov_zero (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ Δ' : ℕ → Fin q → ℝ) (n : ℕ) (η : N) :
    (P.cov K x Δ).Sig n 0 η = (P.cov K x Δ').Sig n 0 η := by
  simp only [P1CovData.Sig, cov, p3Loc_zero]

lemma dSigE_scale (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : N) (a : Fin q) :
    (P.cov K x Δ).dSigE (P.DrE Δ) n η a = Δ n a • (P.cov K x one).dSigE (P.DrE one) n η a := by
  simp only [P1CovData.dSigE]
  rw [← GaussianLean.specCov_const_mul]
  congr 1; funext ω
  simp only [DrE_single, p3Loc_zero, one, cov]
  ring

/-- **`Γₙ = ΔₙIₙΔₙ`**: the information in the local coordinates `ϑ = ϑ₀ + Δu` is `Δ` times the information
about `ϑ` (`Δ ≡ 1`) times `Δ` (chain rule: `∂_{u_a}r = Δₐ∂_{ϑ_a}r`). -/
theorem info_scale (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : N) :
    ((P.cov K x Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE Δ)).info n η =
      diagonal (Δ n) * ((P.cov K x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)).info n η *
        diagonal (Δ n) :=
  CovData.info_of_scale (m := K) (C := (P.cov K x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one))
    (C' := (P.cov K x Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE Δ)) n η (Δ n)
    (P.Sig_cov_zero K x Δ one n η) (fun a => P.dSigE_scale K x Δ n η a)

instance isFiniteMeasure_spec (θ : Fin q → ℝ) (η : N) :
    IsFiniteMeasure (spectralMeasure volume fun ω : E => Real.exp (P.ℓ θ η ω)) :=
  isFiniteMeasure_spectralMeasure volume (P.integrable_exp θ η)

/-! ### `hFH`: equivalence of the laws of the field on a bounded `D` (spectral Feldman–Hájek) -/

/-- `|log f_{θ₀,η} − log f₀| ≤ C_ℓR_H w_{γ'}` on `H'` (mean value inequality, `|∂_η log f| ≤ Cw_{γ'}`). -/
lemma ell_eta_sub_le {η : N} (hη : η ∈ P.H') (ω : E) :
    |P.ℓ P.θ0 η ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * P.RH * wN P.γ' ‖ω‖ := by
  have := GaussianLean.R1.mvt_nuis (fun e => P.ℓ P.θ0 e ω) (fun e => P.Dηℓ P.θ0 e ω) P.H' P.H'_convex
    (fun e he => (P.dη P.θ0 P.θ0_mem e he ω).hasFDerivWithinAt) (P.Cℓ * wN P.γ' ‖ω‖)
    (fun e he => P.bη P.θ0 P.θ0_mem e he ω) P.η0_mem hη
  calc _ ≤ P.Cℓ * wN P.γ' ‖ω‖ * ‖η - P.η0‖ := this
    _ ≤ P.Cℓ * wN P.γ' ‖ω‖ * P.RH :=
        mul_le_mul_of_nonneg_left (P.H'_bd η hη) (mul_nonneg P.Cℓ_nonneg (wN_nonneg _ _))
    _ = _ := by ring

/-- **`hFH` for the family** (`thm:lk-field` input, `supp/tool_lik.tex`: spectral Feldman–Hájek,
Skorokhod–Yadrenko): for `η ∈ H'` and a bounded `D`, the laws of the field on `D` with spectral densities
`f_{θ₀,η}` and `f₀ = f_{θ₀,η₀}` are equivalent. Route: `ass:ellip` at the truth and the range bound give two-sided
power-law bounds at `(θ₀,η)`; `|f_{θ₀,η}/f₀ − 1| ≤ C w_{γ'}` (mean value inequality), square integrable as `2γ' > d`;
then `fieldLaw_trim_equiv_of_powerLaw`. -/
theorem fieldEquiv {Dset : Set E} (hD : Bornology.IsBounded Dset) {η : N} (hη : η ∈ P.H') :
    AsymptoticStats.FieldEquiv (spectralMeasure volume fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) Dset
      (gaussianField (spectralMeasure volume fun ω => Real.exp (P.ℓ P.θ0 η ω))) := by
  have hs : 0 ≤ P.s := (Nat.cast_nonneg d).trans P.s_gt.le
  have hγ' : 0 ≤ P.γ' := by
    have := P.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hlo : ∀ ω : E, P.c0 * Real.exp (-P.Kr) * (1 + ‖ω‖) ^ (-P.s) ≤ Real.exp (P.ℓ P.θ0 η ω) := fun ω => by
    have h := (P.ratio_bd P.θ0_mem hη ω).1
    rw [le_div_iff₀ (Real.exp_pos _)] at h
    calc P.c0 * Real.exp (-P.Kr) * (1 + ‖ω‖) ^ (-P.s) = Real.exp (-P.Kr) * (P.c0 * (1 + ‖ω‖) ^ (-P.s)) := by ring
      _ ≤ Real.exp (-P.Kr) * Real.exp (P.ℓ P.θ0 P.η0 ω) :=
          mul_le_mul_of_nonneg_left (P.lo ω) (Real.exp_pos _).le
      _ ≤ _ := h
  have hhi : ∀ ω : E, Real.exp (P.ℓ P.θ0 η ω) ≤ P.C0 * Real.exp P.Kr * (1 + ‖ω‖) ^ (-P.s) := fun ω => by
    have h := (P.ratio_bd P.θ0_mem hη ω).2
    rw [div_le_iff₀ (Real.exp_pos _)] at h
    calc _ ≤ Real.exp P.Kr * Real.exp (P.ℓ P.θ0 P.η0 ω) := h
      _ ≤ Real.exp P.Kr * (P.C0 * (1 + ‖ω‖) ^ (-P.s)) :=
          mul_le_mul_of_nonneg_left (P.hi ω) (Real.exp_pos _).le
      _ = _ := by ring
  set A := P.Cℓ * P.RH * Real.exp (P.Cℓ * P.RH)
  have hRH : 0 ≤ P.RH := (norm_nonneg _).trans (P.H'_bd P.η0 P.η0_mem)
  have hint : Integrable (fun ω : E => A ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ'))) := by
    refine (integrable_one_add_norm ?_).const_mul _
    rw [finrank_euclideanSpace_fin]; exact P.γ'_gt
  have hL2 : ∫⁻ ω, ENNReal.ofReal ((Real.exp (P.ℓ P.θ0 η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) hint.lintegral_lt_top
    have ht := P.ell_eta_sub_le hη ω
    have hw0 := wN_nonneg P.γ' ‖ω‖
    have hw1 : wN P.γ' ‖ω‖ ≤ 1 := wN_le_one hγ' _
    have hC := P.Cℓ_nonneg
    have h1 : |Real.exp (P.ℓ P.θ0 η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1| ≤ A * wN P.γ' ‖ω‖ := by
      rw [← Real.exp_sub]
      refine (GaussianLean.Taper.abs_exp_sub_one_le' _).trans ?_
      have hle : |P.ℓ P.θ0 η ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * P.RH :=
        ht.trans (by simpa using mul_le_mul_of_nonneg_left hw1 (mul_nonneg hC hRH))
      calc |P.ℓ P.θ0 η ω - P.ℓ P.θ0 P.η0 ω| * Real.exp |P.ℓ P.θ0 η ω - P.ℓ P.θ0 P.η0 ω|
          ≤ (P.Cℓ * P.RH * wN P.γ' ‖ω‖) * Real.exp (P.Cℓ * P.RH) :=
            mul_le_mul ht (Real.exp_le_exp.2 hle) (Real.exp_pos _).le (by positivity)
        _ = A * wN P.γ' ‖ω‖ := by ring
    have hw : wN P.γ' ‖ω‖ ^ 2 = (1 + ‖ω‖) ^ (-(2 * P.γ')) := by
      rw [wN, abs_norm, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    calc _ = |Real.exp (P.ℓ P.θ0 η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (A * wN P.γ' ‖ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := by rw [mul_pow, hw]
  have hm : ∀ e, Measurable fun ω : E => Real.exp (P.ℓ P.θ0 e ω) := fun e =>
    Real.measurable_exp.comp (P.meas _ _)
  obtain ⟨h1, h2⟩ := fieldLaw_trim_equiv_of_powerLaw (V := E) (hm P.η0) (P.integrable_exp P.θ0 P.η0) (hm η)
    (P.integrable_exp P.θ0 η) P.c0_pos (mul_pos P.c0_pos (Real.exp_pos _)) hs P.lo P.hi hlo hhi hL2 hD
  exact ⟨trim_ac_congr (sigmaU_eq_fieldSigma Dset) _ _ h1, trim_ac_congr (sigmaU_eq_fieldSigma Dset) _ _ h2⟩

end P1ScoreFamily

/-! ### The model of the family on a design -/

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d)

/-- `Δ⁻¹(S − ϑ₀)`: the local image of a parameter set `S` under `ϑ = ϑ₀ + Δₙu`. -/
def locSet (Δ : ℕ → Fin q → ℝ) (S : Set (Fin q → ℝ)) (n : ℕ) : Set (Fin q → ℝ) :=
  {u | p3Loc P.θ0 (Δ n) u ∈ S}

/-- **The Fisher information `Iₙ` about `ϑ`** at the truth on the design (the Gaussian information
`½tr(Σ⁻¹∂_aΣΣ⁻¹∂_bΣ)` of the data with the unit norming). -/
noncomputable def Iθ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℝ :=
  ((P.cov K x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)).info n P.η0

/-- **The norming `Δₙ = diag(Iₙ)^{-1/2}`** (`ass:info`). -/
noncomputable def Δn (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) :
    ℕ → Fin q → ℝ :=
  fun n a => 1 / √(P.Iθ K x hx n a a)

/-- `J_{n,a} = ∫_{|ω| < K_n^{1/d}} m_a²`. -/
noncomputable def Jm (K : ℕ → ℕ) (n : ℕ) (a : Fin q) : ℝ :=
  ∫ ω in Metric.ball (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹)), P.m a ω ^ 2

/-- The constant `C_* = max(1, C_b)` of the envelopes `M_a = C_*Δ_am_a`. -/
noncomputable def Cs : ℝ := max 1 P.Cb

/-- `ass:ellip` for the family (at the truth; evenness). -/
def EllipP : Prop :=
  (∀ ω : E, P.c0 * (1 + ‖ω‖) ^ (-P.s) ≤ Real.exp (P.ℓ P.θ0 P.η0 ω) ∧
    Real.exp (P.ℓ P.θ0 P.η0 ω) ≤ P.C0 * (1 + ‖ω‖) ^ (-P.s)) ∧ ∀ θ η (ω : E), P.ℓ θ η (-ω) = P.ℓ θ η ω

/-- `ass:score`(a) for the family on `U × H'`. -/
def ScoreP : Prop :=
  (∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ a (ω : E), |P.Dℓ θ η ω (Pi.single a 1)| ≤ P.Cℓ * wN (P.γ a) ‖ω‖) ∧
  (∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ a b (ω : E),
    |P.D2ℓ a θ η ω (Pi.single b 1)| ≤ P.Cℓ * (wN (P.γ a) ‖ω‖ * wN (P.γ b) ‖ω‖)) ∧
  (∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω : E, ‖P.Dηℓ θ η ω‖ ≤ P.Cℓ * wN P.γ' ‖ω‖) ∧
  (∀ a, ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω : E, ‖P.DηDℓ a θ η ω‖ ≤ P.Cℓ * (wN (P.γ a) ‖ω‖ * wN P.γ' ‖ω‖))

lemma ellipP : P.EllipP := ⟨fun ω => ⟨P.lo ω, P.hi ω⟩, P.even⟩

lemma scoreP : P.ScoreP := ⟨P.b1, P.b2, P.bη, P.bηd⟩

/-- **The Part 1 model of the family** on the design `x` (`sec:gdconditional`): the Gaussian experiment of
`F n u η = f_{ϑ₀+Δₙu,η}` with `Δₙ = diag(Iₙ)^{-1/2}`, its `L²` representation (square-root whitening, envelopes
`C_*Δₐm_a`, `𝒰ₙ = 𝒰θₙ = Δₙ⁻¹(U − ϑ₀)`, `Uθₙ = Δₙ⁻¹(Θ − ϑ₀)`), `Iₙ` the information about `ϑ`, `J` as in
`ass:info`, `H'` of `ass:score`, `ass:ellip`/`ass:score` as the family's statements, known smoothness
(`UnkExtra = True`), the uniformity clause of `ass:ident` as `H ⊆ H'`, `Dense`: the design points accumulate at every
point of `D`, `Equiv H`: the laws of the field on `D` at `(ϑ₀,η)`, `η ∈ H`, and at the truth are equivalent. The
opaque field-level objects `O`, the trace `trE2` and the divergences `kl₁`, `kl₂` are parameters. -/
noncomputable def model (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 : ℕ → (Fin q → ℝ) → ℝ) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    Model (fun n => EuclideanSpace ℝ (Fin (K n))) q N d where
  «E» := ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).toExper
  R := (P.cov K x (P.Δn K x hx)).toRep ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (P.DrE (P.Δn K x hx))
    (P.D2rE (P.Δn K x hx)) (P.Δn K x hx) P.m P.Cs (P.locSet (P.Δn K x hx) P.U) P.H' kl₁ kl₂
  O := O
  I := P.Iθ K x hx
  Δ := P.Δn K x hx
  Jm := P.Jm K
  trE2 := trE2
  H' := P.H'
  𝒰 := P.locSet (P.Δn K x hx) P.U
  Uθ := P.locSet (P.Δn K x hx) Θ
  𝒰θ := P.locSet (P.Δn K x hx) P.U
  Ellip := P.EllipP
  ScoreA := P.ScoreP
  UnkExtra := True
  IdentUnif H := H ⊆ P.H'
  Dense := ∀ y ∈ Dset, ∀ ε > 0, ∀ᶠ n in atTop, ∃ j, dist (x n j) y < ε
  Equiv H := ∀ η ∈ H, AsymptoticStats.FieldEquiv (spectralMeasure volume fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) Dset
    (gaussianField (spectralMeasure volume fun ω => Real.exp (P.ℓ P.θ0 η ω)))

/-! #### The local sets -/

lemma locSet_convex (Δ : ℕ → Fin q → ℝ) {S : Set (Fin q → ℝ)} (hS : Convex ℝ S) (n : ℕ) :
    Convex ℝ (P.locSet Δ S n) := by
  intro u hu v hv a b ha hb hab
  have e : p3Loc P.θ0 (Δ n) (a • u + b • v) = a • p3Loc P.θ0 (Δ n) u + b • p3Loc P.θ0 (Δ n) v := by
    ext i; simp only [p3Loc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-P.θ0 i) * hab
  show p3Loc P.θ0 (Δ n) (a • u + b • v) ∈ S
  rw [e]; exact hS hu hv ha hb hab

lemma norm_p3Loc_sub_le (Δ : Fin q → ℝ) (u v : Fin q → ℝ) {ε T : ℝ} (hε : ∀ a, |Δ a| ≤ ε) (hT : ‖u - v‖ ≤ T)
    (hε0 : 0 ≤ ε) : ‖p3Loc P.θ0 Δ u - p3Loc P.θ0 Δ v‖ ≤ ε * T := by
  refine (pi_norm_le_iff_of_nonneg (by have := (norm_nonneg _).trans hT; positivity)).2 fun a => ?_
  have hu := (norm_le_pi_norm (u - v) a).trans hT
  simp only [p3Loc, Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs] at hu ⊢
  rw [show P.θ0 a + Δ a * u a - (P.θ0 a + Δ a * v a) = Δ a * (u a - v a) by ring, abs_mul]
  exact mul_le_mul (hε a) hu (abs_nonneg _) hε0

/-- **`B_T ⊆ Δₙ⁻¹(S − ϑ₀)` eventually** for `S` a neighbourhood of `ϑ₀` and `Δₙ → 0`. -/
lemma balls_locSet {Δ : ℕ → Fin q → ℝ} (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {S : Set (Fin q → ℝ)}
    (hS : S ∈ 𝓝 P.θ0) (T : ℝ) : ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ P.locSet Δ S n := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  have hT1 : 0 < |T| + 1 := by positivity
  have hev : ∀ᶠ n in atTop, ∀ a, |Δ n a| ≤ ε / 2 / (|T| + 1) := by
    rw [eventually_all]; intro a
    have := (hΔ a).abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev] with n hn u hu
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have h0 : p3Loc P.θ0 (Δ n) 0 = P.θ0 := p3Loc_zero _ _
  have hu' : ‖u - 0‖ ≤ |T| := by rw [sub_zero]; exact (mem_closedBall_zero_iff.1 hu).trans (le_abs_self T)
  have := P.norm_p3Loc_sub_le (Δ n) u 0 hn hu' (by positivity)
  rw [h0] at this
  calc _ ≤ ε / 2 / (|T| + 1) * |T| := this
    _ ≤ ε / 2 / (|T| + 1) * (|T| + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ < ε := by field_simp; linarith

/-- **`Uₙ⁺ ⊆ 𝒰ₙ` eventually** (`(P)`): the unit cubes in `u` that meet `Δₙ⁻¹(Θ − ϑ₀)` lie in `Δₙ⁻¹(U − ϑ₀)` once
`max_a Δₙₐ` is below the distance `ε` from `Θ` to the complement of `U`. -/
lemma cubeHull_locSet {Δ : ℕ → Fin q → ℝ} (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    {Θ : Set (Fin q → ℝ)} (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) :
    ∀ᶠ n in atTop, cubeHull (P.locSet Δ Θ n) ⊆ P.locSet Δ P.U n := by
  obtain ⟨ε, hε, hU⟩ := hΘU
  have hev : ∀ᶠ n in atTop, ∀ a, |Δ n a| ≤ ε / 2 := by
    rw [eventually_all]; intro a
    have := (hΔ a).abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev] with n hn u hu
  obtain ⟨k, hk, y, hy, hky⟩ := hu
  have huy : ‖u - y‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hk a).1, (hk a).2, (hky a).1, (hky a).2]
  have := P.norm_p3Loc_sub_le (Δ n) u y hn huy (by positivity)
  exact hU _ hy _ (by linarith)

end P1ScoreFamily

/-! ### `thm:genlan` on the model of the family -/

section GenlanModel

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- `(V3)`, `Δ²∫m²dμ_T ≤ C`, for the model, from `pa-lem:verify`(iii) (`P1CovData.L2_of_gdhs`, radial
non-increasing envelopes `m_a = (1+|ω|)^{-γ_a}`). -/
theorem P1ScoreFamily.L2_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hnorm : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, P.Δn K x hx n a ^ 2 * P.Jm K n a ≤ C') :
    ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((P.Δn K x hx n a * P.m a ω) ^ 2)
        ∂(volume.withDensity ((P.cov K x (P.Δn K x hx)).DT n)) ≤ ENNReal.ofReal C' := by
  set ψ : Fin q → ℝ → ℝ := fun a t => (1 + max t 0) ^ (-P.γ a)
  have hγ := P.γ_nonneg
  refine (P.cov K x (P.Δn K x hx)).L2_of_gdhs hD (P.C0 / P.c0) P.s
    (div_nonneg P.C0_pos.le P.c0_pos.le) P.ratio0 (fun ω => by simp only [cov]; rw [P.even]) hx hxD hK ψ
    (fun a s t hst => Real.rpow_le_rpow_of_nonpos (by positivity)
      (by have := max_le_max_right 0 hst; linarith) (by linarith [hγ a]))
    (fun a t => by positivity)
    (fun a t => Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right t 0]) (by linarith [hγ a]))
    (fun a ω => by simp only [m, wN, ψ, abs_norm, max_eq_left (norm_nonneg ω)])
    (P.Δn K x hx) (P.Jm K) (fun n a => rfl) hnorm

/-- **`J_{n,a} = ∫_{|ω|<K_n^{1/d}} m_a² → ∞`** for jet coordinates (`sec:coords`: score symbols decaying no faster
than `|ω|^{-d/2}`, i.e. `2γ_a ≤ d`) and `K_n → ∞` (`tendsto_integral_ball_wpow_atTop`). -/
theorem P1ScoreFamily.Jm_tendsto (hK : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (a : Fin q) :
    Tendsto (fun n => P.Jm K n a) atTop atTop := by
  have hd : (0 : ℝ) < d := by
    have := Module.finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin d))
    rw [finrank_euclideanSpace_fin] at this; exact_mod_cast this
  have hR : Tendsto (fun n => ((K n : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.2 hd)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hg := GaussianLean.tendsto_integral_ball_wpow_atTop (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (P.γ_nonneg a) (by rw [finrank_euclideanSpace_fin]; exact hγd a)
  refine (hg.comp hR).congr fun n => ?_
  simp only [Function.comp_apply, P1ScoreFamily.Jm, P1ScoreFamily.m, wN, abs_norm]
  refine setIntegral_congr_fun measurableSet_ball fun ω _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

/-- **`thm:genlan` for a family satisfying the paper's Section 2 conditions, on its model** (`P1ScoreFamily.model`):
`genlan_P1Score` with the model/design links (`hR`, `hX`, `M.𝒰, M.𝒰θ ⊆ 𝒰`, `M.H' ⊆ H'`, `ϑ₀ + Δₙu ∈ U`), the balls,
`Δ ≥ 0`, `1 ≤ C_*`, `C_b ≤ C_*`, the norming bound `L2` (`lem:gdhs`(d) with the `J` of `ass:info`), (P) of
`ass:ident` (from `Θ` a neighbourhood of `ϑ₀` whose `ε`-neighbourhood lies in `U`, `Δₙ → 0`), `GammaLink`
(`Γₙ = ΔₙIₙΔₙ`, chain rule), `hΔ` (`Δₙ = diag(Iₙ)^{-1/2}`, definition), `hpsd` (Gram matrix), `Ellip`, `ScoreA`
(the family's fields) and `hFH` (spectral Feldman–Hájek, `fieldEquiv`) **derived**. Kept: `thm:lk-field`
(`FieldThm`, a named theorem of the skeleton) and `ass:info` (`InfoAss`); `J_{n,a} → ∞` (`hJ`) is derived from
`K_n → ∞` and `2γ_a ≤ d` (jet coordinates, `sec:coords`). Setting data: the design (bounded, injective, `K_n ≥ 1`,
`K_n → ∞`), `Θ` (a neighbourhood of `ϑ₀` whose `ε`-neighbourhood lies in `U`: `ass:ident`, "`ϑ₀` in the interior of
`Θ`" and "`ass:score` on a neighbourhood of `Θ × H`"), and `H₂ ⊆ Hc ⊆ H'` compact convex. -/
theorem genlan_P1Score_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {H₂ Hc : Set N}
    (hF : FieldThm (𝓜).E (𝓜).R (𝓜).O (𝓜).Dense (𝓜).Equiv)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hη₀ : P.η0 ∈ H₂) :
    (LANAt (𝓜).E (𝓜).E.η₀ ∧ ScoreMoments (𝓜).E ∧ ScoreCLT (𝓜).E ∧ LamAt (𝓜).E (𝓜).E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => (𝓜).E.Γ n η i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n η ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E η)) ∧
    ((𝓜).Dense → (𝓜).O.indep ∧ (𝓜).O.expConv H₂) := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hballs := P.balls_locSet hnorm.2.1 hUn
  have hL2 := P.L2_model hx hD hxD hK hnorm.2.2.1
  have hP : ∀ H H₁ : Set N, IdentAss (𝓜) H → H ⊆ (𝓜).H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → (𝓜).Ellip →
      (𝓜).ScoreA → Norming (𝓜) → HypP (𝓜).Uθ (𝓜).𝒰θ H H₁ (𝓜).E.η₀ :=
    fun H H₁ hI _ h1 h2 h3 _ _ hN => ⟨P.locSet_convex _ P.U_convex, P.balls_locSet hN.2.1 hUn,
      P.balls_locSet hN.2.1 hΘ, P.cubeHull_locSet hN.2.1 hΘU, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
      h1, h2, h3⟩
  exact genlan_P1Score P (𝓜) (K := K) (x := x) (hx := hx)
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U)
    (Hs := P.H') (kl₁ := kl₁) (kl₂ := kl₂) rfl (CovData.isCovExper_toExper _) hD hxD
    (fun _ => ⟨subset_rfl, subset_rfl⟩) subset_rfl subset_rfl (fun _ _ hu => hu) (fun _ _ hu => hu) hballs hballs
    hΔ0 (le_max_left _ _) (le_max_right _ _) hL2 hP hF hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo hHc hη₀
    (fun _ _ η hη => P.fieldEquiv hD (hHc.2.2.2 (hHc.2.2.1 hη)))

end GenlanModel

/-- **Satisfiability of the setting hypotheses** of `genlan_P1Score_model` on the non-degenerate instance
`instFamily` (`U = B̄(0,1)`): `Θ = B̄(0,1/2)` is a neighbourhood of `ϑ₀ = 0` whose `1/2`-neighbourhood lies in `U`, and
the jet orders `γ = (0, γ₁)` satisfy `2γ_a ≤ d` when `2γ₁ ≤ d`. -/
theorem instFamily_setting (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ')
    (hγ₁d : 2 * γ₁ ≤ d) :
    Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2) ∈ 𝓝 (instFamily (d := d) s γ₁ γ' hs hγ₁ hγ').θ0 ∧
    (∃ ε > 0, ∀ θ ∈ Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2), ∀ θ' : Fin 2 → ℝ, ‖θ' - θ‖ < ε →
      θ' ∈ (instFamily (d := d) s γ₁ γ' hs hγ₁ hγ').U) ∧
    ∀ a, 2 * (instFamily (d := d) s γ₁ γ' hs hγ₁ hγ').γ a ≤ d := by
  refine ⟨Metric.closedBall_mem_nhds _ (by norm_num), ⟨1 / 2, by norm_num, fun θ hθ θ' h => ?_⟩, fun a => ?_⟩
  · show θ' ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff] at hθ ⊢
    calc ‖θ'‖ = ‖(θ' - θ) + θ‖ := by rw [sub_add_cancel]
      _ ≤ ‖θ' - θ‖ + ‖θ‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  · show 2 * (![0, γ₁] : Fin 2 → ℝ) a ≤ d
    fin_cases a
    · simp
    · simpa using hγ₁d

end MLEJets.Bridge
