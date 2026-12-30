import MLEJets.Bridge.SemiparNoisyMLWorking_52q
import MLEJets.Bridge.NoisyLinCoord_52g
import MLEJets.Bridge.P2CNuisMLStarFin_51p

/-!
# from the logarithmic noise chart to the paper's linear coordinate (review 53l, defect D4, ML part)

Every ML clause of the noisy branches has its noise coordinate in the logarithmic chart. In branches (ii), (iii)
of `thm:semipar` this is `noisyLocSetS`; in branch (iv) it is `noisyRawSet_52m`. In both,
`σ_ε² = σ₀² exp(Δₙ,ε uₑ/σ₀²)`. The paper's local parameter is linear in `σ_ε²`:
`vₑ = Δₙ,ε⁻¹(σ̂_ε² − σ₀²)`. The map from the model coordinate `u` to the paper's coordinate `v` is
`noisyLinH Δ σ₀² n`. It leaves the jet coordinates unchanged (`noisyLinH_castSucc`) and has
`σ₀² + Δₙ,ε·(noisyLinH u)ₑ = σ₀² exp(Δₙ,ε uₑ/σ₀²)` (`noisyLinH_noise_53p`). So `noisyLinH Δ σ₀² n ûₙ` IS the
paper's `Δₙ⁻¹(ϑ̂ − ϑ₀)` for the same maximiser.

Bridging lemmas (generic):

* `abs_exp_div_sub_le_53p`: `|(e^{sv} − 1)/s − v| ≤ s v²` for `s > 0`, `|sv| ≤ 1`;
* `noisyLinH_sub_norm_le_53p`: `‖noisyLinH u − u‖ ≤ (Δₙ,ε/σ₀²)‖u‖²` when `(Δₙ,ε/σ₀²)‖u‖ ≤ 1`;
* **`convP_noisyLinH_53p`**: if `uₙ = O_P(1)` and `Δₙ,ε → 0`, then `noisyLinH uₙ − uₙ = o_P(1)` (review D4, lemma (i));
* `convP_lin_of_expand_53p`: an expansion `ûₙ = Vₙ + o_P(1)`, with `Vₙ` within `o_P(1)` of an `O_P(1)` sequence, holds
  verbatim for the paper's coordinate `noisyLinH ûₙ`;
* `lin_law_53p`: the limit law transfers in the same way (Slutsky).

Restatements in the paper's coordinates, branches (ii), (iii):

* **`semipar_noisy_ml_working_lin_ii_53p`**, **`semipar_noisy_ml_working_lin_iii_53p`**: the conclusions of
  `semipar_noisy_ml_working_{ii,iii}_52q` for the paper's `Δₙ⁻¹(ϑ̂ − ϑ₀)` (linear in `σ_ε²`):
  `Δₙ⁻¹(ϑ̂−ϑ₀) − Γₙ⁻¹Zₙ → 0` in `P⋆`-probability, and `Δₙ⁻¹(ϑ̂−ϑ₀) ⇒ N(0,Γ⁻¹)` along every subsequence with
  `Γₙ → Γ`. Same hypotheses as 52q, nothing added.

Branch (iv) is in `SemiparIvLin_53p.lean`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Generic bridging lemmas -/

/-- `|(e^{sv} − 1)/s − v| ≤ s v²` for `s > 0` and `|sv| ≤ 1`. -/
lemma abs_exp_div_sub_le_53p {s v : ℝ} (hs : 0 < s) (hv : |s * v| ≤ 1) :
    |(Real.exp (s * v) - 1) / s - v| ≤ s * v ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hv
  have e : (Real.exp (s * v) - 1) / s - v = (Real.exp (s * v) - 1 - s * v) / s := by
    field_simp
  rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  calc _ ≤ (s * v) ^ 2 := h
    _ = s * v ^ 2 * s := by ring

/-- **The paper's noise coordinate**: `σ₀² + Δₙ,ε·(noisyLinH u)ₑ = σ₀² exp(Δₙ,ε uₑ/σ₀²)`, the noise variance of the
model coordinate `u`. So `noisyLinH u` is `Δₙ⁻¹(ϑ − ϑ₀)` with the noise variance linear (jets: `noisyLinH_castSucc`). -/
lemma noisyLinH_noise_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (hΔ : Δ n (Fin.last q) ≠ 0)
    (u : Fin (q + 1) → ℝ) :
    σ0sq + Δ n (Fin.last q) * P1ScoreFamily.noisyLinH Δ σ0sq n u (Fin.last q) =
      σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by
  rw [P1ScoreFamily.noisyLinH_last]
  field_simp
  ring

/-- The noise coordinate of `noisyRawSet_52m` (`σ₀² exp(cₙuₑ)`, `cₙ = Δₙ,ε/σ₀²`) is that of `noisyLinH`. -/
lemma nc_mul_eq_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (t : ℝ) :
    P1ScoreFamily.nc Δ σ0sq n * t = Δ n (Fin.last q) * t / σ0sq := by
  unfold P1ScoreFamily.nc
  ring

lemma continuous_noisyLinH_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) :
    Continuous (P1ScoreFamily.noisyLinH Δ σ0sq n) := by
  unfold P1ScoreFamily.noisyLinH
  exact continuous_id.update (Fin.last q) (by fun_prop)

/-- `‖noisyLinH u − u‖ ≤ (Δₙ,ε/σ₀²)‖u‖²` when `(Δₙ,ε/σ₀²)‖u‖ ≤ 1` (sup norm). -/
lemma noisyLinH_sub_norm_le_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (n : ℕ)
    (hΔ : 0 < Δ n (Fin.last q)) (u : Fin (q + 1) → ℝ) (hu : Δ n (Fin.last q) / σ0sq * ‖u‖ ≤ 1) :
    ‖P1ScoreFamily.noisyLinH Δ σ0sq n u - u‖ ≤ Δ n (Fin.last q) / σ0sq * ‖u‖ ^ 2 := by
  have hs : 0 < Δ n (Fin.last q) / σ0sq := div_pos hΔ hσ
  have hul : |u (Fin.last q)| ≤ ‖u‖ := by
    have := norm_le_pi_norm u (Fin.last q)
    rwa [Real.norm_eq_abs] at this
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  by_cases hi : i = Fin.last q
  · subst hi
    rw [Pi.sub_apply, P1ScoreFamily.noisyLinH_last, Real.norm_eq_abs]
    have e : σ0sq * (Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) - 1) / Δ n (Fin.last q) -
        u (Fin.last q) = (Real.exp (Δ n (Fin.last q) / σ0sq * u (Fin.last q)) - 1) / (Δ n (Fin.last q) / σ0sq) -
        u (Fin.last q) := by
      rw [div_mul_eq_mul_div, div_div_eq_mul_div]
      ring
    rw [e]
    refine (abs_exp_div_sub_le_53p hs ?_).trans ?_
    · rw [abs_mul, abs_of_pos hs]; exact (mul_le_mul_of_nonneg_left hul hs.le).trans hu
    · refine mul_le_mul_of_nonneg_left ?_ hs.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hul 2
  · have h0 : (P1ScoreFamily.noisyLinH Δ σ0sq n u - u) i = 0 := by
      simp [P1ScoreFamily.noisyLinH, Function.update_of_ne hi]
    rw [h0, norm_zero]
    positivity

/-- **Review D4, lemma (i)**: if `uₙ = O_P(1)` and `Δₙ,ε → 0`, the paper's coordinate `noisyLinH uₙ` differs from
the logarithmic one by `o_P(1)`. -/
theorem convP_noisyLinH_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    {X : ∀ n, Ω n → Fin (q + 1) → ℝ} (hX : AsymptoticStats.BddP P (fun n ω => ‖X n ω‖)) :
    AsymptoticStats.ConvP P (fun n ω => ‖P1ScoreFamily.noisyLinH Δ σ0sq n (X n ω) - X n ω‖) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs0 : Tendsto (fun n => Δ n (Fin.last q) / σ0sq) atTop (𝓝 0) := by
    simpa using hΔ0.div_const σ0sq
  have ha := hs0.mul_const M'
  have hb := hs0.mul_const (M' ^ 2)
  rw [zero_mul] at ha hb
  filter_upwards [hM, (tendsto_order.1 ha).2 1 one_pos, (tendsto_order.1 hb).2 ε hε] with n hn h1a h1b
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hle
  rw [not_lt, abs_norm] at hle
  rw [abs_norm] at hω
  have hsn : 0 < Δ n (Fin.last q) / σ0sq := div_pos (hΔ n) hσ
  have hX' : ‖X n ω‖ ≤ M' := hle.trans (le_max_left _ _)
  have hb' := noisyLinH_sub_norm_le_53p Δ hσ n (hΔ n) (X n ω)
    ((mul_le_mul_of_nonneg_left hX' hsn.le).trans h1a.le)
  have h2 : Δ n (Fin.last q) / σ0sq * ‖X n ω‖ ^ 2 ≤ Δ n (Fin.last q) / σ0sq * M' ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hX' 2) hsn.le
  linarith

/-- **An expansion in the logarithmic chart is an expansion in the paper's coordinate**: if `ûₙ − Vₙ = o_P(1)`
and `Vₙ − Wₙ = o_P(1)` with `Wₙ = O_P(1)`, then `noisyLinH ûₙ − Vₙ = o_P(1)`. -/
theorem convP_lin_of_expand_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    {S V W : ∀ n, Ω n → Fin (q + 1) → ℝ} (hSV : AsymptoticStats.ConvP P (fun n ω => ‖S n ω - V n ω‖))
    (hVW : AsymptoticStats.ConvP P (fun n ω => ‖V n ω - W n ω‖)) (hW : AsymptoticStats.BddP P (fun n ω => ‖W n ω‖)) :
    AsymptoticStats.ConvP P (fun n ω => ‖P1ScoreFamily.noisyLinH Δ σ0sq n (S n ω) - V n ω‖) := by
  have hS : AsymptoticStats.BddP P (fun n ω => ‖S n ω‖) :=
    ((hSV.bddP.add hVW.bddP).add hW).of_abs_le fun n ω => by
      rw [abs_norm]
      refine le_trans ?_ (le_abs_self _)
      calc ‖S n ω‖ = ‖(S n ω - V n ω) + (V n ω - W n ω) + W n ω‖ := by congr 1; abel
        _ ≤ ‖S n ω - V n ω‖ + ‖V n ω - W n ω‖ + ‖W n ω‖ := norm_add₃_le
  have hL := convP_noisyLinH_53p Δ hσ hΔ hΔ0 hS
  refine (hL.add hSV).of_abs_le fun n ω => ?_
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  calc ‖P1ScoreFamily.noisyLinH Δ σ0sq n (S n ω) - V n ω‖ =
      ‖(P1ScoreFamily.noisyLinH Δ σ0sq n (S n ω) - S n ω) + (S n ω - V n ω)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _

/-- **The limit law transfers to the paper's coordinate** (Slutsky): if `ûₙ ⇒ N(0,Γ⁻¹)` along `φ` and
`noisyLinH ûₙ − ûₙ = o_P(1)`, then `noisyLinH ûₙ ⇒ N(0,Γ⁻¹)` along `φ`. -/
theorem lin_law_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ)
    {S : ∀ n, Ω n → Fin (q + 1) → ℝ} (hSm : ∀ n, Measurable (S n))
    (hL : AsymptoticStats.ConvP P (fun n ω => ‖P1ScoreFamily.noisyLinH Δ σ0sq n (S n ω) - S n ω‖))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (hlaw : TendstoInDistribution (fun k ω => WithLp.toLp 2 (S (φ k) ω)) atTop id (fun k => P (φ k))
      (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :
    TendstoInDistribution (fun k ω => WithLp.toLp 2 (P1ScoreFamily.noisyLinH Δ σ0sq (φ k) (S (φ k) ω))) atTop id
      (fun k => P (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  refine AsymptoticStats.tendstoInDistribution_of_convP_norm_sub hlaw
    (fun k => ((PiLp.continuous_toLp 2 _).measurable.comp
      ((continuous_noisyLinH_53p Δ σ0sq (φ k)).measurable.comp (hSm (φ k)))).aemeasurable) ?_
  have hLφ : AsymptoticStats.ConvP (fun k => P (φ k))
      (fun k ω => ‖P1ScoreFamily.noisyLinH Δ σ0sq (φ k) (S (φ k) ω) - S (φ k) ω‖) :=
    fun ε hε => (hL ε hε).comp hφ.tendsto_atTop
  refine (hLφ.const_mul (Real.sqrt ((q + 1 : ℕ) : ℝ))).of_abs_le fun k ω => ?_
  rw [abs_norm, abs_mul, abs_norm, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp
    (WithLp.toLp 2 (P1ScoreFamily.noisyLinH Δ σ0sq (φ k) (S (φ k) ω)) - WithLp.toLp 2 (S (φ k) ω))
  simpa using h

/-! ### Branches (ii), (iii): the working ML in the paper's coordinates -/

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

include hσ in
/-- The working natural norming of the noise coordinate tends to `0`. -/
lemma natΔ_last_tendsto_53p (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    Tendsto (fun n => (Δw) n (Fin.last q)) atTop (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set A := P2Atoms.triv (q + 1) r K
  set C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
  set M := C.toModel A
  have hinfoM : ∀ n, M.Info n 0 M.η0 = P.rawInfo K x σ0sq n := fun n =>
    P.noisy_info_eq K x σ0sq hσ _ (P.natΔ_pos K x σ0sq) A n
  obtain ⟨-, -, hee, -⟩ := P.noisy_nlnoise K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ A hD hxD hK
  have hee' : ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (4 * σ0sq ^ 2) ≤ P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hK.eventually_gt_atTop 0] with n hn hKn
    rw [hinfoM] at hn
    have hN : ((M.N n : ℕ) : ℝ) = ((K n : ℕ) : ℝ) := rfl
    rw [hN] at hn
    have hpos : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    rw [lt_div_iff₀ hpos] at hn
    have : ((K n : ℕ) : ℝ) / (4 * σ0sq ^ 2) = 1 / 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := by
      field_simp; ring
    linarith
  have hee_top : Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) atTop atTop :=
    tendsto_atTop_mono' atTop hee' (hK.atTop_div_const (by positivity))
  have hnat : ∀ᶠ n in atTop, P.natΔ K x σ0sq n (Fin.last q) =
      (Real.sqrt (P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)))⁻¹ :=
    (hee_top.eventually_gt_atTop 0).mono fun n h => by simp only [natΔ, h, ↓reduceIte]
  refine Tendsto.congr' (hnat.mono fun n h => h.symm) ?_
  exact (Real.tendsto_sqrt_atTop.comp hee_top).inv_tendsto_atTop

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), branch (ii), in the paper's coordinates**: the working ML (nuisance fixed at `η* ∈ H` or
maximised over `H`), with the noise variance in the paper's LINEAR coordinate `Δₙ⁻¹(σ̂_ε² − σ₀²)` (`noisyLinH`).
`Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⁻¹Zₙ → 0` in `P⋆`-probability, and `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` under `P⋆` along every subsequence
with the working `Γₙ → Γ`. Hypotheses of `semipar_noisy_ml_working_ii_52q`, nothing added. -/
theorem semipar_noisy_ml_working_lin_ii_53p (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set (P2Vec r))),
      ∀ Sw : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
      MaxSel (fun n u η (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.L n u η ω) (Pb X (PA).η0)
        (P.noisyLocSetS (Δw) σ0sq Θ Sσ) H₁ Sw →
      AsymptoticStats.ConvP (Pb X (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        ‖noisyLinH (Δw) σ0sq n (Sw n ω).1 - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) ∧
      ((∀ n, Measurable fun ω => (Sw n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Xw.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 (noisyLinH (Δw) σ0sq (φ k) (Sw (φ k) ω).1))
            atTop id (fun k => Pb (CA).covData.toExper (PA).η0 (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro X Xw H₁ hH₁ Sw hSw
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hML, hlaw⟩ := P.semipar_noisy_ml_working_ii_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hJ hHc hHv
    hη₀ hH hηs hΘ hΘU hSc hSpos hS0 hkl H₁ hH₁ Sw hSw
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet'
  have hEigA := (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (PA).η0_mem hjetA
  have hBA := bddP_inv_score_52l (CA).covData hEigA
  have hcen := P.working_centre_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet' hjetA
  have hΔ0 := P.natΔ_last_tendsto_53p K x σ0sq hσ hd hD hxD hK
  have hlin := convP_lin_of_expand_53p (Δw) hσ (fun n => P.natΔ_pos K x σ0sq n (Fin.last q)) hΔ0 hML hcen hBA
  refine ⟨hlin, fun hm φ Γ hφ hΓ => ?_⟩
  have hS : AsymptoticStats.BddP (Pb X (PA).η0) (fun n ω => ‖(Sw n ω).1‖) :=
    (((AsymptoticStats.ConvP.bddP hML).add (AsymptoticStats.ConvP.bddP hcen)).add hBA).of_abs_le fun n ω => by
      rw [abs_norm]
      refine le_trans ?_ (le_abs_self _)
      calc ‖(Sw n ω).1‖ = ‖((Sw n ω).1 - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω) +
            ((Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω - ((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ
              (CA).covData.toExper.Z n (PA).η0 ω) +
            ((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
  exact lin_law_53p (Δw) σ0sq hm (convP_noisyLinH_53p (Δw) hσ (fun n => P.natΔ_pos K x σ0sq n (Fin.last q)) hΔ0 hS)
    φ hφ Γ (hlaw hm φ Γ hφ hΓ)

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), branch (iii), in the paper's coordinates** (designs without large gaps,
`ass:nlnondeg` at the truth): the conclusion of `semipar_noisy_ml_working_lin_ii_53p`. Hypotheses of
`semipar_noisy_ml_working_iii_52q`, nothing added. -/
theorem semipar_noisy_ml_working_lin_iii_53p (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    let Xw := (Cw).covData.toExper
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set (P2Vec r))),
      ∀ Sw : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
      MaxSel (fun n u η (ω : EuclideanSpace ℝ (Fin (K n))) => Xw.L n u η ω) (Pb X (PA).η0)
        (P.noisyLocSetS (Δw) σ0sq Θ Sσ) H₁ Sw →
      AsymptoticStats.ConvP (Pb X (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        ‖noisyLinH (Δw) σ0sq n (Sw n ω).1 - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) ∧
      ((∀ n, Measurable fun ω => (Sw n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Xw.Γ (φ k) P.η0) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 (noisyLinH (Δw) σ0sq (φ k) (Sw (φ k) ω).1))
            atTop id (fun k => Pb (CA).covData.toExper (PA).η0 (φ k))
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro X Xw H₁ hH₁ Sw hSw
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hML, hlaw⟩ := P.semipar_noisy_ml_working_iii_52q K x σ0sq hσ A hs hU hd hγd hnd hD hQ hK hJ hHc hHv
    hη₀ hH hηs hΘ hΘU hSc hSpos hS0 hkl H₁ hH₁ Sw hSw
  have hjet' : P.JetInfoLower K x σ0sq := by
    obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
    obtain ⟨a, b, c, e, f⟩ := hnd
    exact P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  have hEigA := (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hQ.1 (PA).η0_mem hjetA
  have hBA := bddP_inv_score_52l (CA).covData hEigA
  have hcen := P.working_centre_52q K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjet' hjetA
  have hΔ0 := P.natΔ_last_tendsto_53p K x σ0sq hσ hd hD hQ.1 hK
  have hlin := convP_lin_of_expand_53p (Δw) hσ (fun n => P.natΔ_pos K x σ0sq n (Fin.last q)) hΔ0 hML hcen hBA
  refine ⟨hlin, fun hm φ Γ hφ hΓ => ?_⟩
  have hS : AsymptoticStats.BddP (Pb X (PA).η0) (fun n ω => ‖(Sw n ω).1‖) :=
    (((AsymptoticStats.ConvP.bddP hML).add (AsymptoticStats.ConvP.bddP hcen)).add hBA).of_abs_le fun n ω => by
      rw [abs_norm]
      refine le_trans ?_ (le_abs_self _)
      calc ‖(Sw n ω).1‖ = ‖((Sw n ω).1 - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω) +
            ((Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω - ((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ
              (CA).covData.toExper.Z n (PA).η0 ω) +
            ((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
  exact lin_law_53p (Δw) σ0sq hm (convP_noisyLinH_53p (Δw) hσ (fun n => P.natΔ_pos K x σ0sq n (Fin.last q)) hΔ0 hS)
    φ hφ Γ (hlaw hm φ Γ hφ hΓ)

end P1ScoreFamily

end

end MLEJets.Bridge
