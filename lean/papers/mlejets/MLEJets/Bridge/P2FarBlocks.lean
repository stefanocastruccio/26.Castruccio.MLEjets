import MLEJets.Bridge.ConcreteP2
import MLEJets.Bridge.FarUBlocks
import MLEJets.GridTaper.FarGridBlocksSeq
import MLEJets.Bridge.P2NlBetaC2

/-!
# The far bound `P2FarBound` of the concrete Part 2 Gaussian model from the block inputs of `cor:far`

`supp/tool_far.tex`, `cor:far` and its proof: the far bound is `P₀(sup_far Lₙ ≥ -κₙ/2) → 0` (density form
`farDensProb`, `FarBlocks.farDensProb_tendsto_of_blocks`). Here it is transported to the concrete Part 2 model
`D.toModel A` (`P2GaussCovData`, the measurement-error model included), whose `Lₙ` is the Gaussian log-likelihood
ratio of the `n`-th data vector, and turned into the form `P2FarBound` (every level `-K`, since `κₙ → ∞`).

* `P2GaussCovData.farCov`: the covariances of `D` as `CovData` (plain coordinates `Fin q → ℝ`).
* `p2FarBound_of_farDensProb`: `P2FarBound` from `farDensProb → 0` at `κₙ/2`, `κₙ → ∞` (as `p3FarBound_of_farDensProbN`).
* `p2FarBound_of_blocks`: `P2FarBound` from a `FarBlockData` at each `n` with the budget of `prop:far`, `κₙ → ∞` and
  `log 𝒩ₙ = o(κₙ)` (`farDensProb_tendsto_of_blocks`).
* `p2FarBound_of_blocks_rate` (and `_ev`, rates eventually): the same, with the budget, `κₙ → ∞` and `log 𝒩ₙ = o(κₙ)` derived from the rates of
  `cor:far`(c) (`cor_far_budget_c`): `dim = n = e^{2β₀L}`, `ρ = e^{dL}n^{-1}L^{-κ₃}`, `δ ≤ C'ρ log n`,
  `δ' ≤ C_δρ log n`, `2#𝒦 ≥ c_m e^{dL}L^{-(κ₁+2)d}`, `(ε+ε')² ≤ C_ε L^{-2-η}`, `log 𝒩 ≤ C_N log n`.
* `P2FarBlocksC` (named hypothesis: the block inputs of `cor:far`(c) at its rates) and `P2FarBlocksC.farBound`.

All general. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

variable {q r : ℕ}

namespace P2GaussCovData

variable (D : P2GaussCovData q r)

/-- The covariances of `D` as `CovData` (plain coordinates; the derivative field is not used). -/
def farCov : CovData D.N q (P2Vec r) where
  Sig n u η := D.Sig n (WithLp.toLp 2 u) η
  dSig _ _ _ := 0
  η₀ := D.η0
  Sig_pd n u η := D.Sig_pd n _ η
  dSig_symm _ _ _ := by simp

lemma farCov_Sig (n : ℕ) (u : Fin q → ℝ) (η : P2Vec r) : D.farCov.Sig n u η = D.Sig n (WithLp.toLp 2 u) η := rfl

lemma farCov_Sig_zero (n : ℕ) : D.farCov.Sig n 0 D.farCov.η₀ = D.Sig n 0 D.η0 := by
  show D.Sig n (WithLp.toLp 2 0) D.η0 = _
  rfl

end P2GaussCovData

/-- **The far bound of the concrete Part 2 model from the density form**: if every far point `(u,η)` is in `Aₙ` (plain
coordinates), `farDensProb D.farCov n Aₙ (κₙ/2) → 0` and `κₙ → ∞`, then `P2FarBound`. -/
theorem p2FarBound_of_farDensProb (D : P2GaussCovData q r) (A : P2Atoms q r D.N)
    {far : ℕ → Set (P2Vec q × P2Vec r)} {Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)}
    (hA : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ Af n) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hD : Tendsto (fun n => farDensProb D.farCov n (Af n) (κ n / 2)) atTop (𝓝 0)) :
    P2FarBound (D.toModel A) far := by
  intro K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hκ.eventually_ge_atTop (2 * K)] with n hn
  have hS₀ := D.Sig_pd n 0 D.η0
  have hlaw : ((D.toModel A).QM (D.toModel A).η0).map (fun ω : D.Ω => ω n) =
      (multivariateGaussian 0 (D.Sig n 0 D.η0)).map WithLp.ofLp :=
    (D.toModel A).Q_data n (D.toModel A).η0
  have hmeas : AEMeasurable (fun ω : D.Ω => ω n) ((D.toModel A).QM (D.toModel A).η0) :=
    (measurable_pi_apply n).aemeasurable
  rw [farDensProb, D.farCov_Sig_zero, withDensity_gaussDens hS₀, ← hlaw]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply hmeas _)
  rintro ω ⟨p, hp, hL⟩
  change ENNReal.ofReal (Real.exp (-(κ n / 2))) * ENNReal.ofReal (gaussDens (D.Sig n 0 D.η0) ((ω : D.Ω) n)) ≤
    ⨆ θ ∈ Af n, ENNReal.ofReal (gaussDens (D.farCov.Sig n θ.1 θ.2) ((ω : D.Ω) n))
  have h0 := mvGaussianPDFReal_pos hS₀ (WithLp.toLp 2 (ω n))
  have h1 := mvGaussianPDFReal_pos (D.Sig_pd n p.1 p.2) (WithLp.toLp 2 (ω n))
  have hle : Real.exp (-(κ n / 2)) * mvGaussianPDFReal (D.Sig n 0 D.η0) (WithLp.toLp 2 (ω n)) ≤
      mvGaussianPDFReal (D.Sig n p.1 p.2) (WithLp.toLp 2 (ω n)) := by
    have hL' : -(κ n / 2) ≤ (D.toModel A).L n p.1 p.2 ω := by linarith
    have := Real.exp_le_exp.2 hL'
    change Real.exp (-(κ n / 2)) ≤ Real.exp (Real.log (mvGaussianPDFReal (D.Sig n p.1 p.2) (WithLp.toLp 2 (ω n))) -
      Real.log (mvGaussianPDFReal (D.Sig n 0 D.η0) (WithLp.toLp 2 (ω n)))) at this
    rw [← Real.log_div h1.ne' h0.ne', Real.exp_log (div_pos h1 h0), le_div_iff₀ h0] at this
    exact this
  refine le_trans ?_ (le_iSup₂_of_le (WithLp.ofLp p.1, p.2) (hA n p hp) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [gaussDens_eq_mvGaussianPDFReal, D.farCov_Sig] using hle

open FarBlocks in
/-- **`P2FarBound` from the block inputs of `cor:far`** (a `FarBlockData` at each `n` over the far set `Afₙ`, the
budget of `prop:far`, `κₙ → ∞`, `log 𝒩ₙ = o(κₙ)`). -/
theorem p2FarBound_of_blocks {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ} (D : P2GaussCovData q r)
    (A : P2Atoms q r D.N) {far : ℕ → Set (P2Vec q × P2Vec r)} {Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)}
    (hA : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ Af n)
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × P2Vec r) ι κ' c₀ (D.farCov.Sig n 0 D.farCov.η₀)
      (fun θ => D.farCov.Sig n θ.1 θ.2) (Af n))
    (hbud : ∀ᶠ n in atTop, (B n).budget) (hκ : Tendsto (fun n => (B n).kap) atTop atTop)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0)) :
    P2FarBound (D.toModel A) far :=
  p2FarBound_of_farDensProb D A hA hκ (farDensProb_tendsto_of_blocks D.farCov B hbud hκ hlog)

open FarBlocks Real in
/-- **`P2FarBound` from the block inputs of `cor:far` with the rates of `cor:far`(c)** (measurement error,
`cor_far_budget_c`): the budget, `κₙ → ∞` and `log 𝒩ₙ = o(κₙ)` are derived from `dim = Nₙ = e^{2β₀Lₙ}`,
`δ ≤ C'ρ log Nₙ`, `δ' ≤ C_δρ log Nₙ` (`ρ = e^{dL}Nₙ^{-1}L^{-κ₃}`), `2#𝒦 ≥ c_m e^{dL}L^{-(κ₁+2)d}`,
`(ε+ε')² ≤ C_ε L^{-2-η}`, `log 𝒩 ≤ C_N log Nₙ`, with `d < 2β₀`, `κ₃ > (κ₁+2)d + 3`, `c₀ > 0`. -/
theorem p2FarBound_of_blocks_rate {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ} (hc₀ : 0 < c₀) (D : P2GaussCovData q r)
    (A : P2Atoms q r D.N) {far : ℕ → Set (P2Vec q × P2Vec r)} {Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)}
    (hA : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ Af n)
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × P2Vec r) ι κ' c₀ (D.farCov.Sig n 0 D.farCov.η₀)
      (fun θ => D.farCov.Sig n θ.1 θ.2) (Af n))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {d : ℕ} (hd : 1 ≤ d)
    {β₀ κ₁ κ₃ η cm C' Cδ Cε CN : ℝ} (hβ : (d : ℝ) < 2 * β₀) (hcm : 0 < cm) (hC' : 0 ≤ C')
    (hCδ : 0 ≤ Cδ) (hCε : 0 ≤ Cε) (hCN : 0 ≤ CN) (hη : 0 < η) (hκ₁ : 0 ≤ κ₁) (hκ₃ : (κ₁ + 2) * d + 3 < κ₃)
    (hBL : ∀ n, (B n).L = L n) (hN : ∀ n, (D.N n : ℝ) = exp (2 * β₀ * L n))
    (hm : ∀ n, cm * exp (d * L n) * L n ^ (-((κ₁ + 2) * d)) ≤ 2 * (B n).K.card)
    (hδ : ∀ n, (B n).δ ≤ C' * (exp (d * L n) / D.N n * L n ^ (-κ₃)) * Real.log (D.N n))
    (hδ' : ∀ n, (B n).δ' ≤ Cδ * (exp (d * L n) / D.N n * L n ^ (-κ₃)) * Real.log (D.N n))
    (hε : ∀ n, ((B n).ε + (B n).ε') ^ 2 ≤ Cε * L n ^ (-2 - η))
    (hcard : ∀ n, Real.log ((B n).s.card) ≤ CN * Real.log (D.N n)) :
    P2FarBound (D.toModel A) far := by
  set ρ : ℕ → ℝ := fun n => exp (d * L n) / D.N n * L n ^ (-κ₃)
  obtain ⟨hb, hκ, hlog⟩ := GaussianLean.cor_far_budget_c (L := L) (n := fun n => (D.N n : ℝ))
    (m := fun n => 2 * ((B n).K.card : ℝ)) (δ := fun n => C' * ρ n * Real.log (D.N n))
    (δ' := fun n => Cδ * ρ n * Real.log (D.N n)) (εb := fun n => (B n).ε + (B n).ε')
    (N := fun n => ((B n).s.card : ℝ)) (ρ := ρ) hL hd hβ hcm hC' hCδ hCε hCN (cA := cA) (CA := CA) cA_pos (by norm_num [CA]) hc₀ hη hκ₁
    hκ₃ hN (fun _ => rfl) hm (fun _ => rfl) (fun _ => rfl) hε
    (fun n => Real.log_nonneg (by exact_mod_cast (B n).hs.card_pos)) hcard
  have hkap : ∀ n, (B n).kap = cA * c₀ * (2 * ((B n).K.card : ℝ)) / L n ^ 2 := fun n => by
    simp only [FarBlockData.kap, hBL]
  have hκ' : Tendsto (fun n => (B n).kap) atTop atTop := by simpa only [hkap] using hκ
  refine p2FarBound_of_blocks D A hA B ?_ hκ' (by simpa only [hkap] using hlog)
  filter_upwards [hb] with n hn'
  unfold FarBlockData.budget
  rw [hkap]
  have hK : 0 ≤ 2 * ((B n).K.card : ℝ) := by positivity
  have h1 : (D.N n : ℝ) * (B n).δ ≤ D.N n * (C' * ρ n * Real.log (D.N n)) :=
    mul_le_mul_of_nonneg_left (hδ n) (by positivity)
  have h2 : cA * (2 * ((B n).K.card : ℝ)) * (B n).δ' ≤ cA * (2 * ((B n).K.card : ℝ)) *
      (Cδ * ρ n * Real.log (D.N n)) := mul_le_mul_of_nonneg_left (hδ' n) (mul_nonneg cA_pos.le hK)
  have h3 : CA * (2 * ((B n).K.card : ℝ)) * ((B n).ε + (B n).ε') ^ 2 ≤
      CA * (2 * ((B n).K.card : ℝ)) * ((B n).ε + (B n).ε') ^ 2 := le_rfl
  linarith

open FarBlocks Real in
/-- **`p2FarBound_of_blocks_rate` with the rates required only eventually** (e.g. `Nₙ = e^{2β₀Lₙ}` with
`Lₙ = log Nₙ/(2β₀)` holds once `Nₙ ≥ 1`). Proof: `cor_far_budget_c` along the shifted sequence `n + n₀`. -/
theorem p2FarBound_of_blocks_rate_ev {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ} (hc₀ : 0 < c₀)
    (D : P2GaussCovData q r) (A : P2Atoms q r D.N) {far : ℕ → Set (P2Vec q × P2Vec r)}
    {Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)} (hA : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ Af n)
    (B : ∀ n, FarBlockData ((Fin q → ℝ) × P2Vec r) ι κ' c₀ (D.farCov.Sig n 0 D.farCov.η₀)
      (fun θ => D.farCov.Sig n θ.1 θ.2) (Af n))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {d : ℕ} (hd : 1 ≤ d)
    {β₀ κ₁ κ₃ η cm C' Cδ Cε CN : ℝ} (hβ : (d : ℝ) < 2 * β₀) (hcm : 0 < cm) (hC' : 0 ≤ C')
    (hCδ : 0 ≤ Cδ) (hCε : 0 ≤ Cε) (hCN : 0 ≤ CN) (hη : 0 < η) (hκ₁ : 0 ≤ κ₁) (hκ₃ : (κ₁ + 2) * d + 3 < κ₃)
    (hev : ∀ᶠ n in atTop, (B n).L = L n ∧ (D.N n : ℝ) = exp (2 * β₀ * L n) ∧
      cm * exp (d * L n) * L n ^ (-((κ₁ + 2) * d)) ≤ 2 * (B n).K.card ∧
      (B n).δ ≤ C' * (exp (d * L n) / D.N n * L n ^ (-κ₃)) * Real.log (D.N n) ∧
      (B n).δ' ≤ Cδ * (exp (d * L n) / D.N n * L n ^ (-κ₃)) * Real.log (D.N n) ∧
      ((B n).ε + (B n).ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
      Real.log ((B n).s.card) ≤ CN * Real.log (D.N n)) :
    P2FarBound (D.toModel A) far := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have H : ∀ k, _ := fun k => hn₀ (k + n₀) (Nat.le_add_left _ _)
  set ρ : ℕ → ℝ := fun k => exp (d * L (k + n₀)) / D.N (k + n₀) * L (k + n₀) ^ (-κ₃)
  obtain ⟨hb, hκ, hlog⟩ := GaussianLean.cor_far_budget_c (L := fun k => L (k + n₀))
    (n := fun k => (D.N (k + n₀) : ℝ))
    (m := fun k => 2 * ((B (k + n₀)).K.card : ℝ)) (δ := fun k => C' * ρ k * Real.log (D.N (k + n₀)))
    (δ' := fun k => Cδ * ρ k * Real.log (D.N (k + n₀))) (εb := fun k => (B (k + n₀)).ε + (B (k + n₀)).ε')
    (N := fun k => ((B (k + n₀)).s.card : ℝ)) (ρ := ρ) ((tendsto_add_atTop_iff_nat n₀).2 hL) hd hβ hcm hC' hCδ
    hCε hCN (cA := cA) (CA := CA) cA_pos (by norm_num [CA]) hc₀ hη hκ₁ hκ₃ (fun k => (H k).2.1) (fun _ => rfl)
    (fun k => (H k).2.2.1) (fun _ => rfl) (fun _ => rfl) (fun k => (H k).2.2.2.2.2.1)
    (fun k => Real.log_nonneg (by exact_mod_cast (B (k + n₀)).hs.card_pos)) (fun k => (H k).2.2.2.2.2.2)
  have hkap : ∀ k, (B (k + n₀)).kap = cA * c₀ * (2 * ((B (k + n₀)).K.card : ℝ)) / L (k + n₀) ^ 2 := fun k => by
    simp only [FarBlockData.kap, (H k).1]
  have hκ' : Tendsto (fun n => (B n).kap) atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := fun n => (B n).kap) n₀).1 (by simpa only [hkap] using hκ)
  have hlog' : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun n => Real.log ((B n).s.card) / (B n).kap) n₀).1
      (by simpa only [hkap] using hlog)
  refine p2FarBound_of_blocks D A hA B ?_ hκ' hlog'
  have hb' := (tendsto_sub_atTop_nat n₀).eventually hb
  filter_upwards [hb', eventually_ge_atTop n₀] with n hn' hn1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + n₀ := ⟨n - n₀, (Nat.sub_add_cancel hn1).symm⟩
  rw [Nat.add_sub_cancel] at hn'
  unfold FarBlockData.budget
  rw [hkap]
  have hK : 0 ≤ 2 * ((B (k + n₀)).K.card : ℝ) := by positivity
  have h1 : (D.N (k + n₀) : ℝ) * (B (k + n₀)).δ ≤ D.N (k + n₀) * (C' * ρ k * Real.log (D.N (k + n₀))) :=
    mul_le_mul_of_nonneg_left (H k).2.2.2.1 (by positivity)
  have h2 : cA * (2 * ((B (k + n₀)).K.card : ℝ)) * (B (k + n₀)).δ' ≤ cA * (2 * ((B (k + n₀)).K.card : ℝ)) *
      (Cδ * ρ k * Real.log (D.N (k + n₀))) :=
    mul_le_mul_of_nonneg_left (H k).2.2.2.2.1 (mul_nonneg cA_pos.le hK)
  linarith

/-- **The block inputs of `cor:far`(c)** for the far region `far` of the concrete Part 2 model `D` (as a named
hypothesis): a cover of the far region by cubes with brackets (FR1, `lem:nlbrackets`), the two blocks of the statistic
(FR2, `lem:nlsparse`(a)), the separation (FR3, `lem:far-lattice` + `eq:far-bandK`), all packed in a `FarBlockData` at
each `n`, at the rates of `cor:far`(c): `δ ≤ C'ρ log Nₙ`, `δ' ≤ C_δρ log Nₙ` (`ρ = e^{dL}Nₙ^{-1}L^{-κ₃}`),
`2#𝒦 ≥ c_m e^{dL}L^{-(κ₁+2)d}`, `(ε+ε')² ≤ C_ε L^{-2-η}`, `log 𝒩 ≤ C_N log Nₙ`, `κ₃ > (κ₁+2)d + 3`, eventually. -/
def P2FarBlocksC (D : P2GaussCovData q r) (far : ℕ → Set (P2Vec q × P2Vec r)) (ι κ' : Type) [DecidableEq κ']
    (L : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ (c₀ : ℝ) (Af : ℕ → Set ((Fin q → ℝ) × P2Vec r))
    (B : ∀ n, FarBlocks.FarBlockData ((Fin q → ℝ) × P2Vec r) ι κ' c₀ (D.farCov.Sig n 0 D.farCov.η₀)
      (fun θ => D.farCov.Sig n θ.1 θ.2) (Af n))
    (κ₁ κ₃ η cm C' Cδ Cε CN : ℝ), 0 < c₀ ∧ 0 < cm ∧ 0 ≤ C' ∧ 0 ≤ Cδ ∧ 0 ≤ Cε ∧ 0 ≤ CN ∧ 0 < η ∧ 0 ≤ κ₁ ∧
    (κ₁ + 2) * d + 3 < κ₃ ∧ (∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ Af n) ∧
    ∀ᶠ n in atTop, (B n).L = L n ∧
      cm * Real.exp (d * L n) * L n ^ (-((κ₁ + 2) * d)) ≤ 2 * (B n).K.card ∧
      (B n).δ ≤ C' * (Real.exp (d * L n) / D.N n * L n ^ (-κ₃)) * Real.log (D.N n) ∧
      (B n).δ' ≤ Cδ * (Real.exp (d * L n) / D.N n * L n ^ (-κ₃)) * Real.log (D.N n) ∧
      ((B n).ε + (B n).ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
      Real.log ((B n).s.card) ≤ CN * Real.log (D.N n)

/-- **`cor:far`(c) on the concrete Part 2 model**: the block inputs `P2FarBlocksC`, `Lₙ → ∞`, `d ≥ 1`, `d < 2β₀` and
`Nₙ = e^{2β₀Lₙ}` eventually give `P2FarBound`. -/
theorem P2FarBlocksC.farBound {D : P2GaussCovData q r} {far : ℕ → Set (P2Vec q × P2Vec r)} {ι κ' : Type}
    [DecidableEq κ'] {L : ℕ → ℝ} {d : ℕ} (h : P2FarBlocksC D far ι κ' L d) (A : P2Atoms q r D.N)
    (hL : Tendsto L atTop atTop) (hd : 1 ≤ d) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    (hN : ∀ᶠ n in atTop, (D.N n : ℝ) = Real.exp (2 * β₀ * L n)) :
    P2FarBound (D.toModel A) far := by
  obtain ⟨c₀, Af, B, κ₁, κ₃, η, cm, C', Cδ, Cε, CN, hc₀, hcm, hC', hCδ, hCε, hCN, hη, hκ₁, hκ₃, hA, hev⟩ := h
  refine p2FarBound_of_blocks_rate_ev hc₀ D A hA B hL hd hβ hcm hC' hCδ hCε hCN hη hκ₁ hκ₃ ?_
  filter_upwards [hev, hN] with n h1 h2
  exact ⟨h1.1, h2, h1.2⟩

end MLEJets.Bridge
