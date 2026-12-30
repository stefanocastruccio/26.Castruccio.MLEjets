import MLEJets.Bridge.NlBetaNoisyID1Gen_53c
import MLEJets.Bridge.NlBetaNoisyCAFinal_52u
import MLEJets.Bridge.P1CorVerifyDPaper

/-!
# (ID1) in remainder form for the general noisy family, from truncated-symbol data

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b)–(c), *(K) on `Uₙ`* (truncation `r^≤_p`, (ID1) with
`ass:nlbeta`(iv) at `K = K'`); `supp/tool_kl.tex`, `prop:kl-ID`(a)–(c).

* `bSqP_zero_le_53c`: `b₀(K) = |{1 ≤ |ω| ≤ K}| ≤ V_dK^d`.
* `NlBetaAss_52m.slowVar_f0_53c`: `ass:tr-density`(ii) for `f₀` from the gradient bound `gradω` of the package.
* `truncRem_53c`: the truncation remainder `tr(G⁻¹YG⁻¹Y)`, `Y = Σₙ(u) − Σₙ(0) − specCov(x, Sf₀) − (σ_ε²(u)−σ₀²)·1`.
* **`nlbeta_field_rem_of_quSymEnv_53c`**: the field bound (ID1) in the remainder form used by
  `nlbeta_c_eta0_paper_A_52u`, `c₁Σₐuₐ² − C₁ − εₙKₙ(σ_ε²(u) − σ₀²)² ≤ tr(Eₙ(u)²)` with `εₙ → 0`, from
  `id1_noisy_of_quSymEnv_53c` with the noise envelope `θₙ = (b₀(K'ₙ)/Kₙ)^{1/4} + 1/(n+1)`, given
  - Construction 2 data (a filling sub-design with `hₙ → 0`, `K'ₙ ≤ hₙ^{-(1-a)}`, `hₙ^d(1+K'ₙ)^{2β₀} ≤ C`,
    `b₀(K'ₙ)/Kₙ → 0`),
  - eventually on `Uₙ`: a symbol `Sₙ(u)` with `QuSymEnv` at `(ρₙ, K'ₙ)`, the identification bound
    `c_UΣₐuₐ² − C_U ≤ Iₙ(u)` and a bounded truncation remainder.
* **`nlbeta_c_eta0_paper_B_53c`**: `nlbeta_c_eta0_paper_A_52u` with the input (ID1) replaced by these
  symbol-level data (and `SlowVar f₀` derived).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open AsymptoticStats (UnifQuadApproxOn)
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `b₀(K) = ∫_{1≤|ω|≤K}1 ≤ |B₁|K^d`. -/
lemma bSqP_zero_le_53c {K : ℝ} (hK : 0 ≤ K) :
    bSqP d 0 K ≤ (volume (ball (0 : E) 1)).toReal * K ^ d := by
  have h1 : bSqP d 0 K = ∫ ω in (closedAnnulus 1 K : Set E), (1 : ℝ) := by
    unfold bSqP
    refine setIntegral_congr_fun (closedAnnulus_measurableSet _ _) fun ω _ => ?_
    simp only [wP_zero_53c, one_pow]
  have hsub : (closedAnnulus 1 K : Set E) ⊆ closedBall (0 : E) K := fun ω hω => by
    simp only [mem_closedBall, dist_zero_right]
    exact hω.2
  have hfin : volume (closedBall (0 : E) K) < ⊤ := measure_closedBall_lt_top
  rw [h1, setIntegral_const, smul_eq_mul, mul_one]
  have hle : (volume.real (closedAnnulus 1 K : Set E)) ≤ (volume (closedBall (0 : E) K)).toReal :=
    ENNReal.toReal_mono hfin.ne (measure_mono hsub)
  refine hle.trans (le_of_eq ?_)
  rw [Measure.addHaar_closedBall _ _ hK, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hK _)]
  ring

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`ass:tr-density`(ii) for `f₀`** from the gradient bound `|∇_ωlog f| ≤ C(1+|ω|)⁻¹` of the package. -/
theorem NlBetaAss_52m.slowVar_f0_53c {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ}
    {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : GaussianLean.Taper.SlowVar P.f0 := by
  have hH' : P.η0 ∈ H' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.mem
  have hg := fun ω => h.gradω P.ϑ0 h.ϑ0_mem_52m P.η0 hH' ω
  choose G hG using hg
  exact MLEJets.Bridge.slowVar_of_gradLog (ℓ0 := P.ℓ P.ϑ0 P.η0) G h.C_nonneg_52m (fun ω _ => (hG ω).1)
    (fun ω _ => by
      rw [MLEJets.Bridge.wP_one_eq, one_div]
      exact (hG ω).2)

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The truncation remainder** `tr(G⁻¹YG⁻¹Y)`, `Y = Σₙ(u) − Σₙ(0) − specCov(x, Sf₀) − (σ_ε²(u) − σ₀²)·1`. -/
def truncRem_53c (n : ℕ) (u : P2Vec (q + 1)) (S : E → ℝ) : ℝ :=
  (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 -
      (specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => S ω * P.f0 ω) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • 1)) *
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 -
      (specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => S ω * P.f0 ω) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • 1))).trace

/-- The noise envelope scale `θₙ = (b₀(K'ₙ)/Kₙ)^{1/4} + 1/(n+1)` and the rate `εₙ = C₂·(b₀(K'ₙ)/Kₙ)/θₙ²`. -/
lemma theta_rate_53c {rr : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ rr n) (hr : Tendsto rr atTop (𝓝 0)) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) :
    let θ : ℕ → ℝ := fun n => Real.sqrt (Real.sqrt (rr n)) + 1 / ((n : ℝ) + 1)
    Tendsto θ atTop (𝓝 0) ∧ (∀ n, 0 < θ n) ∧ Tendsto (fun n => C₂ * rr n / θ n ^ 2) atTop (𝓝 0) ∧
      (∀ n, 0 ≤ C₂ * rr n / θ n ^ 2) := by
  intro θ
  have hθ0 : ∀ n, 0 < θ n := fun n => by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have := Real.sqrt_nonneg (Real.sqrt (rr n))
    simp only [θ]; linarith
  have hs : Tendsto (fun n => Real.sqrt (rr n)) atTop (𝓝 0) := by
    simpa using hr.sqrt
  refine ⟨?_, hθ0, ?_, fun n => by have := hr0 n; have := hθ0 n; positivity⟩
  · have h1 : Tendsto (fun n => Real.sqrt (Real.sqrt (rr n))) atTop (𝓝 0) := by simpa using hs.sqrt
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  · have hup : ∀ n, C₂ * rr n / θ n ^ 2 ≤ C₂ * Real.sqrt (rr n) := fun n => by
      have hθ := hθ0 n
      have hsq : Real.sqrt (rr n) ≤ θ n ^ 2 := by
        have h4 : Real.sqrt (rr n) = Real.sqrt (Real.sqrt (rr n)) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
        have : Real.sqrt (Real.sqrt (rr n)) ≤ θ n := by
          simp only [θ]; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        rw [h4]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
      have hr' : rr n = Real.sqrt (rr n) * Real.sqrt (rr n) := (Real.mul_self_sqrt (hr0 n)).symm
      rw [div_le_iff₀ (by positivity)]
      calc C₂ * rr n = C₂ * Real.sqrt (rr n) * Real.sqrt (rr n) := by rw [mul_assoc, ← hr']
        _ ≤ C₂ * Real.sqrt (rr n) * θ n ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hC₂ (Real.sqrt_nonneg _))
    have hlo : ∀ n, 0 ≤ C₂ * rr n / θ n ^ 2 := fun n => by have := hr0 n; have := hθ0 n; positivity
    have hup' : Tendsto (fun n => C₂ * Real.sqrt (rr n)) atTop (𝓝 0) := by simpa using hs.const_mul C₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup' hlo hup

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **(ID1) in remainder form for the general noisy family from truncated-symbol data** (see the module
docstring). -/
theorem nlbeta_field_rem_of_quSymEnv_53c
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (w : Fin q → E → ℝ) (κr Csr : ℝ)
    (hd : 1 ≤ d) (hii : SlowVar P.f0) (hKT : Tendsto K atTop atTop)
    {D : Set E} (hDi : (interior D).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (hKK : Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0))
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    {p : ℕ} (γ : Fin p → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {C₀ A C0' Cs' cB CB : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hC0' : 0 < C0') (hCs' : 1 ≤ Cs') (hcB : 0 < cB)
    (U : ℕ → Set (P2Vec (q + 1))) (S : ℕ → P2Vec (q + 1) → E → ℝ) (I : ℕ → P2Vec (q + 1) → ℝ)
    (hS : ∀ᶠ n in atTop, ∀ u ∈ U n, QuSymEnv P.f0 γ C₀ A C0' Cs' cB CB (ρ n) (Kp n) (S n u) (I n u))
    {cU CU CT : ℝ} (hcU : 0 < cU)
    (hI : ∀ᶠ n in atTop, ∀ u ∈ U n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤ I n u)
    (hY : ∀ᶠ n in atTop, ∀ u ∈ U n, P.truncRem_53c L K xd Δ hΔ σ0sq hσ n u (S n u) ≤ CT) :
    ∃ c₁ C₁ : ℝ, ∃ ε : ℕ → ℝ, 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ᶠ n in atTop, ∀ u ∈ U n,
        c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
            ε n * ((K n : ℝ) * ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) ^ 2) ≤
          ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κr Csr).E n u.ofLp *
            (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κr Csr).E n u.ofLp).trace := by
  set rr : ℕ → ℝ := fun n => bSqP d 0 (Kp n) / (K n : ℝ) with hrr
  have hr0 : ∀ n, 0 ≤ rr n := fun n => div_nonneg (bSqP_nonneg_53c _ _) (Nat.cast_nonneg _)
  obtain ⟨hθ, hθ0, hε1, hε10⟩ := theta_rate_53c hr0 hKK (C₂ := 1) zero_le_one
  set θ : ℕ → ℝ := fun n => Real.sqrt (Real.sqrt (rr n)) + 1 / ((n : ℝ) + 1) with hθdef
  obtain ⟨c₁, C₁, C₂, hc₁, hC₂, Hn⟩ := P.id1_noisy_of_quSymEnv_53c L K xd Δ hΔ σ0sq hσ hd hii hDi m hmd hβm h
    hh hh0 hfill Kp hKp hKpT hKpN ρ hρT hρK θ hθ hθ0 γ hγ hC₀ hA hC0' hCs' hcB U S I hS
  refine ⟨c₁ * cU, c₁ * CU + C₁ + CT, fun n => C₂ * (1 * rr n / θ n ^ 2), by positivity, ?_,
    fun n => mul_nonneg hC₂ (hε10 n), ?_⟩
  · simpa using hε1.const_mul C₂
  filter_upwards [Hn, hI, hY, hKT.eventually_gt_atTop 0] with n hn hIn hYn hKn u hu
  have h1 := hn u hu
  have h2 := hIn u hu
  have h3 : P.truncRem_53c L K xd Δ hΔ σ0sq hσ n u (S n u) ≤ CT := hYn u hu
  unfold truncRem_53c at h3
  rw [P.repG_trE_eq_52u D2ℓ w L K xd Δ hΔ σ0sq hσ κr Csr n u]
  set t := (P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq
  have hK0 : (0 : ℝ) < K n := by exact_mod_cast hKn
  have hθn := hθ0 n
  have he : C₂ * ((|t| / θ n) ^ 2 * bSqP d 0 (Kp n)) = C₂ * (1 * rr n / θ n ^ 2) * ((K n : ℝ) * t ^ 2) := by
    simp only [rr]
    rw [div_pow, sq_abs]
    field_simp
  have hcI : c₁ * (cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU) ≤ c₁ * I n u :=
    mul_le_mul_of_nonneg_left h2 hc₁.le
  rw [he] at h1
  nlinarith

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family, with (ID1) reduced to truncated-symbol data**:
`nlbeta_c_eta0_paper_A_52u` with its input (ID1) (the field bound in remainder form) replaced by the data of
`nlbeta_field_rem_of_quSymEnv_53c` on the near set `P2near(raw Θ × S)`: Construction 2 data (a sub-design filling
`D₂` at `hₙ → 0`, `K'ₙ`, `ρₙ`), and eventually on the near set a symbol with `QuSymEnv` at `(ρₙ, K'ₙ)`, the
identification bound `c_UΣₐuₐ² − C_U ≤ Iₙ(u)` and a bounded truncation remainder. `SlowVar f₀` is derived from
the package. -/
theorem nlbeta_c_eta0_paper_B_53c
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    -- Construction 2 data
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    ∀ (hf : ℕ → ℝ), (∀ n, 0 < hf n) → Tendsto hf atTop (𝓝 0) →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ hf n) →
    ∀ (Kp : ℕ → ℝ), (∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - closeExp d m))) → Tendsto Kp atTop atTop →
    ∀ {CK : ℝ}, (∀ᶠ n in atTop, hf n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK) →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncated-symbol data on the near set
    ∀ {p : ℕ} (γS : Fin p → ℝ), (∀ b, 0 ≤ γS b ∧ 2 * γS b ≤ d) →
    ∀ {C₀ Ae C0' Cs' cB CB : ℝ}, 0 ≤ C₀ → 0 ≤ Ae → 0 < C0' → 1 ≤ Cs' → 0 < cB →
    ∀ (Sy : ℕ → P2Vec (q + 1) → E → ℝ) (I : ℕ → P2Vec (q + 1) → ℝ),
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      QuSymEnv P.f0 γS C₀ Ae C0' Cs' cB CB (ρ n) (Kp n) (Sy n u) (I n u)) →
    ∀ {cU CU CT : ℝ}, 0 < cU →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤ I n u) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      P.truncRem_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u (Sy n u) ≤ CT) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_A_52u D2ℓ L K xd σ0sq hσ h hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK p γS hγS C₀ Ae C0' Cs' cB CB hC₀ hAe hC0' hCs' hcB Sy I hSy cU CU CT hcU hI hY
    hfar hb hdes
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := P.nlbeta_field_rem_of_quSymEnv_53c L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ D2ℓ (fun j => GaussianLean.R1.wP (γ j)) κ Cs hd
    (NlBetaAss_52m.slowVar_f0_53c P h) hK hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN hKK ρ hρT hρK γS
    hγS hC₀ hAe hC0' hCs' hcB _ Sy I hSy hcU hI hY
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hc₁ hε hε0 hfield hfar hb hdes

end NlBetaFamily

end MLEJets.NlBeta
