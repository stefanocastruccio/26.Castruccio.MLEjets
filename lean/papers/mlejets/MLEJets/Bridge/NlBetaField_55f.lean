import MLEJets.Bridge.NlBetaFieldJ_53m
import MLEJets.Bridge.Id1Closure_55f

/-!
# the (ID1) field bound of `prop:nlbeta`(c) from (ID1) at `K' = N_n`

The chain `NlBetaField{B..J}_53m` with the design entering only through `Id1At_55f`, so that it serves both design
classes of `prop:nlbeta` (`prop:nlorders` and `ass:nlregular`). Generated from the 53m files (`w55f/gen4.py`).

* **`nlbeta_field_J_55f`**: the field bound on the near set, from `Id1At_55f … (N_n)`.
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
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
/-- **(ID1) in remainder form for the general noisy family from truncated-symbol data** (see the module
docstring). -/
theorem nlbeta_field_rem_55f
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (w : Fin q → E → ℝ) (κr Csr : ℝ)
    (hKT : Tendsto K atTop atTop)
    
    (Kp : ℕ → ℝ) (hId : P.Id1At_55f L K xd σ0sq hσ Kp)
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
  obtain ⟨c₁, C₁, C₂, hc₁, hC₂, Hn⟩ := hId Δ hΔ ρ hρT hρK θ hθ hθ0 γ hγ hC₀ hA hC0' hCs' hcB U S I hS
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

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open AsymptoticStats (UnifQuadApproxOn)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage B (`nlbeta_c_eta0_paper_B_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_B_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K'`
    ∀ (Kp : ℕ → ℝ), P.Id1At_55f L K xd σ0sq hσ Kp → Tendsto Kp atTop atTop →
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
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  refine ⟨0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Kp hId hKpT hKK ρ hρT hρK p γS hγS C₀ Ae C0' Cs' cB CB hC₀ hAe hC0' hCs' hcB Sy I hSy cU CU CT hcU hI hY
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := P.nlbeta_field_rem_55f L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ D2ℓ (fun j => GaussianLean.R1.wP (γ j)) κ Cs hK Kp hId hKK ρ hρT hρK γS
    hγS hC₀ hAe hC0' hCs' hcB _ Sy I hSy hcU hI hY
  exact ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage C (`nlbeta_c_eta0_paper_C_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_C_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K'`
    ∀ (Kp : ℕ → ℝ), P.Id1At_55f L K xd σ0sq hσ Kp → Tendsto Kp atTop atTop →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- the band bound (`ass:nlbeta`(iv) at `K'`), the identification bound, the truncation remainder
    ∀ {cB CB : ℝ}, 0 < cB →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      cB * ((P.cKT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) (Kp n) ^ 2 + P.dlt L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) P.iβ ^ 2) * Kp n ^ d +
        ∑ b, P.BvT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) b ^ 2 * bSqP d (P.γT γ b) (Kp n)) ≤
        (∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) + CB) →
    ∀ {cU CU CT : ℝ}, 0 < cU →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤
      ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      P.truncRem_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u (P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u) ≤ CT) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_B_55f L K xd σ0sq hσ D2ℓ h hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Kp hId hKpT hKK ρ hρT hρK Atr Bb hbA hKA cB CB hcB hband cU CU CT hcU hI hY
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hG := NlBetaAss_52m.quNearG_53c P h hF3
  have hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d := fun b => ⟨h.γ_nonneg b, by linarith [h.γ_le b]⟩
  have hCF : 0 ≤ C + Real.log 2 := hN.CF_nonneg
  have hCG := hG.nonneg
  set Bm : ℝ := (1 + (C + Real.log 2)) * R + BH + 2 * Bb
  set M0 : ℝ := 4 * (Real.exp Bm * ((C + Real.log 2) + 2)) +
    Real.exp Bm * ((CG + 2) * (2 + ∑ j, (2 : ℝ) ^ (γ j + 1)) * 2 ^ ((d : ℝ) / 2 + 1) + 4)
  have hM0 : 0 < M0 := by
    have : 0 < 4 * (Real.exp Bm * ((C + Real.log 2) + 2)) := by positivity
    have : 0 ≤ Real.exp Bm * ((CG + 2) * (2 + ∑ j, (2 : ℝ) ^ (γ j + 1)) * 2 ^ ((d : ℝ) / 2 + 1) + 4) := by
      positivity
    linarith
  have hCs1 : (1 : ℝ) ≤ 2 ^ ((d : ℝ) / 2 + 1) := Real.one_le_rpow (by norm_num) (by positivity)
  have hSy : ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
          (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      QuSymEnv P.f0 (P.γT γ) M0 M0 (M0 / (Real.exp Bm * ((C + Real.log 2) + 1))) ((2 : ℝ) ^ ((d : ℝ) / 2 + 1))
        cB CB (ρ n) (Kp n) (P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u)
        (∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) := by
    filter_upwards [hband, hbA, hKA, hKpT.eventually_ge_atTop 1, hρT.eventually_ge_atTop 2] with n hbn hbAn hKAn
      hK1 hρ2 u hu
    exact P.noisy_quSymEnv_53c L K xd hd (P.natΔ L K xd σ0sq) γ hγ hN hG (fun n => 2 / L n) Atr
      (P.nearSym_calU_53c L K xd D2ℓ σ0sq hσ h.sub γ κ Cs A0 wN Cn hu) hbAn hK1 hKAn hρ2 (hbn u hu)
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Kp hId hKpT
    hKK ρ hρT hρK (P.γT γ) (P.γT_bounds γ hγ) hM0.le hM0.le (div_pos hM0 (by positivity)) hCs1 hcB
    _ _ hSy hcU hI hY

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wQ" => GaussianLean.R1.wP
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage D (`nlbeta_c_eta0_paper_D_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_D_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K'`
    ∀ (Kp : ℕ → ℝ), P.Id1At_55f L K xd σ0sq hσ Kp → Tendsto Kp atTop atTop →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- `ass:nlbeta`(iv) at `K'`: the window `|β − β₀| ≤ C₀/log K'` and a slowly growing excision radius `ρ`
    ∀ {C0 : ℝ}, (∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) →
    ∀ {cU CU CT : ℝ}, 0 < cU →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤
      ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      P.truncRem_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u (P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u) ≤ CT) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_C_55f L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Kp hId hKpT hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cU CU CT hcU hI hY
  have hKA' : ∀ᶠ n in atTop, Kp n ≤ Atr n := by
    filter_upwards [hKA, hKpT.eventually_ge_atTop 0] with n h1 h2
    linarith
  obtain ⟨cB, CB, hcB, hband⟩ := P.band_of_nearID_53c L K xd hd D2ℓ σ0sq hσ h (S := S) κ Cs A0 wN Cn Kp ρ Atr
    hKpT (hρT.eventually_ge_atTop 0) hρK hKA' hbA hC0 hρ1 hρ2
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Kp hId hKpT
    hKK ρ hρT hρK Atr hbA hKA hcB hband hcU hI hY

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage E (`nlbeta_c_eta0_paper_E_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_E_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K'`
    ∀ (Kp : ℕ → ℝ), P.Id1At_55f L K xd σ0sq hσ Kp → Tendsto Kp atTop atTop →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- `ass:nlbeta`(iv) at `K'`: the window `|β − β₀| ≤ C₀/log K'` and a slowly growing excision radius `ρ`
    ∀ {C0 : ℝ}, (∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) →
    ∀ {cU CU CT : ℝ}, 0 < cU →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤
      ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      (Integrable fun ω => P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω * P.f0 ω) ∧
      (Integrable fun ω => (P.fieldSymb_52u L (P.natΔ L K xd σ0sq) n u ω - P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω) ^ 2 * P.f0 ω) ∧
      ∫ ω, (P.fieldSymb_52u L (P.natΔ L K xd σ0sq) n u ω - P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω) ^ 2 * gramDensEps volume (xd n) P.f0 σ0sq ω ≤ CT) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_D_55f L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Kp hId hKpT hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cU CU CT hcU hI hY
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Kp hId hKpT
    hKK ρ hρT hρK Atr hbA hKA hC0 hρ1 hρ2 (CT := CT) hcU hI ?_
  filter_upwards [hY] with n hn u hu
  obtain ⟨h1, h2, h3⟩ := hn u hu
  exact (P.truncRem_le_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u _
    (P.measurable_rTr _ _ _ _ _ _ _ _) h1 h2).trans h3

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage F (`nlbeta_c_eta0_paper_F_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_F_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K'`
    ∀ (Kp : ℕ → ℝ), P.Id1At_55f L K xd σ0sq hσ Kp → Tendsto Kp atTop atTop →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- `ass:nlbeta`(iv) at `K'`: the window `|β − β₀| ≤ C₀/log K'` and a slowly growing excision radius `ρ`
    ∀ {C0 : ℝ}, (∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) →
    -- `K'ₙ ≍ N_n` and the norming condition of the power coordinates
    ∀ {cK CKp : ℝ}, 0 < cK →
    (∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n ∧ Kp n ≤ CKp * noiseFreq P.β0 (K n)) →
    ∀ {cb : ℝ}, 0 < cb →
    (∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (Kp n)) →
    ∀ {CT : ℝ},
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      (Integrable fun ω => P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω * P.f0 ω) ∧
      (Integrable fun ω => (P.fieldSymb_52u L (P.natΔ L K xd σ0sq) n u ω - P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω) ^ 2 * P.f0 ω) ∧
      ∫ ω, (P.fieldSymb_52u L (P.natΔ L K xd σ0sq) n u ω - P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω) ^ 2 * gramDensEps volume (xd n) P.f0 σ0sq ω ≤ CT) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_E_55f L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Kp hId hKpT hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cK CKp hcK hKN cb hcb hbnorm CT hY
  have hKA' : ∀ᶠ n in atTop, Kp n ≤ Atr n := by
    filter_upwards [hKA, hKpT.eventually_ge_atTop 0] with n h1 h2
    linarith
  obtain ⟨cB, CB, hcB, hband⟩ := P.band_of_nearID_53c L K xd hd D2ℓ σ0sq hσ h (S := S) κ Cs A0 wN Cn Kp ρ Atr
    hKpT (hρT.eventually_ge_atTop 0) hρK hKA' hbA hC0 hρ1 hρ2
  -- the `τ`, `β` norming conditions
  obtain ⟨Cτ, hCτ⟩ := P.info_τ_upper L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd hLn hD hxD A0
  obtain ⟨Cβ, hCβ⟩ := P.info_β_upper L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd hLn hD hxD A0
  have hcτ : 0 < cK ^ d / max Cτ 1 := by positivity
  have hcβ : 0 < cK ^ d / max Cβ 1 := by positivity
  have hnorm : ∀ᶠ n in atTop, cK ^ d / max Cτ 1 ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc P.iτ) ^ 2 ∧
      cK ^ d / max Cβ 1 ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) ^ 2 ∧
      (∀ a, a ≠ P.iτ → a ≠ P.iβ → cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (Kp n)) ∧
      |L n - Real.log (Kp n)| ≤ |Real.log cK| + |Real.log CKp| := by
    filter_upwards [hK.eventually_ge_atTop 1, hKN, hbnorm] with n hK1 hKNn hbn
    have hKr : (1 : ℝ) ≤ K n := by exact_mod_cast hK1
    set N := noiseFreq P.β0 (K n)
    have hβ0 : 0 < P.β0 := by
      have := P.dim_lt
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hN1 : 1 ≤ N := Real.one_le_rpow hKr (by positivity)
    have hN0 : 0 < N := by linarith
    have hKp0 : 0 < Kp n := lt_of_lt_of_le (by positivity) hKNn.1
    have hNd : N ^ (d : ℝ) = N ^ d := Real.rpow_natCast N d
    have key : ∀ (a : Fin q) (Ca : ℝ),
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Info n 0
          ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0
          (Fin.castSucc a) (Fin.castSucc a) ≤ Ca * N ^ (d : ℝ) →
        cK ^ d / max Ca 1 ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 := fun a Ca hI => by
      rw [P.noisy_info_eq_raw L K xd _ _ σ0sq hσ A0 n, hNd] at hI
      have h1 := P.natΔ_sq_ge_53c L K xd σ0sq hN1 hI
      have hC1 : 0 < max Ca 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hKpN : (cK * N) ^ d ≤ Kp n ^ d := pow_le_pow_left₀ (by positivity) hKNn.1 d
      have hNdpos : 0 < N ^ d := by positivity
      calc cK ^ d / max Ca 1 = (cK * N) ^ d * (1 / (max Ca 1 * N ^ d)) := by
            rw [mul_pow]; field_simp
        _ ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 :=
            mul_le_mul hKpN h1 (by positivity) (by positivity)
    refine ⟨key P.iτ Cτ (hCτ n hK1), key P.iβ Cβ (hCβ n hK1), hbn, ?_⟩
    have hL : L n = Real.log N := by rw [hLn n]; rfl
    have hlo : Real.log cK ≤ Real.log (Kp n) - Real.log N := by
      rw [← Real.log_div hKp0.ne' hN0.ne']
      exact Real.log_le_log hcK (by rw [le_div_iff₀ hN0]; exact hKNn.1)
    have hCKp : 0 < CKp := by
      have := hKNn.2; by_contra hneg; push_neg at hneg
      have : CKp * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hN0.le
      linarith
    have hhi : Real.log (Kp n) - Real.log N ≤ Real.log CKp := by
      rw [← Real.log_div hKp0.ne' hN0.ne']
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hN0]; exact hKNn.2)
    rw [hL, abs_le]
    constructor <;> linarith [le_abs_self (Real.log cK), neg_abs_le (Real.log cK), le_abs_self (Real.log CKp),
      neg_abs_le (Real.log CKp)]
  obtain ⟨cU, CU, hcU, hI⟩ := P.ident_of_band_53c L K xd hd D2ℓ σ0sq hσ h (S := S) κ Cs A0 wN Cn Kp ρ Atr hKpT
    hKA' hbA hcB hband hcτ hcβ hcb hnorm
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Kp hId hKpT
    hKK ρ hρT hρK Atr hbA hKA hC0 hρ1 hρ2 hcU hI hY

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage G (`nlbeta_c_eta0_paper_G_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_G_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K'`
    ∀ (Kp : ℕ → ℝ), P.Id1At_55f L K xd σ0sq hσ Kp → Tendsto Kp atTop atTop →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- `ass:nlbeta`(iv) at `K'`: the window `|β − β₀| ≤ C₀/log K'` and a slowly growing excision radius `ρ`
    ∀ {C0 : ℝ}, (∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) →
    -- `K'ₙ ≍ N_n` and the norming condition of the power coordinates
    ∀ {cK CKp : ℝ}, 0 < cK →
    (∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n ∧ Kp n ≤ CKp * noiseFreq P.β0 (K n)) →
    ∀ {cb : ℝ}, 0 < cb →
    (∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (Kp n)) →
    -- the truncation radius is large
    ∀ {CA : ℝ}, (∀ᶠ n in atTop, (K n : ℝ) * Atr n ^ ((d : ℝ) - (P.β0 + d / 2)) ≤ CA) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_F_55f L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Kp hId hKpT hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cK CKp hcK hKN cb hcb hbnorm CA hCA
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hβ0 : 0 < P.β0 := by
    have := P.dim_lt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hLT : Tendsto L atTop atTop := by
    have := Lsc_tendsto_53c hβ0 hK
    exact this.congr fun n => (hLn n).symm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hgap : 0 < 2 * P.β0 - d := by linarith [P.dim_lt]
  have hb8 : ∀ᶠ n in atTop, 8 * (2 / L n) ≤ 2 * P.β0 - d := by
    filter_upwards [hLT.eventually_ge_atTop (16 / (2 * P.β0 - d))] with n hn
    have hL0 : 0 < L n := lt_of_lt_of_le (by positivity) hn
    rw [show 8 * (2 / L n) = 16 / L n by ring, div_le_iff₀ hL0]
    rw [div_le_iff₀ hgap] at hn
    linarith
  set B1 : ℝ := (1 + (C + Real.log 2)) * R + BH
  set Bm : ℝ := (1 + (C + Real.log 2)) * R + BH + 2 * Bb
  set C3 : ℝ := 2 * (Real.exp B1 + 1) ^ 2 + 2 * (Real.exp Bm + 1) ^ 2
  set s0 : ℝ := P.β0 + d / 2
  have hs0 : (d : ℝ) < s0 := by simp only [s0]; linarith [P.dim_lt]
  set V := (volume : Measure E).real (ball 0 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set Cc : ℝ := C3 * (P.C0 / σ0sq) * (d * V / (s0 - d))
  have hCc : 0 ≤ Cc := by
    have : 0 < s0 - d := by linarith
    have := P.C0_pos
    positivity
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Kp hId hKpT
    hKK ρ hρT hρK Atr hbA hKA hC0 hρ1 hρ2 hcK hKN hcb hbnorm (CT := Cc * CA) ?_
  have hApos : ∀ᶠ n in atTop, 0 < Atr n := by
    filter_upwards [hKA, hKpT.eventually_gt_atTop 0] with n h1 h2
    linarith
  filter_upwards [hbA, hb8, hApos, hCA] with n hbAn hb8n hAn hCAn u hu
  have hu' := P.nearSym_calU_53c L K xd D2ℓ σ0sq hσ h.sub γ κ Cs A0 wN Cn hu
  obtain ⟨h1, h2, h3⟩ := P.truncTail_53c L K xd hd (P.natΔ L K xd σ0sq) σ0sq hσ γ hN (fun n => 2 / L n) Atr hu'
    hAn hbAn hb8n
  refine ⟨h1, h2, h3.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hCAn hCc))⟩
  simp only [Cc, C3, B1, Bm, s0, V]
  ring

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage H (`nlbeta_c_eta0_paper_H_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_H_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K' = N_n`
    P.Id1At_55f L K xd σ0sq hσ (fun n => noiseFreq P.β0 (K n)) →
    -- the excision radius (`ρₙ → ∞` slowly)
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ noiseFreq P.β0 (K n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + noiseFreq P.β0 (K n))) ^ 2 ≤ noiseFreq P.β0 (K n) ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (noiseFreq P.β0 (K n))) →
    -- the norming condition of the power coordinates (vacuous for a `(τ, β)` jet)
    ∀ {cb : ℝ}, 0 < cb →
    (∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (noiseFreq P.β0 (K n))) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_G_55f L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE hId ρ hρT hρK hρ1 hρ2
    cb hcb hbnorm
  obtain ⟨m, hmd, -, hm⟩ := MLEJets.Bridge.P1ScoreFamily.exists_lpr_degree (d := d) P.dim_lt
  obtain ⟨-, -, -, hKpT, -, hKK, hbA, hKA, hCA, hC0, hKN⟩ :=
    scales_sat_53c hd P.dim_lt hK one_pos hm
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE _ hId hKpT hKK
    ρ hρT hρK _ (Bb := 4 * P.β0 * (1 + 1 / (P.β0 - d / 2))) ?_ hKA (C0 := 2) ?_ hρ1 hρ2 one_pos hKN hcb hbnorm
    hCA
  · filter_upwards [hbA] with n hn
    rw [hLn n]
    exact hn
  · filter_upwards [hC0] with n hn
    rw [hLn n]
    exact hn

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wQ" => GaussianLean.R1.wP
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage I (`nlbeta_c_eta0_paper_I_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_I_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K' = N_n`
    P.Id1At_55f L K xd σ0sq hσ (fun n => noiseFreq P.β0 (K n)) →
    -- the excision radius (`ρₙ → ∞` slowly)
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ noiseFreq P.β0 (K n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + noiseFreq P.β0 (K n))) ^ 2 ≤ noiseFreq P.β0 (K n) ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (noiseFreq P.β0 (K n))) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_H_55f L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE hId ρ hρT hρK hρ1 hρ2
  have hH' : P.η0 ∈ H' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.mem
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨cb, hcb, hbnorm⟩ := P.pow_norming_53c L K xd σ0sq hσ hd hLn hK hD hxD A0 γ hγ h.C_nonneg_52m
    (fun j hjτ hjβ ω => h.Fj P.ϑ0 h.ϑ0_mem_52m P.η0 hH' j hjτ hjβ ω)
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hId ρ hρT hρK hρ1 hρ2 hcb hbnorm

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage J (`nlbeta_c_eta0_paper_J_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_J_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- (ID1) at `K' = N_n`
    P.Id1At_55f L K xd σ0sq hσ (fun n => noiseFreq P.β0 (K n)) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_I_55f L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE hId
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith [P.dim_lt]
  have hNT : Tendsto (fun n => noiseFreq P.β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * P.β0))).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨ρ, hρT, hρK, hρ1, hρ2⟩ := rho_sat_53c hd P.iτ (fun a => a ≠ P.iτ ∧ a ≠ P.iβ) hNT
    (fun a n => bSqP d (γ a) (noiseFreq P.β0 (K n)))
    (fun a _ => (bSqP_tendsto_atTop hd (hγ a).1 (hγ a).2).comp hNT)
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hId ρ hρT hρK hρ1 ?_
  intro M
  filter_upwards [hρ2 M] with n hn a haτ haβ
  exact hn a ⟨haτ, haβ⟩


end NlBetaFamily

end MLEJets.NlBeta

