import MLEJets.Bridge.NlBetaNoisyID1Tail_53c
import MLEJets.NlBetaUpper

/-!
# The identification bound of (ID1) for the general noisy family

Paper: `supp/part1.tex`, proof of `prop:quident` (`Q^{(K)} ≍ |u|²` in the norming `Δ`); `supp/part2.tex`, proof of
`prop:nlbeta`(a) (*Upper bounds*: `I_{n,ββ}, I_{n,τ^cτ^c} ≤ CN_n^d`) and (b)–(c), *(K) on `Uₙ`*.

* `natΔ_sq_ge_53c`: `Δₙₐ² ≥ 1/(max(C,1)N_n^d)` from `I_{n,aa} ≤ CN_n^d` (`N_n ≥ 1`).
* **`ident_of_band_53c`**: the band bound and `Q_lower` (`Q_{K'}(u) ≥ c|u|²` under the norming conditions
  `c ≤ K'^dΔ_τ²`, `c ≤ K'^dΔ_β²`, `c ≤ Δ_b²b_{γ_b}(K')²`, `|Lₙ − log K'| ≤ M`) give the identification bound
  `c_UΣₐuₐ² − C_U ≤ ∫_{ρ≤|ω|≤K'}(r^≤)²` eventually on `P2near(raw Θ × S)`.
* **`nlbeta_c_eta0_paper_F_53c`**: `nlbeta_c_eta0_paper_E_53c` with the identification bound derived: the `τ`, `β`
  norming conditions from the upper bounds of `prop:nlbeta`(a) (`info_τ_upper`, `info_β_upper`) and
  `cN_n ≤ K'ₙ ≤ CN_n`; the power coordinates (`b ≠ τ, β`) keep the norming condition `c ≤ Δ_b²b_{γ_b}(K')²` as
  input (vacuous for a `(τ, β)` jet).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
  MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

/-- `Δₙₐ² ≥ 1/(max(C,1)N^d)` when `Iₙ,ₐₐ ≤ CN^d`, `N ≥ 1`. -/
lemma natΔ_sq_ge_53c (σ0sq : ℝ) {n : ℕ} {a : Fin (q + 1)} {C N : ℝ} (hN : 1 ≤ N)
    (hI : P.rawInfo L K xd σ0sq n a a ≤ C * N ^ d) :
    1 / (max C 1 * N ^ d) ≤ P.natΔ L K xd σ0sq n a ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have hNd : 1 ≤ N ^ d := one_le_pow₀ hN
  have hpos : 0 < max C 1 * N ^ d := by positivity
  unfold natΔ
  split_ifs with h
  · rw [inv_pow, Real.sq_sqrt h.le, one_div]
    refine inv_anti₀ h (hI.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [one_pow, div_le_one hpos]
    nlinarith

set_option maxHeartbeats 4000000 in
/-- **The identification bound from the band bound and `Q_lower`** (see the module docstring). -/
theorem ident_of_band_53c (hd : 1 ≤ d)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (κ Cs : ℝ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ)
    (Kp ρ Atr : ℕ → ℝ) (hKpT : Tendsto Kp atTop atTop) (hKA : ∀ᶠ n in atTop, Kp n ≤ Atr n) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb)
    {cB CB : ℝ} (hcB : 0 < cB)
    (hband : ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
          (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      cB * ((P.cKT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) (Kp n) ^ 2 + P.dlt L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) P.iβ ^ 2) * Kp n ^ d +
        ∑ b, P.BvT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) b ^ 2 * bSqP d (P.γT γ b) (Kp n)) ≤
        (∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) + CB)
    {cτ cβ cb Mb : ℝ} (hcτ : 0 < cτ) (hcβ : 0 < cβ) (hcb : 0 < cb)
    (hnorm : ∀ᶠ n in atTop, cτ ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc P.iτ) ^ 2 ∧
      cβ ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) ^ 2 ∧
      (∀ a, a ≠ P.iτ → a ≠ P.iβ → cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (Kp n)) ∧
      |L n - Real.log (Kp n)| ≤ Mb) :
    ∃ cU CU : ℝ, 0 < cU ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
          (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤
        ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2 := by
  classical
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  set Bm : ℝ := (1 + (C + Real.log 2)) * R + BH + 2 * Bb
  set cq : ℝ := cQf Bm Mb cτ cβ cb
  have hcq : 0 < cq := cQf_pos hcτ hcβ hcb
  refine ⟨cB * cq / (q + 1), CB, by positivity, ?_⟩
  filter_upwards [hband, hnorm, hKA, hbA, hKpT.eventually_ge_atTop 1] with n hbn hnn hKAn hbAn hK1 u hu
  obtain ⟨hτn, hβn, hbn', hMn⟩ := hnn
  have hu' := P.nearSym_calU_53c L K xd D2ℓ σ0sq hσ h.sub γ κ Cs A0 wN Cn hu
  have hQ := P.Q_lower L (jetΔ (P.natΔ L K xd σ0sq)) γ hN (fun n => 2 / L n) hu' hbAn hK1 hKAn hcτ hcβ hcb
    hτn hβn hbn' hMn
  have hB := hbn u hu
  set nu := ‖jetRest q u.ofLp‖
  have hsum : (∑ a : Fin q, u (Fin.castSucc a) ^ 2) ≤ q * nu ^ 2 := by
    have : ∀ a : Fin q, u (Fin.castSucc a) ^ 2 ≤ nu ^ 2 := fun a => by
      have h1 : ‖jetRest q u.ofLp a‖ ≤ nu := norm_le_pi_norm _ a
      rw [Real.norm_eq_abs] at h1
      have h2 : jetRest q u.ofLp a = u (Fin.castSucc a) := rfl
      rw [h2] at h1
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (∑ a : Fin q, u (Fin.castSucc a) ^ 2) ≤ ∑ _a : Fin q, nu ^ 2 := Finset.sum_le_sum fun a _ => this a
      _ = q * nu ^ 2 := by simp
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  have h1 : cB * cq / (q + 1) * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) ≤ cB * cq * nu ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq1]
    have h2 : (0 : ℝ) ≤ cB * cq := by positivity
    have h3 := mul_le_mul_of_nonneg_left hsum h2
    have h4 : (0 : ℝ) ≤ cB * cq * nu ^ 2 := by positivity
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hQ hcB.le
  linarith

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family: (ID1) reduced to the paper's truncation hypothesis and the
norming condition of the power coordinates** (`ident_of_band_53c` with the `τ`, `β` norming conditions from the
upper bounds of `prop:nlbeta`(a) and `cN_n ≤ K'ₙ ≤ CN_n`); otherwise as `nlbeta_c_eta0_paper_E_53c`. -/
theorem nlbeta_c_eta0_paper_F_53c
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
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_E_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cK CKp hcK hKN cb hcb hbnorm CT hY hfar hb hdes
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
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN
    hKK ρ hρT hρK Atr hbA hKA hC0 hρ1 hρ2 hcU hI hY hfar hb hdes

end NlBetaFamily

end MLEJets.NlBeta
