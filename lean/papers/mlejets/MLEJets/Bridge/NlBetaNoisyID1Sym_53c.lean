import MLEJets.Bridge.NlBetaNoisyID1Fam_53c
import MLEJets.NlBetaQuGradW
import MLEJets.NlBetaQuBall

/-!
# The truncated-symbol data of (ID1) for the general noisy family

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b)–(c), *(K) on `Uₙ`*: "Truncate by (b) with
`r^≤_p = c_p + g_p1_{|ω|≤A}` […] On `|ω| ≤ A`, `log(f_p/f₀)` is bounded, so `g_p1_{|ω|≤A}` has the envelope
system on `𝒦'` […] the `β` part with the logarithmic envelope"; `ass:nlbeta`(i) (Assumption F(iii) at every
point of `Θ'`, the gradient bound in `ω`).

The symbol of the noisy model at `u ∈ P2near(raw Θ × S)` is the noiseless truncated symbol
`r^≤ = P.rTr L K x (jetΔ Δ) n (jetRest u)` (the noisy jet point is the noiseless one, `noisyRawSet_52m`), so the
noiseless decomposition (`decomp_rTr`) and envelope system (`envSys_rTr`, from `QuNearG`) apply verbatim.

* `NlBetaAss_52m.quNearG_53c`: `QuNearG` on `Θ'` from `ass:F`(iii) at every point (`QuNearF3w`, a paper
  assumption not in the 52m package) and the gradient clause `gradω` of the package.
* `nearSym_calU_53c`: `u ∈ P2near(raw Θ × S)` gives `jetRest u ∈ 𝒰ₙ(Θ', bₙ = 2/Lₙ)`.
* **`noisy_quSymEnv_53c`**: `QuSymEnv` (the symbol data of `id1_noisy_of_quSymEnv_53c`) for `r^≤` at `(ρ, K')`
  with `I = ∫_{ρ≤|ω|≤K'}(r^≤)²`, from the band bound alone (`quSymEnv_rTr` + `quRemEnv_of_band`).
* **`nlbeta_c_eta0_paper_C_53c`**: `nlbeta_c_eta0_paper_B_53c` with the symbol `r^≤` and its `QuSymEnv` derived:
  the (ID1)-specific inputs are now `QuNearF3w` (`ass:F`(iii)), the band bound (`ass:nlbeta`(iv) at `K'`), the
  identification bound and a bounded truncation remainder.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`QuNearG` on `Θ'`** from `ass:F`(iii) at every point (`QuNearF3w`) and the gradient clause of the package. -/
theorem NlBetaAss_52m.quNearG_53c {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ}
    {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ} (hF : P.QuNearF3w Θ' γ CG) :
    P.QuNearG Θ' γ ((CG + 2) * (2 + ∑ j, (2 : ℝ) ^ (γ j + 1))) (fun θ ω => fderiv ℝ (P.PhiC θ) ω) := by
  have hH' : P.η0 ∈ H' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.mem
  refine P.quNearG_of_F3w h.convex' h.ϑ0_mem_52m γ h.γ_nonneg hF fun θ hθ ω _ => ?_
  obtain ⟨G, hG, -⟩ := h.gradω θ hθ P.η0 hH' ω
  exact hG.differentiableAt

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

/-- The truncated symbol of the noisy model at `u`: `r^≤` of the noiseless model at `jetRest u`. -/
def nSym_53c (Δ : ℕ → Fin (q + 1) → ℝ) (A : ℕ → ℝ) (n : ℕ) (u : P2Vec (q + 1)) : E → ℝ :=
  P.rTr L K xd (jetΔ Δ) n (jetRest q u.ofLp) (P.cpT L (jetΔ Δ) n (jetRest q u.ofLp) (A n)) (A n)

set_option maxHeartbeats 1000000 in
/-- **`QuSymEnv` for the truncated symbol from the band bound** (`quSymEnv_rTr` + `quRemEnv_of_band`). -/
theorem noisy_quSymEnv_53c (hd : 1 ≤ d) (Δ : ℕ → Fin (q + 1) → ℝ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {R CF BH CG : ℝ} (hN : P.QuNearF Θc H (fun j => wP (γ j)) R CF BH)
    {Lg : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)} (hG : P.QuNearG Θc γ CG Lg)
    (b : ℕ → ℝ) (A : ℕ → ℝ) {n : ℕ} {u : P2Vec (q + 1)}
    (hu : jetRest q u.ofLp ∈ P.calU L (jetΔ Δ) Θc b n) {Bb Kx ρx cB CB : ℝ}
    (hbA : b n * Real.log (1 + A n) ≤ Bb) (hK1 : 1 ≤ Kx) (hKA : 3 / 2 * Kx ≤ A n) (hρ : 2 ≤ ρx)
    (hband : cB * ((P.cKT L (jetΔ Δ) n (jetRest q u.ofLp) Kx ^ 2 +
        P.dlt L (jetΔ Δ) n (jetRest q u.ofLp) P.iβ ^ 2) * Kx ^ d +
        ∑ b, P.BvT L (jetΔ Δ) n (jetRest q u.ofLp) b ^ 2 * bSqP d (P.γT γ b) Kx) ≤
      (∫ ω in (closedAnnulus ρx Kx : Set E), P.nSym_53c L K xd Δ A n u ω ^ 2) + CB) :
    QuSymEnv P.f0 (P.γT γ)
      (4 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 2)) +
          Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4))
      (4 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 2)) +
          Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4))
      ((4 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 2)) +
          Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)) /
        (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 1)))
      ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) cB CB ρx Kx (P.nSym_53c L K xd Δ A n u)
      (∫ ω in (closedAnnulus ρx Kx : Set E), P.nSym_53c L K xd Δ A n u ω ^ 2) := by
  have hA : 0 ≤ A n := by linarith
  exact P.quSymEnv_rTr L K xd (jetΔ Δ) γ hN b hu hA hbA
    (P.quRemEnv_of_band hd L K xd (jetΔ Δ) γ hγ hN hG b hu hbA hK1 hKA hρ hband le_rfl)

/-- **`P2near(raw Θ × S)` lies in the noiseless near region**: `jetRest u ∈ 𝒰ₙ(Θ', 2/Lₙ)`. -/
theorem nearSym_calU_53c
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {Θ Θ' : Set (Fin q → ℝ)} (hΘ : Θ ⊆ Θ') (γ : Fin q → ℝ) {S : Set ℝ} (κ Cs : ℝ)
    (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) {n : ℕ} {u : P2Vec (q + 1)}
    (hu : u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n) :
    jetRest q u.ofLp ∈ P.calU L (jetΔ (P.natΔ L K xd σ0sq)) Θ' (fun n => 2 / L n) n := by
  obtain ⟨⟨hΘu, -⟩, hβ⟩ := hu
  exact ⟨hΘ hΘu, le_of_lt hβ⟩

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family: (ID1) reduced to the band bound, the identification bound and
the truncation remainder.** `nlbeta_c_eta0_paper_B_53c` with the truncated symbol `r^≤` (truncation radius `Aₙ`) and
its `QuSymEnv` derived (`noisy_quSymEnv_53c`, `QuNearG` from `ass:F`(iii) at every point, `QuNearF3w`). -/
theorem nlbeta_c_eta0_paper_C_53c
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
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_B_53c L K xd σ0sq hσ D2ℓ h hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK Atr Bb hbA hKA cB CB hcB hband cU CU CT hcU hI hY hfar hb hdes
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
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN
    hKK ρ hρT hρK (P.γT γ) (P.γT_bounds γ hγ) hM0.le hM0.le (div_pos hM0 (by positivity)) hCs1 hcB
    _ _ hSy hcU hI hY hfar hb hdes

end NlBetaFamily

end MLEJets.NlBeta
