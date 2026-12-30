import MLEJets.Bridge.NlBetaNoisyID1Band_53c
import MLEJets.Bridge.P2FieldHS

/-!
# The truncation remainder of (ID1) in the paper's form `∫(r − r^≤)² dμ^ε`

Paper: `supp/tool_kl.tex`, `prop:kl-ID`(b) (truncation); `supp/part2.tex`, proof of `prop:nlbeta`(b)–(c), *(K) on
`Uₙ`*: "Its hypothesis holds: `∫(r_p − r^≤_p)² dμ^ε_T = ∫_{|ω|>A}(r_p − c_p)² dμ^ε_T ≤ …`".

* `P2CovData.trace_specCov_sq_le_53c`: `tr(G⁻¹specCov(gf₀)G⁻¹specCov(gf₀)) ≤ ∫g²k^ε_Tf₀` for any symbol `g` with
  `g²f₀ ∈ L¹` (the Hilbert–Schmidt step of `trace_field_sq_le`, for an arbitrary symbol).
* `sigDiff_eq_53c`: `Σₙ(u) − Σₙ(0) = specCov(x, f₀(f_u/f₀ − 1)) + (σ_ε²(u) − σ₀²)·1`.
* **`truncRem_le_53c`**: the truncation remainder of `id1_noisy_of_quSymEnv_53c` is at most
  `∫(f_u/f₀ − 1 − S)²k^ε_Tf₀`, the paper's `∫(r_p − r^≤_p)² dμ^ε_T`.
* **`nlbeta_c_eta0_paper_E_53c`**: `nlbeta_c_eta0_paper_D_53c` with the truncation remainder in this form.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Noisy GaussianLean.L2Compression

namespace P2CovData

variable {q r d : ℕ} {C : P2CovData q r d}

/-- **The Hilbert–Schmidt step for any symbol** (see the module docstring). -/
theorem trace_specCov_sq_le_53c (n : ℕ) {f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF0 : C.F n 0 C.η0 = f0) (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hgm : Measurable g)
    (hg2 : Integrable (fun ω => g ω ^ 2 * f0 ω)) :
    ((C.Sig n 0 C.η0)⁻¹ * specCov volume (C.x n) (fun ω => g ω * f0 ω) *
        (C.Sig n 0 C.η0)⁻¹ * specCov volume (C.x n) (fun ω => g ω * f0 ω)).trace ≤
      ∫ ω, g ω ^ 2 * gramDensEps volume (C.x n) f0 C.σ0sq ω := by
  have hfi : Integrable f0 := hF0 ▸ C.F_int n 0 C.η0
  have hsf : Integrable (fun ω => g ω * f0 ω) := by
    refine ((hg2.add hfi).div_const 2).mono' (hgm.mul hfm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hf := (hpos ω).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
    have : |g ω| ≤ (g ω ^ 2 + 1) / 2 := by nlinarith [sq_abs (g ω), abs_nonneg (g ω), sq_nonneg (|g ω| - 1)]
    calc |g ω| * f0 ω ≤ (g ω ^ 2 + 1) / 2 * f0 ω := mul_le_mul_of_nonneg_right this hf
      _ = (g ω ^ 2 * f0 ω + f0 ω) / 2 := by ring
  have hWW := C.whitenSqrt_eq_of n hF0
  have hwh := inv_whiten_eq (C.whitenSqrt_unit n) hWW
  have hwh' : (C.whitenSqrt n)⁻¹ * C.Sig n 0 C.η0 * (C.whitenSqrt n)⁻¹ᵀ = 1 := by
    rw [Sig_zero, Sf, hF0]; exact hwh
  have hdS : (C.whitenSqrt n)⁻¹ * specCov volume (C.x n) (fun ω => g ω * f0 ω) *
      (C.whitenSqrt n)⁻¹ᵀ =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
        (Sum.elim (fun p => g p.1) fun _ => 0) := by
    rw [l2Mat_noisyBasisN (fun ω => (hpos ω).le) hfm hgm.aestronglyMeasurable hsf (C.x n) _ C.σ0sq_pos.le 0,
      zero_mul, zero_smul, add_zero]
  rw [trace_whiten₂ hwh', hdS]
  set Lm := l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
    (Sum.elim (fun p => g p.1) fun _ => 0) with hL
  have hsymm : ∀ i l, Lm i l = Lm l i := fun i l => by
    simp only [hL, l2Mat, Matrix.of_apply]; congr 1; funext z; ring
  have htr : (Lm * Lm).trace = ∑ i, ∑ l, Lm i l ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hsymm l i]
  have hhs := hs_l2Mat_noisyBasisN_L2 (μ := volume) hpos hfm hfi (C.x n) (C.whitenSqrt n)
    (C.whitenSqrt_unit n) C.σ0sq_pos hWW hgm hg2
  rw [← hL] at hhs
  rw [htr]
  exact hhs


end P2CovData

end MLEJets.Bridge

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
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- `Σₙ(u) − Σₙ(0) = specCov(x, (f_u/f₀ − 1)f₀) + (σ_ε²(u) − σ₀²)·1`. -/
theorem sigDiff_eq_53c (n : ℕ) (u : P2Vec (q + 1)) :
    (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 =
      specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => P.fieldSymb_52u L Δ n u ω * P.f0 ω) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • 1 := by
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set g := P.fieldSymb_52u L Δ n u
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hF0 : C.F n 0 C.η0 = P.f0 := P.noisy_F_zero L K xd _ _ σ0sq hσ n
  have hFu : ∀ ω, C.F n u P.η0 ω - C.F n 0 P.η0 ω = g ω * P.f0 ω := fun ω => by
    have h0 : C.F n 0 P.η0 ω = P.f0 ω := congrFun hF0 ω
    rw [h0]
    show Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) - P.f0 ω = _
    simp only [g, fieldSymb_52u]
    field_simp [(hf0 ω).ne']
  have hfun : (fun ω => g ω * P.f0 ω) = fun ω => C.F n u P.η0 ω - C.F n 0 P.η0 ω :=
    funext fun ω => (hFu ω).symm
  rw [hfun, specCov_sub' _ (C.F_int n u P.η0) (C.F_int n 0 P.η0)]
  have h0 : C.nv n 0 = σ0sq := C.nv_zero n
  simp only [P2CovData.Sig]
  rw [h0, sub_smul]
  abel

/-- **The truncation remainder is at most `∫(r − S)²k^ε_Tf₀`** (see the module docstring). -/
theorem truncRem_le_53c (n : ℕ) (u : P2Vec (q + 1)) (S : E → ℝ) (hSm : Measurable S)
    (hSi : Integrable fun ω => S ω * P.f0 ω)
    (hg2 : Integrable fun ω => (P.fieldSymb_52u L Δ n u ω - S ω) ^ 2 * P.f0 ω) :
    P.truncRem_53c L K xd Δ hΔ σ0sq hσ n u S ≤
      ∫ ω, (P.fieldSymb_52u L Δ n u ω - S ω) ^ 2 * gramDensEps volume (xd n) P.f0 σ0sq ω := by
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  have hF0 : C.F n 0 C.η0 = P.f0 := P.noisy_F_zero L K xd _ _ σ0sq hσ n
  have hGi : Integrable fun ω => P.fieldSymb_52u L Δ n u ω * P.f0 ω := by
    have := (C.F_int n u P.η0).sub (C.F_int n 0 P.η0)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    have h0 : C.F n 0 P.η0 ω = P.f0 ω := congrFun hF0 ω
    show C.F n u P.η0 ω - C.F n 0 P.η0 ω = _
    rw [h0]
    show Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) - P.f0 ω = _
    simp only [fieldSymb_52u]
    have hf := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 ω)).ne'
    have hf' : P.f0 ω ≠ 0 := hf
    field_simp
  have hY : C.Sig n u P.η0 - C.Sig n 0 P.η0 -
      (specCov volume (C.x n) (fun ω => S ω * P.f0 ω) + (C.nv n u - σ0sq) • 1) =
      specCov volume (C.x n) (fun ω => (P.fieldSymb_52u L Δ n u ω - S ω) * P.f0 ω) := by
    rw [P.sigDiff_eq_53c L K xd Δ hΔ σ0sq hσ n u]
    have : (fun ω => (P.fieldSymb_52u L Δ n u ω - S ω) * P.f0 ω) =
        fun ω => P.fieldSymb_52u L Δ n u ω * P.f0 ω - S ω * P.f0 ω := funext fun ω => by ring
    rw [this, specCov_sub' _ hGi hSi]
    abel
  unfold truncRem_53c
  rw [hY]
  exact P2CovData.trace_specCov_sq_le_53c n hF0 (fun ω => Real.exp_pos _) P.f0_meas
    ((P.fieldSymb_meas_52u L Δ n u).sub hSm) hg2

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family: (ID1) reduced to the identification bound and the paper's
truncation hypothesis** `∫(r_p − r^≤_p)² dμ^ε_T ≤ C` (`truncRem_le_53c`); otherwise as `nlbeta_c_eta0_paper_D_53c`. -/
theorem nlbeta_c_eta0_paper_E_53c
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
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_D_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cU CU CT hcU hI hY hfar hb hdes
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN
    hKK ρ hρT hρK Atr hbA hKA hC0 hρ1 hρ2 (CT := CT) hcU hI ?_ hfar hb hdes
  filter_upwards [hY] with n hn u hu
  obtain ⟨h1, h2, h3⟩ := hn u hu
  exact (P.truncRem_le_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u _
    (P.measurable_rTr _ _ _ _ _ _ _ _) h1 h2).trans h3

end NlBetaFamily

end MLEJets.NlBeta
