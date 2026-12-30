import MLEJets.Bridge.NlBetaNoisyJointH_52u
import MLEJets.NlBetaAffRayK

/-!
# (ID1) for the general family: the sub-design image of `Σₙ(u) − Σₙ(0)` and the trace bound with fixed constants

Paper: `supp/tool_kl.tex`, `prop:kl-ID`(a), (ID1): the field part of `tr(E_p²)` is bounded below through the
Construction 2 test vectors on a separated sub-design, whose Rayleigh quotients of `W⁻¹X_{sub}W⁻ᵀ` are close to the
symbol at the lattice points; the noise part `tW⁻¹W⁻ᵀ` is a shift with `|t|ε_N²` (`rayleigh_shift_le`).

General-family versions of the affine-link lemmas `aff_subX_eq` and `affL2RepNat_trE_ge_fixed`:

* **`subX_eq_52u`**: `Wᵢ(Σₙ(u) − Σₙ(0))_{e,e}Wᵢᵀ = l2Mat(csMeas, csBasis(f₀, x∘e, Wᵢ), g) + (σ_ε²(u) − σ₀²)WᵢWᵢᵀ`,
  `g = f_u/f₀ − 1`;
* **`repG_trE_ge_fixed_52u`**: the trace form of `eq:pb-lower` with a fixed constant for `repG_52m`
  (`P2CovData.noisy_trace_lower_fixed`), for any symbol satisfying the Rayleigh clause.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ Cs : ℝ)

/-- The field symbol of the noisy model, `g = f_u/f₀ − 1`. -/
def fieldSymb_52u (n : ℕ) (u : P2Vec (q + 1)) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) / P.f0 ω - 1

lemma fieldSymb_meas_52u (n : ℕ) (u : P2Vec (q + 1)) : Measurable (P.fieldSymb_52u L Δ n u) :=
  ((Real.measurable_exp.comp (P.meas _ _)).div P.f0_meas).sub_const 1

lemma fieldSymb_even_52u (n : ℕ) (u : P2Vec (q + 1)) (ω : EuclideanSpace ℝ (Fin d)) :
    P.fieldSymb_52u L Δ n u (-ω) = P.fieldSymb_52u L Δ n u ω := by
  have h1 : P.f0 (-ω) = P.f0 ω := by simp only [f0]; rw [P.even]
  simp only [fieldSymb_52u, h1, P.even]

/-- **The sub-design image of `Σₙ(u) − Σₙ(0)`** (general family; `aff_subX_eq`). -/
theorem subX_eq_52u (n : ℕ) (u : P2Vec (q + 1)) {k : ℕ} (e : Fin k → Fin (K n)) (he : Function.Injective e)
    (Wi : Matrix (Fin k) (Fin k) ℝ) :
    Wi * ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 -
        (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0).submatrix e e * Wiᵀ =
      l2Mat (csMeas volume) (csBasis P.f0 (xd n ∘ e) Wi) (fun p => P.fieldSymb_52u L Δ n u p.1) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • (Wi * Wiᵀ) := by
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
  have hgi : Integrable fun ω => g ω * P.f0 ω := by
    have := (C.F_int n u P.η0).sub (C.F_int n 0 P.η0)
    exact this.congr (Eventually.of_forall fun ω => hFu ω)
  have hX : C.Sig n u P.η0 - C.Sig n 0 P.η0 =
      specCov volume (C.x n) (fun ω => g ω * P.f0 ω) + (C.nv n u - σ0sq) • 1 := by
    have hfun : (fun ω => g ω * P.f0 ω) = fun ω => C.F n u P.η0 ω - C.F n 0 P.η0 ω :=
      funext fun ω => (hFu ω).symm
    rw [hfun, specCov_sub' _ (C.F_int n u P.η0) (C.F_int n 0 P.η0)]
    have h0 : C.nv n 0 = σ0sq := C.nv_zero n
    simp only [P2CovData.Sig]
    rw [h0, sub_smul]
    abel
  have hl2 := l2Mat_csBasis (μ := volume) (fun ω => (hf0 ω).le) P.f0_meas (g := g)
    (P.fieldSymb_meas_52u L Δ n u).aestronglyMeasurable hgi (xd n ∘ e) Wi
  have hsub : (specCov volume (C.x n) (fun ω => g ω * P.f0 ω) + (C.nv n u - σ0sq) •
      (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ)).submatrix e e =
      specCov volume (xd n ∘ e) (fun ω => g ω * P.f0 ω) + (C.nv n u - σ0sq) • 1 := by
    ext i j
    simp only [Matrix.submatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      specCov, Function.comp]
    erw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have : e i ≠ e j := fun h => hij (he h)
      simp only [this, hij, ite_false]
      rfl
  rw [hX, hsub, hl2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rfl

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
/-- **The field part of (ID1) with a fixed constant for the general family** (`affL2RepNat_trE_ge_fixed`):
`κ{(1−η)(∫_{ρ≤|ω|≤K'}(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr(Eₙ(u)²)` whenever the sub-design image of
`X = Σₙ(u) − Σₙ(0)` satisfies the Rayleigh clause with `c + g'`, `d_k ≤ ε'm(k)`. -/
theorem repG_trE_ge_fixed_52u (hii : GaussianLean.Taper.SlowVar P.f0) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {Lc : ℝ} (hLc : 0 < Lc) (hsupp : Function.support χ ⊆ cube c0 Lc) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ} (haτ : 2 * P.β0 + (d : ℝ) / 2 ≤ aτ) (CsE CN : ℝ) :
    let C := P.noisyCov L K xd Δ hΔ σ0sq hσ
    ∃ κc Cb Cc ρ₁ : ℝ, 0 < κc ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (u : Fin (q + 1) → ℝ)
      (k : ℕ) (e : Fin k → Fin (C.K n)), Function.Injective e → ∀ (W Wi : Matrix (Fin k) (Fin k) ℝ),
      Wi * W = 1 → W * Wi = 1 → W * Wᵀ = specCov volume (C.x n ∘ e) P.f0 →
      ∀ (M' : ℕ) (ρ Kb R : ℝ), 0 ≤ R → max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1) ≤ ρ →
      ∀ (v : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → Fin k → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → (Fin k ⊕ Fin M') → ℂ) (εN εU : ℝ),
      (∀ i, star (v i) ⬝ᵥ v i = 1) →
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT P.f0 χ (lat Lc i.1) (lat Lc l.1)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → ℂ,
        (star (∑ i, c i • ((Sum.elim (v i) 0 : Fin k ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (v i) 0 : Fin k ⊕ Fin M' → ℂ) - ut i))).re ≤ εU ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → ℂ,
        (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v i)) ⬝ᵥ
          (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εN → εN ≤ CN → 0 ≤ εU → εU ≤ 1 →
      ∀ (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / Lc) ρ Kb) g' m o CsE →
      (∀ k ∈ latK d (2 * Real.pi / Lc) ρ Kb, dk k ≤ ε' * m k) →
      (∀ i, |(star (v i) ⬝ᵥ ((Wi * (C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0).submatrix e e * Wiᵀ).map
          (fun x : ℝ => (x : ℂ)) *ᵥ v i)).re - (c + g' (lcPt d (2 * Real.pi / Lc) i.1))| ≤
        ekC P.f0 χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / Lc) i.1) + dk (lcPt d (2 * Real.pi / Lc) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      κc * ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        ((P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).E n u *
          (P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs).E n u).trace := by
  intro C
  obtain ⟨κ', Cb, Cc, ρ₁, hκ, hCb, hCc, hT⟩ := C.noisy_trace_lower_fixed (P.noisy_F_zero L K xd _ _ σ0sq hσ)
    P.densityRatio_f0 hii hχ hne c0 hLc hsupp hB haτ CsE CN
  refine ⟨κ', Cb, Cc, ρ₁, hκ, hCb, hCc, fun n u => ?_⟩
  have hX : (C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0)ᵀ = C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0 := by
    rw [Matrix.transpose_sub]
    have h1 := (C.Sig_pd n (WithLp.toLp 2 u) C.η0).isHermitian.eq
    have h0 := (C.Sig_pd n 0 C.η0).isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h0
    rw [h1, h0]
  have hT' := P.repG_trE_eq_52u D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs n (WithLp.toLp 2 u)
  rw [hT']
  exact hT n _ hX


end NlBetaFamily

end MLEJets.NlBeta
