import MLEJets.NlBetaAffTrFixed
import MLEJets.NlBetaAffExpOscNeg
import MLEJets.NlBetaAffSymb
import MLEJets.Constr2NoiseLog

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the sub-design image of `X = Σₙ(u) − Σₙ(0)` and its Rayleigh clause

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1) by `prop:kl-ID`(c): on the sub-design `T'`,
`X_{T'} = Σ_{T'}[(e^{s} − 1)f₀] + (σ_ε²(u) − σ₀²)I`, `s = v₀ + v₁(2Lₙ − log(a+|ω|²))`, `v = (Δ₀u₀, Δ₁u₁)`.

* `affG`: the field symbol `e^{s} − 1`; `affG_meas`, `affG_even`.
* `specCov_submatrix`: `Σ_x[w]` restricted to `e` is `Σ_{x∘e}[w]`.
* `rayleigh_shift_le`: an error bound on `Re⟨uᵢ,Auᵢ⟩` survives the noise shift `tW⁻¹W⁻ᵀ` with `+|t|ε_N²`.
* **`aff_subX_eq`**: `W⁻¹X_{T'}W⁻ᵀ = l2Mat(csBasis f₀ (x∘e) W⁻¹)(e^{s} − 1) + (σ_ε²(u) − σ₀²)W⁻¹W⁻ᵀ` for
  `v₁ ≥ −(β₀−β_m)/2` (`affNlBeta_ratio`, `specCov_sub'`, `l2Mat_csBasis`).
* **`aff_subX_rayleigh`**: the Rayleigh clause of `affL2RepNat_trE_ge_fixed` with `c + g' = e^{s} − 1` and
  `d_k = ϵ·B_k + |t|ε_N²`, from the `g₂` clause of `constr2_mixed_concrete_pow` (`link_expm1_logWpow`) and the noise
  bound of Construction 2 (`rayleigh_noise_shift`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
  GaussianLean.L2CosSin MLEJets.QuClose MLEJets.QuCloseC
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The field symbol `e^{v₀ + v₁(2L − log(a+|ω|²))} − 1`. -/
def affG (a v0 v1 Ln : ℝ) (ω : E) : ℝ := Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2))) - 1

lemma affG_meas (a v0 v1 Ln : ℝ) : Measurable (affG (d := d) a v0 v1 Ln) := by
  unfold affG; fun_prop

lemma affG_even (a v0 v1 Ln : ℝ) (ω : E) : affG a v0 v1 Ln (-ω) = affG a v0 v1 Ln ω := by
  simp [affG]

/-- `Σ_x[w]` restricted to an index map `e` is `Σ_{x∘e}[w]`. -/
lemma specCov_submatrix {n k : ℕ} (x : Fin n → E) (e : Fin k → Fin n) (w : E → ℝ) :
    (specCov volume x w).submatrix e e = specCov volume (x ∘ e) w := by
  ext i j; simp [specCov]

/-- An error bound for a Rayleigh quotient survives the noise shift `tW⁻¹W⁻ᵀ`, with `+|t|ε_N²`. -/
lemma rayleigh_shift_le {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (A Wi : Matrix (Fin k) (Fin k) ℝ)
    (t εN y err : ℝ) (u : ι → Fin k → ℂ)
    (hnoise : ∀ c : ι → ℂ, (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)) ⬝ᵥ
      (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) (i : ι)
    (h : |(star (u i) ⬝ᵥ (A.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re - y| ≤ err) :
    |(star (u i) ⬝ᵥ ((A + t • (Wi * Wiᵀ)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re - y| ≤ err + |t| * εN ^ 2 := by
  have h2 := rayleigh_noise_shift A Wi t εN u hnoise i
  have := abs_sub_le (star (u i) ⬝ᵥ ((A + t • (Wi * Wiᵀ)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re
    (star (u i) ⬝ᵥ (A.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re y
  linarith

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The sub-design image of `X = Σₙ(u) − Σₙ(0)` for `affCNat`**:
`W⁻¹X_{T'}W⁻ᵀ = l2Mat(csBasis f₀ (x∘e) W⁻¹)(e^{s} − 1) + (σ_ε²(u) − σ₀²)W⁻¹W⁻ᵀ`. -/
theorem aff_subX_eq (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (2 + 1) → ℝ) {k : ℕ} (e : Fin k → Fin (K n))
    (he : Function.Injective e) (Wi : Matrix (Fin k) (Fin k) ℝ)
    (hv1lo : -((β0 - βm) / 2) ≤ (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) :
    Wi * ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n (WithLp.toLp 2 u) η0 -
        (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0).submatrix e e * Wiᵀ =
      l2Mat (csMeas volume) (csBasis (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (xd n ∘ e) Wi)
          (fun p => affG (a η0) ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0)
            ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) (L n) p.1) +
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).nv n (WithLp.toLp 2 u) - σ0sq) • (Wi * Wiᵀ) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
  set Δ := P.natΔ L K xd σ0sq
  set g : E → ℝ := affG (a η0) (Δ n 0 * u 0) (Δ n 1 * u 1) (L n)
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hF0 : C.F n 0 C.η0 = P.f0 := P.noisy_F_zero L K xd _ _ σ0sq hσ n
  have hFu : ∀ ω, C.F n (WithLp.toLp 2 u) C.η0 ω - C.F n 0 C.η0 ω = g ω * P.f0 ω := fun ω => by
    rw [hF0]
    have hr := affNlBeta_ratio a ha hdm hmβ τ0 η0 L Δ n (WithLp.toLp 2 u) ω hv1lo
    have hFe : C.F n (WithLp.toLp 2 u) C.η0 ω = Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 u)) η0 ω) := rfl
    rw [hFe]
    have hl : linG (Δ n 0) (Δ n 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) (fun i => (WithLp.toLp 2 u) i) =
        Δ n 0 * u 0 + Δ n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)) := by
      simp only [linG]; ring_nf
    rw [hl, div_eq_iff (hf0 ω).ne'] at hr
    simp only [g, affG]
    rw [hr]; ring
  have hgi : Integrable fun ω => g ω * P.f0 ω := by
    have := (C.F_int n (WithLp.toLp 2 u) C.η0).sub (C.F_int n 0 C.η0)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    exact hFu ω
  have hX : C.Sig n (WithLp.toLp 2 u) η0 - C.Sig n 0 η0 =
      specCov volume (C.x n) (fun ω => g ω * P.f0 ω) + (C.nv n (WithLp.toLp 2 u) - σ0sq) • 1 := by
    have hfun : (fun ω => g ω * P.f0 ω) = fun ω => C.F n (WithLp.toLp 2 u) η0 ω - C.F n 0 η0 ω :=
      funext fun ω => (hFu ω).symm
    rw [hfun, specCov_sub' _ (C.F_int n (WithLp.toLp 2 u) η0) (C.F_int n 0 η0)]
    have h0 : C.nv n 0 = σ0sq := C.nv_zero n
    simp only [P2CovData.Sig]
    rw [h0, sub_smul]
    abel
  have hl2 := l2Mat_csBasis (μ := volume) (fun ω => (hf0 ω).le) P.f0_meas (g := g)
    (affG_meas _ _ _ _).aestronglyMeasurable hgi (xd n ∘ e) Wi
  have hsub : (specCov volume (C.x n) (fun ω => g ω * P.f0 ω) + (C.nv n (WithLp.toLp 2 u) - σ0sq) •
      (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ)).submatrix e e =
      specCov volume (xd n ∘ e) (fun ω => g ω * P.f0 ω) + (C.nv n (WithLp.toLp 2 u) - σ0sq) • 1 := by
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

/-- **The Rayleigh clause of `affL2RepNat_trE_ge_fixed` for the field symbol**: from the `g₂` clause of Construction 2
(weight `Φ^α_k`, rate `ϵ`) and its noise bound, with `c + g' = e^{s} − 1`,
`d_k = ϵB_k + |σ_ε²(u) − σ₀²|ε_N²`, `B_k = max(e^S, e^{s(k)})|v₁|C_ac_a`. -/
theorem aff_subX_rayleigh (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (2 + 1) → ℝ) {k : ℕ} (e : Fin k → Fin (K n))
    (he : Function.Injective e) (Wi : Matrix (Fin k) (Fin k) ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin k → ℂ) (pt : ι → E) (ekf : ι → (E → ℝ) → ℝ) (εN ϵ α : ℝ)
    (hv1lo : -((β0 - βm) / 2) ≤ (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1)
    (hv1α : 2 * |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| ≤ α)
    (hv11 : |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| ≤ 1)
    (hray : ∀ i (g₂ : E → ℝ) (B : ℝ), Measurable g₂ → (∀ ω, g₂ (-ω) = g₂ ω) → 0 ≤ B →
      (∀ ω, |g₂ ω - g₂ (pt i)| ≤ 2 * B * Real.sqrt (logWpow α (pt i) ω)) →
      |(star (v i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0
          (xd n ∘ e) Wi) (fun p => g₂ p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ v i)).re - g₂ (pt i)| ≤
        ekf i g₂ + ϵ * B)
    (hnoise : ∀ c : ι → ℂ, (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v i)) ⬝ᵥ
      (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) (i : ι) :
    |(star (v i) ⬝ᵥ ((Wi * ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n (WithLp.toLp 2 u) η0 -
        (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0).submatrix e e * Wiᵀ).map
          (fun x : ℝ => (x : ℂ)) *ᵥ v i)).re -
        affG (a η0) ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0)
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) (L n) (pt i)| ≤
      ekf i (affG (a η0) ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0)
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) (L n)) +
        (ϵ * (max (Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 +
              (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 *
                (2 * L n - Real.log (a η0))))
            (Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 +
              (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 *
                (2 * L n - Real.log (a η0 + ‖pt i‖ ^ 2)))) *
            |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| *
              maternCa (a η0) * ratioCa (a η0)) +
          |(affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).nv n (WithLp.toLp 2 u) - σ0sq| * εN ^ 2) := by
  rw [aff_subX_eq a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n u e he Wi hv1lo, ← add_assoc]
  refine rayleigh_shift_le _ Wi _ εN _ _ v hnoise i ?_
  have hCa : 0 ≤ maternCa (a η0) := by
    have := abs_nonneg (maternLa (d := d) (a η0) 1 0)
    have := maternLa_abs_le (d := d) (ha η0) one_pos 0
    have := one_le_lamE (1 : ℝ)⁻¹ (0 : E)
    nlinarith
  have hca := one_le_ratioCa (ha η0)
  refine hray i _ _ (affG_meas _ _ _ _) (affG_even _ _ _ _) (by positivity) (fun ω => ?_)
  exact link_expm1_logWpow (ha η0) hv1α hv11 (pt i) ω

end MLEJets.NlBeta
