import MLEJets.NlBetaAffID2Four
import MLEJets.NlBetaAffTrUpK

/-!
# The derivative field of `affModelK` on `P2near(1, L, 4, box)`: the moment bound of the `(c)` input `hder`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID2) and `TailHSBody`(c). For `u` in the near region, the field part
of `∂_{v}Σₙ(u)` is `Σ[e^{s}∂ᵥs·f₀]` with `s = Δ₀u₀ + Δ₁u₁ℓ`, `ℓ = 2Lₙ − log(a + |ω|²)`, `∂ᵥs = Δ₀v₀ + Δ₁v₁ℓ`. Since
`(e^{s}(w₀ + w₁ℓ))² ≤ e^{2B₀}(|w₀| + M|w₁|)²m²e^{2M|v₁|m}` (the envelope of `expm1_sq_le_env`), the moment
`logEnv_sq_exp_moment` (`Λ = 8M`) bounds it exactly as in `affID2_at4`.

* `P2CovData.trace_spec_sq_le` (general): `tr(G⁻¹Σ[X]G⁻¹Σ[X]) ≤ ∫g²k^ε_Tf₀` for any `X = g f₀`, `g²f₀ ∈ L¹`
  (`trace_field_sq_le` without the covariance difference);
* `expmul_sq_le_env`: the pointwise envelope;
* **`affDer_at4`**: `tr(G⁻¹XG⁻¹X) ≤ e^{2B₀}·2(w₀² + M²w₁²)·C_m N^d` for `X = Σ[e^{s}(w₀ + w₁ℓ)f₀]`;
* **`affDer_near4`**: `tr(G⁻¹X_vG⁻¹X_v) ≤ C₂(v₀² + v₁²)` uniformly on `P2near(1, L, 4, box)` (natural norming
  `Δⱼ²N^d ≤ C₁`);
* **`affDerSig_near4`**: with the noise part, `tr(G⁻¹A_vG⁻¹A_v) ≤ C₃‖v‖²` for the whole `∂ᵥΣₙ(u)`.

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

/-- **The trace step for any field `X = g f₀`**: `tr(G⁻¹Σ[X]G⁻¹Σ[X]) ≤ ∫ g² k^ε_T f₀`, `g²f₀ ∈ L¹`
(as `trace_field_sq_le`, which is the case `X = f_u − f₀`). -/
theorem trace_spec_sq_le (n : ℕ) {f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF0 : C.F n 0 C.η0 = f0) (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hgm : Measurable g) {X : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ ω, X ω = g ω * f0 ω) (hg2 : Integrable (fun ω => g ω ^ 2 * f0 ω)) :
    ((C.Sig n 0 C.η0)⁻¹ * specCov volume (C.x n) X * (C.Sig n 0 C.η0)⁻¹ * specCov volume (C.x n) X).trace ≤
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
  have hX : X = fun ω => g ω * f0 ω := funext hg
  have hdS : (C.whitenSqrt n)⁻¹ * specCov volume (C.x n) X *
      (C.whitenSqrt n)⁻¹ᵀ =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
        (Sum.elim (fun p => g p.1) fun _ => 0) := by
    rw [l2Mat_noisyBasisN (fun ω => (hpos ω).le) hfm hgm.aestronglyMeasurable hsf (C.x n) _ C.σ0sq_pos.le 0, hX,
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
open scoped ENNReal Matrix InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The pointwise envelope of `e^{s}(w₀ + w₁ℓ)`**: for `|s| ≤ |v₀| + M|v₁|m`, `|ℓ| ≤ Mm`, `|v₀| ≤ B₀`, `m ≥ 1`,
`(e^{s}(w₀ + w₁ℓ))² ≤ e^{2B₀}(|w₀| + M|w₁|)²·m²e^{2M|v₁|m}`. -/
lemma expmul_sq_le_env {s ℓ v0 v1 w0 w1 M m B0 : ℝ} (hM : 0 ≤ M) (hm : 1 ≤ m) (hv0 : |v0| ≤ B0)
    (hs : |s| ≤ |v0| + M * |v1| * m) (hℓ : |ℓ| ≤ M * m) :
    (Real.exp s * (w0 + w1 * ℓ)) ^ 2 ≤
      Real.exp (2 * B0) * (|w0| + M * |w1|) ^ 2 * (m ^ 2 * Real.exp (2 * M * |v1| * m)) := by
  have hm0 : 0 ≤ m := by linarith
  have hw : |w0 + w1 * ℓ| ≤ (|w0| + M * |w1|) * m := by
    have h1 : |w1 * ℓ| ≤ |w1| * (M * m) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hℓ (abs_nonneg _)
    have h2 : |w0| ≤ |w0| * m := le_mul_of_one_le_right (abs_nonneg _) hm
    have := abs_add_le w0 (w1 * ℓ)
    nlinarith [abs_nonneg w1]
  have he : Real.exp s ^ 2 ≤ Real.exp (2 * B0) * Real.exp (2 * M * |v1| * m) := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have := le_abs_self s
    nlinarith
  have hw2 : (w0 + w1 * ℓ) ^ 2 ≤ ((|w0| + M * |w1|) * m) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  calc (Real.exp s * (w0 + w1 * ℓ)) ^ 2 = Real.exp s ^ 2 * (w0 + w1 * ℓ) ^ 2 := by ring
    _ ≤ (Real.exp (2 * B0) * Real.exp (2 * M * |v1| * m)) * ((|w0| + M * |w1|) * m) ^ 2 :=
        mul_le_mul he hw2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1600000 in
/-- **The derivative field at a fixed `n`, `|v₁|Lₙ ≤ 4`** (`affID2_at4` with `e^{s}(w₀ + w₁ℓ)` in place of
`e^{s} − 1`): for `s = v₀ + v₁ℓ`, `ℓ = 2Lₙ − log(a + |ω|²)`, `X = Σ[e^{s}(w₀ + w₁ℓ)f₀]`,
`tr(G⁻¹XG⁻¹X) ≤ e^{2B₀}·2(w₀² + M²w₁²)·C_m N^d`. With `vⱼ = Δₙⱼuⱼ`, `wⱼ = Δₙⱼv'ⱼ` this is the field part of
`∂_{v'}Σₙ(u)` (`∂_{v'}f_u = e^{s}(w₀ + w₁ℓ)f₀`). -/
theorem affDer_at4 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (n : ℕ) (v0 v1 w0 w1 B0 : ℝ), 1 ≤ K n → |v0| ≤ B0 → |v1| * L n ≤ 4 →
      2 * max (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).Cβ 2 * |v1| ≤ β0 - d / 2 →
      (((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp (v0 + v1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (w0 + w1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω) *
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp (v0 + v1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (w0 + w1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω)).trace ≤
        Real.exp (2 * B0) * (2 * (w0 ^ 2 + max (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).Cβ 2 ^ 2 * w1 ^ 2)) *
          (Cm * noiseFreq β0 (K n) ^ (d : ℝ)) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
  set M := max P.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  have hfr : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd' : 1 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hd
  have hPβ : P.β0 = β0 := rfl
  have hβ : (finrank ℝ E : ℝ) < 2 * β0 := by rw [hfr, ← hPβ]; exact P.dim_lt
  have hc := P.c0_pos
  have hCP := P.C0_pos
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  set C₀' := max C₀ P.C0
  set CA' := max (P.C0 / σ0sq) P.C0
  obtain ⟨Cm, hCm⟩ := logEnv_sq_exp_moment (volume : Measure E) hd' hβ (C₀ := C₀') (CA := CA') (Λ := 8 * M)
    (le_max_of_le_left hC₀) (le_max_of_le_right hCP.le)
  refine ⟨max Cm 0, le_max_right _ _, fun n v0 v1 w0 w1 B0 hK hv0 hv1L hδ => ?_⟩
  set Δ := P.natΔ L K xd σ0sq
  set N := noiseFreq β0 (K n)
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hK
  have hβ0 : 0 < β0 := by
    have h1 := P.dim_lt
    rw [hPβ] at h1
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hN0 : 0 < N := by linarith
  have hNpow : N ^ (2 * β0) = K n := by
    simp only [N, noiseFreq]
    rw [← Real.rpow_mul (by positivity)]
    rw [show 1 / (2 * β0) * (2 * β0) = 1 by field_simp, Real.rpow_one]
  have hLn : L n = Real.log N := by rw [hL n]; rfl
  have hLn0 : 0 ≤ L n := by rw [hLn]; exact Real.log_nonneg hN1
  -- the symbol
  set s : E → ℝ := fun ω => v0 + v1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))
  set ℓ : E → ℝ := fun ω => 2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)
  set g : E → ℝ := fun ω => Real.exp (s ω) * (w0 + w1 * ℓ ω)
  have hsm : Measurable s := by
    simp only [s]; fun_prop
  have hℓm : Measurable ℓ := by
    simp only [ℓ]; fun_prop
  have hgm : Measurable g := (hsm.exp).mul ((hℓm.const_mul w1).const_add w0)
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hF0 : C.F n 0 C.η0 = P.f0 := P.noisy_F_zero L K xd _ _ σ0sq hσ n
  -- the envelope
  set m : E → ℝ := fun ω => lamE N⁻¹ ω
  set δ := 2 * M * |v1|
  have hm1 : ∀ ω, 1 ≤ m ω := fun ω => one_le_lamE _ ω
  have hℓb : ∀ ω, |ℓ ω| ≤ M * m ω := fun ω => link_centred_β_env a ha hdm hmβ τ0 η0 L K hL n hK ω
  have hsb : ∀ ω, |s ω| ≤ |v0| + M * |v1| * m ω := fun ω => by
    have henv := link_centred_β_env a ha hdm hmβ τ0 η0 L K hL n hK ω
    simp only [s]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    calc |v1| * |2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)| ≤ |v1| * (M * m ω) :=
          mul_le_mul_of_nonneg_left henv (abs_nonneg _)
      _ = M * |v1| * m ω := by ring
  have hgpt : ∀ ω, g ω ^ 2 ≤ Real.exp (2 * B0) * (|w0| + M * |w1|) ^ 2 * (m ω ^ 2 * Real.exp (δ * m ω)) :=
    fun ω => by
      have := expmul_sq_le_env hM (hm1 ω) hv0 (hsb ω) (hℓb ω) (w0 := w0) (w1 := w1)
      simpa only [δ, mul_assoc] using this
  have hδ0 : 0 ≤ δ := by positivity
  have hδβ : δ ≤ β0 - (finrank ℝ E : ℝ) / 2 := by rw [hfr]; simpa only [δ] using hδ
  have hδΛ : δ * Real.log N ≤ 8 * M := by
    rw [← hLn]
    calc δ * L n = 2 * M * (|v1| * L n) := by simp only [δ]; ring
      _ ≤ 2 * M * 4 := mul_le_mul_of_nonneg_left hv1L (by positivity)
      _ = 8 * M := by ring
  have hlm : Measurable m := by
    have hc : Continuous (fun ω : E => lamE N⁻¹ ω ^ 2) := continuous_lamE_sq (inv_pos.2 hN0)
    have := hc.measurable
    have h2 : m = fun ω => Real.sqrt (lamE N⁻¹ ω ^ 2) := by
      funext ω; rw [Real.sqrt_sq (by linarith [one_le_lamE N⁻¹ ω])]
    rw [h2]; exact this.sqrt
  set Q := Real.exp (2 * B0) * (|w0| + M * |w1|) ^ 2
  have hQ : 0 ≤ Q := by positivity
  have hQ2 : Q ≤ Real.exp (2 * B0) * (2 * (w0 ^ 2 + M ^ 2 * w1 ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have : (M * |w1|) ^ 2 = M ^ 2 * w1 ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (|w0| - M * |w1|), sq_abs w0]
  have hpow : (1 + ‖(0 : E)‖) = 1 := by simp
  have hrp1 : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * β0)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  -- `g²f₀ ∈ L¹` (the moment lemma for the density `f₀`)
  have hfC : ∀ ω, P.f0 ω ≤ C₀' := fun ω =>
    ((P.hi ω).trans (mul_le_of_le_one_right hCP.le (hrp1 ω))).trans (le_max_right _ _)
  have hfA : ∀ ω, P.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * β0)) := fun ω => P.hi ω
  have hAf : P.C0 ≤ CA' * N ^ (2 * β0) := by
    rw [hNpow]
    calc P.C0 ≤ CA' := le_max_right _ _
      _ ≤ CA' * K n := le_mul_of_one_le_right (le_max_of_le_right hCP.le) hKn
  have hmf := hCm P.f0 N P.C0 δ P.f0_meas (fun ω => (hf0 ω).le) hN1 hAf hδ0 hδβ hδΛ hfC hfA
  set h : E → ℝ := fun ω => m ω ^ 2 * Real.exp (δ * m ω) * P.f0 ω
  have hhm : Measurable h := ((hlm.pow_const 2).mul ((hlm.const_mul δ).exp)).mul P.f0_meas
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω => mul_nonneg (by positivity) (hf0 ω).le
  have hhi : Integrable h := by
    have hi := integrable_toReal_of_lintegral_ne_top (μ := volume)
      (f := fun ω => ENNReal.ofReal (h ω)) (ENNReal.measurable_ofReal.comp hhm).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmf)
    refine hi.congr (Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_ofReal (hh0 ω)]
  have hg2 : Integrable (fun ω => g ω ^ 2 * P.f0 ω) := by
    refine (hhi.const_mul Q).mono' ((hgm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc g ω ^ 2 * P.f0 ω ≤ Q * (m ω ^ 2 * Real.exp (δ * m ω)) * P.f0 ω :=
          mul_le_mul_of_nonneg_right (hgpt ω) (hf0 ω).le
      _ = Q * h ω := by simp only [h]; ring
  -- the trace step
  have htr := P2CovData.trace_spec_sq_le (C := C) n hF0 hf0 P.f0_meas hgm
    (X := fun ω => g ω * P.f0 ω) (fun ω => rfl) hg2
  refine htr.trans ?_
  -- the noisy design density
  set k : E → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [NlBetaFamily.f0]; rw [P.even]
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (xd n) P.f0_meas σ0sq
  have hkC : ∀ ω, k ω ≤ C₀' := fun ω => by
    have h1 := (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
    exact ((ENNReal.ofReal_le_ofReal_iff hC₀).1 h1).trans (le_max_left _ _)
  set Aₙ := (K n : ℝ) * P.C0 / σ0sq
  have hkA : ∀ ω, k ω ≤ Aₙ * (1 + ‖ω‖) ^ (-(2 * β0)) := fun ω => by
    refine (gramDensEps_le_noise (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ ω).trans ?_
    have := P.hi ω
    simp only [Aₙ]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hAk : Aₙ ≤ CA' * N ^ (2 * β0) := by
    rw [hNpow]
    calc Aₙ = P.C0 / σ0sq * K n := by simp only [Aₙ]; ring
      _ ≤ CA' * K n := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hmk := hCm k N Aₙ δ hkm hk0 hN1 hAk hδ0 hδβ hδΛ hkC hkA
  rw [hfr] at hmk
  have hCx : C.x n = xd n := rfl
  have hCs : C.σ0sq = σ0sq := rfl
  rw [hCx, hCs]
  -- `∫ g²k ≤ Q·∫ m²e^{δm}k ≤ Q·Cm N^d`
  have hint : ∫ ω, g ω ^ 2 * k ω ≤ Q * (max Cm 0 * N ^ (d : ℝ)) := by
    have hlin : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2 * k ω) ≤ ENNReal.ofReal (Q * (max Cm 0 * N ^ (d : ℝ))) := by
      calc ∫⁻ ω, ENNReal.ofReal (g ω ^ 2 * k ω)
          ≤ ∫⁻ ω, ENNReal.ofReal Q * ENNReal.ofReal (m ω ^ 2 * Real.exp (δ * m ω) * k ω) := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_mul hQ]
            refine ENNReal.ofReal_le_ofReal ?_
            calc g ω ^ 2 * k ω ≤ Q * (m ω ^ 2 * Real.exp (δ * m ω)) * k ω :=
                  mul_le_mul_of_nonneg_right (hgpt ω) (hk0 ω)
              _ = _ := by ring
        _ = ENNReal.ofReal Q * ∫⁻ ω, ENNReal.ofReal (m ω ^ 2 * Real.exp (δ * m ω) * k ω) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (((hlm.pow_const 2).mul ((hlm.const_mul δ).exp)).mul hkm))
        _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (Cm * N ^ (d : ℝ)) := by gcongr
        _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (max Cm 0 * N ^ (d : ℝ)) := by
            gcongr; exact le_max_left _ _
        _ = _ := by rw [← ENNReal.ofReal_mul hQ]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
      ((hgm.pow_const 2).mul hkm).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  refine hint.trans ?_
  exact mul_le_mul_of_nonneg_right hQ2 (by positivity)


set_option maxHeartbeats 1600000 in
/-- **The field part of `∂ᵥΣₙ(u)` on `P2near(1, L, 4, box)`, uniformly** (as `affID2_near4`, through
`affDer_at4`): there is `C₂ ≥ 0` with `tr(G⁻¹X_vG⁻¹X_v) ≤ C₂(v₀² + v₁²)` eventually, for every `u` in
`P2near(1, L, 4, box)` and every direction `v`, where `X_v = Σ[e^{s}(Δ₀v₀ + Δ₁v₁ℓ)f₀]`, `s = Δ₀u₀ + Δ₁u₁ℓ`. -/
theorem affDer_near4 (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      ∀ v : Fin (2 + 1) → ℝ,
      (((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 + (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 + (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω) *
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 + (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 + (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω)).trace ≤ C₂ * (v 0 ^ 2 + v 1 ^ 2) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set M := max P.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  have hPβ : P.β0 = β0 := rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdl : (d : ℝ) < 2 * β0 := by rw [← hPβ]; exact P.dim_lt
  have hβ0 : 0 < β0 := by linarith
  obtain ⟨Cm, hCm0, hat⟩ := affDer_at4 a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hxD
  obtain ⟨⟨c₁, C₁, hc₁, hord⟩, -⟩ := linkNlBeta_natΔ_orders a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  set C₁' := max C₁ 0
  refine ⟨Real.exp (2 * B 0) * 2 * (1 + M ^ 2) * Cm * C₁', by positivity, ?_⟩
  have hLT := tendsto_L_of_K hβ0 hL hK
  have hgap : 0 < (β0 - βm) / 2 := by linarith
  have hgap2 : 0 < β0 - d / 2 := by linarith
  filter_upwards [hK.eventually_ge_atTop 1, hord, hLT.eventually_gt_atTop 0,
    hLT.eventually_ge_atTop (4 / ((β0 - βm) / 2)), hLT.eventually_ge_atTop (8 * M / (β0 - d / 2))]
    with n hK1 hordn hL0 hLg hLδ u hu v
  set Δ := P.natΔ L K xd σ0sq
  have hbox : ∀ i, |Δ n i * u i| ≤ B i := hu.1
  have hnear : |Δ n 1 * u 1| < 4 / L n := hu.2
  set v1 := Δ n 1 * u 1
  have hv1L : |v1| * L n ≤ 4 := by
    have := (lt_div_iff₀ hL0).1 hnear; linarith
  have hδ : 2 * M * |v1| ≤ β0 - d / 2 := by
    have h4 : 8 * M / L n ≤ β0 - d / 2 := by
      rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hgap2] at hLδ; linarith
    have : 2 * M * |v1| ≤ 2 * M * (4 / L n) := mul_le_mul_of_nonneg_left hnear.le (by positivity)
    calc 2 * M * |v1| ≤ 2 * M * (4 / L n) := this
      _ = 8 * M / L n := by ring
      _ ≤ _ := h4
  have h := hat n (Δ n 0 * u 0) v1 (Δ n 0 * v 0) (Δ n 1 * v 1) (B 0) hK1 (hbox 0) hv1L hδ
  refine h.trans ?_
  set N := noiseFreq β0 (K n)
  have hNd : N ^ (d : ℝ) = N ^ d := Real.rpow_natCast N d
  rw [hNd]
  have hN0 : 0 ≤ N ^ d := by
    have : 0 < N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < K n by omega)) _
    positivity
  have o0 : (Δ n 0 * v 0) ^ 2 * N ^ d ≤ C₁' * v 0 ^ 2 := by
    have := (hordn 0).2
    have e : (Δ n 0 * v 0) ^ 2 * N ^ d = (Δ n (Fin.castSucc 0) ^ 2 * N ^ d) * v 0 ^ 2 := by
      rw [show (Fin.castSucc (0 : Fin 2) : Fin (2 + 1)) = 0 from rfl]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sq_nonneg _)
  have o1 : (Δ n 1 * v 1) ^ 2 * N ^ d ≤ C₁' * v 1 ^ 2 := by
    have := (hordn 1).2
    have e : (Δ n 1 * v 1) ^ 2 * N ^ d = (Δ n (Fin.castSucc 1) ^ 2 * N ^ d) * v 1 ^ 2 := by
      rw [show (Fin.castSucc (1 : Fin 2) : Fin (2 + 1)) = 1 from rfl]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sq_nonneg _)
  have hC1 : 0 ≤ C₁' := le_max_right _ _
  have hE := (Real.exp_pos (2 * B 0)).le
  calc Real.exp (2 * B 0) * (2 * ((Δ n 0 * v 0) ^ 2 + M ^ 2 * (Δ n 1 * v 1) ^ 2)) * (Cm * N ^ d)
      = Real.exp (2 * B 0) * 2 * Cm * ((Δ n 0 * v 0) ^ 2 * N ^ d + M ^ 2 * ((Δ n 1 * v 1) ^ 2 * N ^ d)) := by ring
    _ ≤ Real.exp (2 * B 0) * 2 * Cm * (C₁' * v 0 ^ 2 + M ^ 2 * (C₁' * v 1 ^ 2)) := by
        gcongr
    _ ≤ Real.exp (2 * B 0) * 2 * (1 + M ^ 2) * Cm * C₁' * (v 0 ^ 2 + v 1 ^ 2) := by
        have hX : 0 ≤ Real.exp (2 * B 0) * 2 * Cm * C₁' := by positivity
        have : C₁' * v 0 ^ 2 + M ^ 2 * (C₁' * v 1 ^ 2) ≤ C₁' * ((1 + M ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by
          have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1); have hm2 := sq_nonneg M
          have : v 0 ^ 2 + M ^ 2 * v 1 ^ 2 ≤ (1 + M ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by nlinarith
          nlinarith
        calc Real.exp (2 * B 0) * 2 * Cm * (C₁' * v 0 ^ 2 + M ^ 2 * (C₁' * v 1 ^ 2))
            ≤ Real.exp (2 * B 0) * 2 * Cm * (C₁' * ((1 + M ^ 2) * (v 0 ^ 2 + v 1 ^ 2))) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **`∂ᵥΣₙ(u)` on `P2near(1, L, 4, box)`, uniformly** (field part `affDer_near4`, noise part
`∂ᵥt = Δₑvₑe^{Δₑuₑ/σ₀²}` with `Δₑ²tr(G⁻²) = 2`, combined by `trace_inv_sq_add_le` with `δ = 1`): there is `C₃ ≥ 0`
with `tr(G⁻¹A_vG⁻¹A_v) ≤ C₃‖v‖²` eventually, for every `u` in `P2near(1, L, 4, box)` and every `v`, where
`A_v = Σ[e^{s}(Δ₀v₀ + Δ₁v₁ℓ)f₀] + Δₑvₑe^{Δₑuₑ/σ₀²}·I`. -/
theorem affDerSig_near4 (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      ∀ v : Fin (2 + 1) → ℝ,
      (((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ * (specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 + (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 + (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω) +
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * v 2 * Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq)) • (1 : Matrix _ _ ℝ)) *
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ * (specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 + (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 + (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
            (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω) +
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * v 2 * Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq)) • (1 : Matrix _ _ ℝ))).trace ≤ C₃ * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
  set T2 := B 2 / σ0sq
  obtain ⟨C₂, hC₂, h⟩ := affDer_near4 a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    (B := B)
  refine ⟨2 * C₂ + 4 * Real.exp (2 * T2), by positivity, ?_⟩
  filter_upwards [h, hK.eventually_gt_atTop 0] with n hn hKn u hu v
  have hG : (C.Sig n 0 η0).PosDef := C.Sig_pd n 0 C.η0
  set X := specCov volume (C.x n) (fun ω => Real.exp (P.natΔ L K xd σ0sq n 0 * u 0 +
      P.natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
    (P.natΔ L K xd σ0sq n 0 * v 0 + P.natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
    P.f0 ω) with hXdef
  have hXs : Xᵀ = X := specCov_symm (μ := volume) (C.x n) _
  set t := P.natΔ L K xd σ0sq n 2 * v 2 * Real.exp (P.natΔ L K xd σ0sq n 2 * u 2 / σ0sq)
  have hB : (t • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ))ᵀ = t • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hadd := trace_inv_sq_add_le hG hXs hB one_pos
  have e2 : ((C.Sig n 0 η0)⁻¹ * (t • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ)) * (C.Sig n 0 η0)⁻¹ *
      (t • 1)).trace = t ^ 2 * ((C.Sig n 0 η0)⁻¹ * (C.Sig n 0 η0)⁻¹).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e2] at hadd
  have hY := hn u hu v
  have hΔ := P.natΔ_last_sq_mul_trace_inv_sq L K xd σ0sq hσ n hKn
  set Δe := P.natΔ L K xd σ0sq n 2
  have hΔe : Δe = P.natΔ L K xd σ0sq n (Fin.last 2) := rfl
  rw [← hΔe] at hΔ
  set τr := ((C.Sig n 0 η0)⁻¹ * (C.Sig n 0 η0)⁻¹).trace
  have hΔ' : Δe ^ 2 * τr = 2 := hΔ
  have hτ0 : 0 ≤ τr := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg Δe]
  have hs : Δe * u 2 / σ0sq ≤ T2 := by
    have h2 : |Δe * u 2| ≤ B 2 := hu.1 2
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans h2) hσ.le
  have hex : Real.exp (Δe * u 2 / σ0sq) ^ 2 ≤ Real.exp (2 * T2) := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hN : t ^ 2 * τr ≤ 2 * Real.exp (2 * T2) * v 2 ^ 2 := by
    calc t ^ 2 * τr = Real.exp (Δe * u 2 / σ0sq) ^ 2 * v 2 ^ 2 * (Δe ^ 2 * τr) := by simp only [t]; ring
      _ = 2 * (Real.exp (Δe * u 2 / σ0sq) ^ 2 * v 2 ^ 2) := by rw [hΔ']; ring
      _ ≤ 2 * (Real.exp (2 * T2) * v 2 ^ 2) := by gcongr
      _ = _ := by ring
  have hE0 : 0 ≤ Real.exp (2 * T2) := (Real.exp_pos _).le
  have hY' : (1 + 1) * ((C.Sig n 0 η0)⁻¹ * X * (C.Sig n 0 η0)⁻¹ * X).trace ≤ 2 * (C₂ * (v 0 ^ 2 + v 1 ^ 2)) := by
    norm_num; exact hY
  have hN' : (1 + (1 : ℝ)⁻¹) * (t ^ 2 * τr) ≤ 2 * (2 * Real.exp (2 * T2) * v 2 ^ 2) := by
    norm_num; linarith
  calc _ ≤ _ := hadd
    _ ≤ 2 * (C₂ * (v 0 ^ 2 + v 1 ^ 2)) + 2 * (2 * Real.exp (2 * T2) * v 2 ^ 2) := add_le_add hY' hN'
    _ ≤ (2 * C₂ + 4 * Real.exp (2 * T2)) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
        nlinarith [mul_nonneg hC₂ (sq_nonneg (v 2)), mul_nonneg hE0 (sq_nonneg (v 0)),
          mul_nonneg hE0 (sq_nonneg (v 1))]


set_option maxHeartbeats 1600000 in
/-- **The moment envelope is integrable at each `n`**: `m²e^{δm}f₀ ∈ L¹` for `m = λ_{N⁻¹}`, `0 ≤ δ ≤ β₀ − d/2`,
`δLₙ ≤ 8M` (`logEnv_sq_exp_moment`, as in `affID2_at4`). -/
theorem affEnv_moment_int (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∀ (n : ℕ) (δ : ℝ), 1 ≤ K n → 0 ≤ δ → δ ≤ β0 - d / 2 →
      δ * L n ≤ 8 * max (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).Cβ 2 →
      Integrable (fun ω : E => lamE (noiseFreq β0 (K n))⁻¹ ω ^ 2 *
        Real.exp (δ * lamE (noiseFreq β0 (K n))⁻¹ ω) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set M := max P.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  have hfr : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd' : 1 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hd
  have hPβ : P.β0 = β0 := rfl
  have hβ : (finrank ℝ E : ℝ) < 2 * β0 := by rw [hfr, ← hPβ]; exact P.dim_lt
  have hc := P.c0_pos
  have hCP := P.C0_pos
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  set C₀' := max C₀ P.C0
  set CA' := max (P.C0 / σ0sq) P.C0
  obtain ⟨Cm, hCm⟩ := logEnv_sq_exp_moment (volume : Measure E) hd' hβ (C₀ := C₀') (CA := CA') (Λ := 8 * M)
    (le_max_of_le_left hC₀) (le_max_of_le_right hCP.le)
  intro n δ hK hδ0 hδβ' hδL
  set N := noiseFreq β0 (K n)
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hK
  have hβ0 : 0 < β0 := by
    have h1 := P.dim_lt
    rw [hPβ] at h1
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hN0 : 0 < N := by linarith
  have hNpow : N ^ (2 * β0) = K n := by
    simp only [N, noiseFreq]
    rw [← Real.rpow_mul (by positivity)]
    rw [show 1 / (2 * β0) * (2 * β0) = 1 by field_simp, Real.rpow_one]
  have hLn : L n = Real.log N := by rw [hL n]; rfl
  have hδβ : δ ≤ β0 - (finrank ℝ E : ℝ) / 2 := by rw [hfr]; exact hδβ'
  have hδΛ : δ * Real.log N ≤ 8 * M := by rw [← hLn]; exact hδL
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  set m : E → ℝ := fun ω => lamE N⁻¹ ω
  have hlm : Measurable m := by
    have hc : Continuous (fun ω : E => lamE N⁻¹ ω ^ 2) := continuous_lamE_sq (inv_pos.2 hN0)
    have := hc.measurable
    have h2 : m = fun ω => Real.sqrt (lamE N⁻¹ ω ^ 2) := by
      funext ω; rw [Real.sqrt_sq (by linarith [one_le_lamE N⁻¹ ω])]
    rw [h2]; exact this.sqrt
  have hrp1 : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * β0)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hfC : ∀ ω, P.f0 ω ≤ C₀' := fun ω =>
    ((P.hi ω).trans (mul_le_of_le_one_right hCP.le (hrp1 ω))).trans (le_max_right _ _)
  have hfA : ∀ ω, P.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * β0)) := fun ω => P.hi ω
  have hAf : P.C0 ≤ CA' * N ^ (2 * β0) := by
    rw [hNpow]
    calc P.C0 ≤ CA' := le_max_right _ _
      _ ≤ CA' * K n := le_mul_of_one_le_right (le_max_of_le_right hCP.le) hKn
  have hmf := hCm P.f0 N P.C0 δ P.f0_meas (fun ω => (hf0 ω).le) hN1 hAf hδ0 hδβ hδΛ hfC hfA
  set h : E → ℝ := fun ω => m ω ^ 2 * Real.exp (δ * m ω) * P.f0 ω
  have hhm : Measurable h := ((hlm.pow_const 2).mul ((hlm.const_mul δ).exp)).mul P.f0_meas
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω => mul_nonneg (by positivity) (hf0 ω).le
  have hi := integrable_toReal_of_lintegral_ne_top (μ := volume)
    (f := fun ω => ENNReal.ofReal (h ω)) (ENNReal.measurable_ofReal.comp hhm).aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmf)
  refine hi.congr (Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (hh0 ω)]


set_option maxHeartbeats 1600000 in
/-- **Continuity of the field part of `∂ᵥΣₙ(u)` in `u`** on a set `U` with `|Δ₀u₀| ≤ T₀`, `|Δ₁u₁| ≤ c`,
`Mc ≤ β₀ − d/2`, `McLₙ ≤ 8M` (dominated by `e^{T₀}(|w₀| + M|w₁|)m²e^{Mcm}f₀`, `affEnv_moment_int`). -/
theorem affDerField_contOn (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (hL : ∀ n, L n = Lsc β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (n : ℕ) (hK : 1 ≤ K n) (w0 w1 T0 c : ℝ) (U : Set (Fin (2 + 1) → ℝ))
    (hU : ∀ u ∈ U, |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0 ∧ |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| ≤ c)
    (hc0 : 0 ≤ c) (hcβ : max (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).Cβ 2 * c ≤ β0 - d / 2) (hcL : max (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).Cβ 2 * c * L n ≤ 8 * max (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).Cβ 2)
    (j l : Fin (K n)) :
    ContinuousOn (fun u : Fin (2 + 1) → ℝ => ∫ ω, Real.cos ⟪ω, xd n j - xd n l⟫_ℝ *
      (Real.exp ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 +
          (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
        (w0 + w1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω)) U := by
  set Pf := (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0)
  set M := max Pf.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  set Δ := Pf.natΔ L K xd σ0sq
  set m : E → ℝ := fun ω => lamE (noiseFreq β0 (K n))⁻¹ ω
  set δ := M * c with hδdef
  have hint := affEnv_moment_int a ha hdm hmβ τ0 η0 hd L K hL hD σ0sq hσ n δ hK (by positivity) hcβ hcL
  have hf0 : ∀ ω, 0 < Pf.f0 ω := fun ω => Real.exp_pos _
  have hm1 : ∀ ω, 1 ≤ m ω := fun ω => one_le_lamE _ ω
  set ℓ : E → ℝ := fun ω => 2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)
  have hℓb : ∀ ω, |ℓ ω| ≤ M * m ω := fun ω => link_centred_β_env a ha hdm hmβ τ0 η0 L K hL n hK ω
  have hℓm : Measurable ℓ := by simp only [ℓ]; fun_prop
  refine continuousOn_of_dominated (bound := fun ω => Real.exp T0 * (|w0| + M * |w1|) *
    (m ω ^ 2 * Real.exp (δ * m ω) * Pf.f0 ω)) (fun u _ => ?_) (fun u hu => ?_) (hint.const_mul _) ?_
  · have h1 : Measurable fun ω : E => Real.cos ⟪ω, xd n j - xd n l⟫_ℝ := by fun_prop
    have h2 : Measurable fun ω : E => Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω) * (w0 + w1 * ℓ ω) := by
      fun_prop
    exact (h1.mul (h2.mul Pf.f0_meas)).aestronglyMeasurable
  · refine Eventually.of_forall fun ω => ?_
    obtain ⟨hu0, hu1⟩ := hU u hu
    have hmω := hm1 ω
    have hs : |Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω| ≤ T0 + δ * m ω := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (Δ n 1 * u 1) (ℓ ω)]
      have : |Δ n 1 * u 1| * |ℓ ω| ≤ c * (M * m ω) :=
        mul_le_mul hu1 (hℓb ω) (abs_nonneg _) hc0
      calc |Δ n 0 * u 0| + |Δ n 1 * u 1| * |ℓ ω| ≤ T0 + c * (M * m ω) := add_le_add hu0 this
        _ = T0 + δ * m ω := by rw [hδdef]; ring
    have he : Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω) ≤ Real.exp T0 * Real.exp (δ * m ω) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 ((le_abs_self _).trans hs)
    have hw : |w0 + w1 * ℓ ω| ≤ (|w0| + M * |w1|) * m ω := by
      have h1 : |w1 * ℓ ω| ≤ |w1| * (M * m ω) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hℓb ω) (abs_nonneg _)
      have h2 : |w0| ≤ |w0| * m ω := le_mul_of_one_le_right (abs_nonneg _) hmω
      have := abs_add_le w0 (w1 * ℓ ω)
      nlinarith [abs_nonneg w1]
    have hcos : |Real.cos ⟪ω, xd n j - xd n l⟫_ℝ| ≤ 1 := Real.abs_cos_le_one _
    have hfω := (hf0 ω).le
    have hE0 : 0 ≤ Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω) := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hE0, abs_of_nonneg hfω]
    have hA : 0 ≤ (|w0| + M * |w1|) := by positivity
    have hm2 : m ω ≤ m ω ^ 2 := by nlinarith
    calc |Real.cos ⟪ω, xd n j - xd n l⟫_ℝ| * (Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω) *
          |w0 + w1 * ℓ ω| * Pf.f0 ω)
        ≤ 1 * ((Real.exp T0 * Real.exp (δ * m ω)) * ((|w0| + M * |w1|) * m ω) * Pf.f0 ω) := by
          gcongr
      _ ≤ Real.exp T0 * (|w0| + M * |w1|) * (m ω ^ 2 * Real.exp (δ * m ω) * Pf.f0 ω) := by
          have hX : 0 ≤ Real.exp T0 * (|w0| + M * |w1|) * Real.exp (δ * m ω) * Pf.f0 ω := by positivity
          nlinarith
  · refine Eventually.of_forall fun ω => ?_
    exact (by fun_prop : Continuous fun u : Fin (2 + 1) → ℝ => Real.cos ⟪ω, xd n j - xd n l⟫_ℝ *
      (Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω) * (w0 + w1 * ℓ ω) * Pf.f0 ω)).continuousOn

end MLEJets.NlBeta
