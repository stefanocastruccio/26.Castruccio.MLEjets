import MLEJets.Bridge.P2CNuisKLHPaper_52c

/-!
# `thm:part2`(c): the Hilbert–Schmidt nuisance bound `hdiff` for the (c) model, `d ≤ 3`

Paper: `supp/part2.tex` l.623–627 (the nuisance bounds of `sec:nuggetlan`, `|∂_η log f| ≤ C w_{γ'}`, `2γ' > d`) and
the proof of `prop:nlkl`, *Envelopes and (ID2)* (`∫ r² dμ ≤ C(Q+1)`, `lem:gdhs`(d)). For the (c) model the nuisance
perturbation of the spectral density is `f_{u,η} − f_{u,η₀} = (ρ_η − 1) f_{u,η₀}`,
`ρ_η = ((a(η₀)+|ω|²)/(a(η)+|ω|²))^{b(β)}`, `|ρ_η − 1| ≤ C(1+|ω|)^{-2}`; on the near region
`f_{u,η₀}/f₀ ≤ C N^δ (1+|ω|)^δ` with `δ L ≤ C`, `δ → 0`. With the bounded noisy design density `k^ε ≤ C₀`
(`christDens_le`) the Hilbert–Schmidt norm is `≤ C∫(1+|ω|)^{-4+δ} dω < ∞` exactly when `d ≤ 3` (the paper's
`2γ' = 4 > d`).

* `P2CovData.trace_specCov_sq_le` (generic): `tr(G⁻¹Σ[g f₀]G⁻¹Σ[g f₀]) ≤ ∫ g² k^ε` for ANY measurable `g` with
  `g²f₀ ∈ L¹` (the pattern of `trace_field_sq_le`, without the requirement that `g f₀` be a `u`-perturbation).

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

/-- **Hilbert–Schmidt bound of a spectral perturbation in the noisy whitening**: `tr(G⁻¹Σ[gf₀]G⁻¹Σ[gf₀]) ≤ ∫ g²k^ε`,
`G = Σₙ(0,η₀)`, for any measurable `g` with `g²f₀ ∈ L¹` (`g` may be unbounded). -/
theorem trace_specCov_sq_le (n : ℕ) {f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF0 : C.F n 0 C.η0 = f0) (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hgm : Measurable g) (hg2 : Integrable (fun ω => g ω ^ 2 * f0 ω)) :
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

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton

/-- `|((A'+x²)/(A+x²))^b − 1| ≤ e^{B̄κ}B̄κ·((1+x)²)⁻¹`, `κ = (a₊ − a₋)/(min(a₋,1)/2)`, for `A, A' ∈ [a₋,a₊]`,
`0 ≤ b ≤ B̄`, `x ≥ 0`. -/
lemma abs_rpow_ratio_sub_one_le {A A' alo ahi b Bb x : ℝ} (halo : 0 < alo) (hA : alo ≤ A ∧ A ≤ ahi)
    (hA' : alo ≤ A' ∧ A' ≤ ahi) (hb : 0 ≤ b) (hbB : b ≤ Bb) (hx : 0 ≤ x) :
    |((A' + x ^ 2) / (A + x ^ 2)) ^ b - 1| ≤
      Real.exp (Bb * ((ahi - alo) / (min alo 1 / 2))) * (Bb * ((ahi - alo) / (min alo 1 / 2))) *
        ((1 + x) ^ 2)⁻¹ := by
  set κ := (ahi - alo) / (min alo 1 / 2) with hκ
  have hm : 0 < min alo 1 / 2 := by have := lt_min halo one_pos; positivity
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith [hA.1, hA.2]) hm.le
  have hu : 0 < A' + x ^ 2 := by have := halo.trans_le hA'.1; positivity
  have hv : 0 < A + x ^ 2 := by have := halo.trans_le hA.1; positivity
  have hw : 0 < (1 + x) ^ 2 := by positivity
  -- the logarithm of the ratio
  have hlog : |Real.log ((A' + x ^ 2) / (A + x ^ 2))| ≤ κ * ((1 + x) ^ 2)⁻¹ := by
    rw [Real.log_div hu.ne' hv.ne']
    refine (MLEJets.NlBeta.abs_log_sub_log_le_div_min hu hv).trans ?_
    have hmin : min alo 1 / 2 * (1 + x) ^ 2 ≤ min (A' + x ^ 2) (A + x ^ 2) := by
      refine le_min ?_ ?_
      · have h1 := (sq_two_sided (halo.trans_le hA'.1) x hx).1
        have : min alo 1 ≤ min A' 1 := min_le_min hA'.1 le_rfl
        nlinarith
      · have h1 := (sq_two_sided (halo.trans_le hA.1) x hx).1
        have : min alo 1 ≤ min A 1 := min_le_min hA.1 le_rfl
        nlinarith
    have hdiff : |A' + x ^ 2 - (A + x ^ 2)| ≤ ahi - alo := by
      rw [show A' + x ^ 2 - (A + x ^ 2) = A' - A by ring, abs_le]
      constructor <;> linarith [hA.1, hA.2, hA'.1, hA'.2]
    calc |A' + x ^ 2 - (A + x ^ 2)| / min (A' + x ^ 2) (A + x ^ 2)
        ≤ (ahi - alo) / (min alo 1 / 2 * (1 + x) ^ 2) :=
          div_le_div₀ (by linarith [hA.1, hA.2]) hdiff (by positivity) hmin
      _ = κ * ((1 + x) ^ 2)⁻¹ := by rw [hκ]; field_simp
  have hw1 : ((1 + x) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  set y := b * Real.log ((A' + x ^ 2) / (A + x ^ 2))
  have hy : |y| ≤ Bb * (κ * ((1 + x) ^ 2)⁻¹) := by
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_mul hbB hlog (abs_nonneg _) (hb.trans hbB)
  have hy1 : |y| ≤ Bb * κ := hy.trans (by
    have : κ * ((1 + x) ^ 2)⁻¹ ≤ κ := mul_le_of_le_one_right hκ0 hw1
    exact mul_le_mul_of_nonneg_left this (hb.trans hbB))
  have he : ((A' + x ^ 2) / (A + x ^ 2)) ^ b = Real.exp y := by
    rw [Real.rpow_def_of_pos (div_pos hu hv), mul_comm]
  rw [he]
  refine (MLEJets.Bridge.abs_exp_sub_one_le_exp_abs y).trans ?_
  calc Real.exp |y| * |y| ≤ Real.exp (Bb * κ) * (Bb * (κ * ((1 + x) ^ 2)⁻¹)) :=
        mul_le_mul (Real.exp_le_exp.2 hy1) hy (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- `e^{δ λ_{N⁻¹}(ω)} ≤ e^δ N^δ (1+|ω|)^δ`, `δ ≥ 0`, `N ≥ 1`. -/
lemma exp_mul_lamE_le {d : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 1 ≤ N) (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp (δ * lamE N⁻¹ ω) ≤ Real.exp δ * N ^ δ * (1 + ‖ω‖) ^ δ := by
  have hN0 : 0 < N := by linarith
  have hx : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hl : lamE N⁻¹ ω ≤ 1 + Real.log N + Real.log (1 + ‖ω‖) := by
    unfold lamE
    have e : Real.log (N⁻¹ * (1 + ‖ω‖)) = Real.log (1 + ‖ω‖) - Real.log N := by
      rw [Real.log_mul (inv_pos.2 hN0).ne' (by linarith), Real.log_inv]; ring
    rw [e]
    have h1 := Real.log_nonneg hN
    have h2 := Real.log_nonneg hx
    have := abs_sub (Real.log (1 + ‖ω‖)) (Real.log N)
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at this
    linarith
  calc Real.exp (δ * lamE N⁻¹ ω) ≤ Real.exp (δ * (1 + Real.log N + Real.log (1 + ‖ω‖))) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hl hδ)
    _ = Real.exp δ * N ^ δ * (1 + ‖ω‖) ^ δ := by
        rw [mul_add, mul_add, Real.exp_add, Real.exp_add, mul_one, Real.rpow_def_of_pos hN0,
          Real.rpow_def_of_pos (by linarith), mul_comm (Real.log N), mul_comm (Real.log (1 + ‖ω‖))]

end MLEJets.NlBeta

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **The Hilbert–Schmidt nuisance bound `hdiff` for the (c) model, `d ≤ 3`**: on the near part of the paper's raw
`Θ × S` and for every `η` with `a(η) ∈ [a₋, a₊]` (`a(η₀)` too), `tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d`, any design with
locations in a bounded set. -/
theorem affModelK_hdiff_52c (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hK : Tendsto K atTop atTop) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    {H : Set (P2Vec r)} {alo ahi : ℝ} (halo : 0 < alo) (haH : ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi)
    (haη0 : alo ≤ a η0 ∧ a η0 ≤ ahi) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H,
      ((Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀) * (Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀)).trace ≤ Cd := by
  intro M Cv U
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hPβ : P.β0 = β0 := rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β0 := by
    have h1 := P.dim_lt
    rw [hPβ] at h1
    linarith
  have hβm0 : 0 < βm := by linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  have hc := P.c0_pos
  have hCP := P.C0_pos
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [NlBetaFamily.f0]; rw [P.even]
  -- constants
  set Mβ := max P.Cβ 2 with hMβ
  have hM : 0 ≤ Mβ := le_max_of_le_right zero_le_two
  set B0 := max |tlo| |thi| + 4 with hB0
  set Bb := Wq.data.b (β0 + 1) with hBb
  have hBb0 : 0 ≤ Bb := (hβm0.trans (Wq.data.lt _)).le
  set κ := (ahi - alo) / (min alo 1 / 2) with hκ
  set κ' := Real.exp (Bb * κ) * (Bb * κ) with hκ'
  set G0 := κ' ^ 2 * Real.exp (2 * B0) * Real.exp (1 / 2) * Real.exp (4 * Mβ) with hG0
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  have hfr : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd3' : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 7 / 2 := by
    rw [hfr]; have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
    linarith
  have hwi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) :=
    integrable_one_add_norm hd3'
  set Iw := ∫ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) with hIw
  refine ⟨G0 * C₀ * Iw, ?_⟩
  have hh0 : 0 < Wq.h := Wq.pos
  filter_upwards [hK.eventually_ge_atTop 1,
    hLt.eventually_ge_atTop (max (max 2 (2 / Wq.h)) (8 * Mβ + 1))] with n hK1 hLn u hu η hη
  have hL2 : 2 ≤ L n := (le_max_left _ _).trans ((le_max_left _ _).trans hLn)
  have hLh : 2 / Wq.h ≤ L n := (le_max_right _ _).trans ((le_max_left _ _).trans hLn)
  have hLM : 8 * Mβ + 1 ≤ L n := (le_max_right _ _).trans hLn
  have hL0 : 0 < L n := by linarith
  -- the coordinates
  have hbox := rawV_near_box hσ hslo hΘr n u.ofLp hu.1 hu.2
  set v0 := Δ n 0 * u 0 with hv0
  set v1 := Δ n 1 * u 1 with hv1
  have hv0b : |v0| ≤ B0 := hbox 0
  have hv1b : |v1| < 2 / L n := hu.2
  have hv1lo : -(Wq.h) ≤ v1 := by
    have h1 : 2 / L n ≤ Wq.h := by
      rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hh0] at hLh; linarith
    linarith [(abs_lt.1 hv1b).1]
  set δ := 2 * Mβ * |v1| with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδL : δ * L n ≤ 4 * Mβ := by
    calc δ * L n = 2 * Mβ * (|v1| * L n) := by ring
      _ ≤ 2 * Mβ * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := (lt_div_iff₀ hL0).1 hv1b
          linarith
      _ = 4 * Mβ := by ring
  have hδh : δ ≤ 1 / 2 := by
    have h1 : δ * L n ≤ 4 * Mβ := hδL
    have h2 : δ * (8 * Mβ + 1) ≤ δ * L n := mul_le_mul_of_nonneg_left hLM hδ0
    nlinarith
  set N := noiseFreq β0 (K n) with hN
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hK1
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hN0 : 0 < N := by linarith
  have hLnN : L n = Real.log N := by rw [hL n]; rfl
  have hNδ : N ^ δ ≤ Real.exp (4 * Mβ) := by
    rw [Real.rpow_def_of_pos hN0, ← hLnN, mul_comm]
    exact Real.exp_le_exp.2 hδL
  -- the smoothness link at the point
  set θ := P.cpt L Δ n u with hθ
  have hθ1 : θ 1 = β0 + v1 := linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L Δ n u
  have hbθ0 : 0 ≤ Wq.data.b (θ 1) := (hβm0.trans (Wq.data.lt _)).le
  have hbθ : Wq.data.b (θ 1) ≤ Bb := by
    refine Wq.data.mono ?_
    rw [hθ1]
    have : 2 / L n ≤ 1 := by rw [div_le_one hL0]; exact hL2
    linarith [(abs_lt.1 hv1b).2]
  -- the symbol `g` of the nuisance perturbation
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (C.F n u η ω - C.F n u η0 ω) / P.f0 ω with hg
  have hgm : Measurable g := by
    have h1 : Measurable (C.F n u η) := (P.meas _ _).exp
    have h2 : Measurable (C.F n u η0) := (P.meas _ _).exp
    exact (h1.sub h2).div P.f0_meas
  have hgf : ∀ ω, g ω * P.f0 ω = C.F n u η ω - C.F n u η0 ω := fun ω => by
    simp only [g]; field_simp [(hf0 ω).ne']
  -- the pointwise bound
  have hgpt : ∀ ω, g ω ^ 2 ≤ G0 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) := fun ω => by
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg ω
    have hx1 : 0 < 1 + x := by linarith
    set sω := v0 + v1 * (2 * L n - Real.log (a η0 + x ^ 2)) with hsω
    have hratio := affNlBeta_ratio a ha hdm hmβ Wq τ0 η0 L Δ n u ω hv1lo
    have hFe0 : C.F n u η0 ω = Real.exp (sω) * P.f0 ω := by
      have hl : linG (Δ n 0) (Δ n 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) (fun i => u i) = sω := by
        simp only [linG, sω, v0, v1]; ring
      rw [hl, div_eq_iff (hf0 ω).ne'] at hratio
      exact hratio
    have hFe : C.F n u η ω = ((a η0 + x ^ 2) / (a η + x ^ 2)) ^ Wq.data.b (θ 1) * C.F n u η0 ω :=
      linkEll_exp_ratio a Wq.data ha θ η η0 ω
    have hgω : g ω = (((a η0 + x ^ 2) / (a η + x ^ 2)) ^ Wq.data.b (θ 1) - 1) * Real.exp sω := by
      simp only [g]
      rw [hFe, hFe0]
      field_simp [(hf0 ω).ne']
    have hρ := abs_rpow_ratio_sub_one_le halo (haH η hη) haη0 hbθ0 hbθ hx
    rw [← hκ, ← hκ'] at hρ
    have hsb : |sω| ≤ |v0| + Mβ * |v1| * lamE N⁻¹ ω := by
      have henv := link_centred_β_env a ha hdm hmβ Wq τ0 η0 L K hL n hK1 ω
      simp only [sω]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      calc |v1| * |2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)| ≤ |v1| * (Mβ * lamE N⁻¹ ω) :=
            mul_le_mul_of_nonneg_left henv (abs_nonneg _)
        _ = Mβ * |v1| * lamE N⁻¹ ω := by ring
    have hes : Real.exp sω ^ 2 ≤ Real.exp (2 * B0) * Real.exp (δ * lamE N⁻¹ ω) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := le_abs_self sω
      push_cast
      nlinarith [hv0b]
    have hlam := exp_mul_lamE_le hδ0 hN1 ω
    have hw4 : ((1 + x) ^ 2)⁻¹ ^ 2 * (1 + x) ^ δ ≤ (1 + x) ^ (-(7 / 2 : ℝ)) := by
      have e1 : ((1 + x) ^ 2)⁻¹ ^ 2 = (1 + x) ^ (-(4 : ℝ)) := by
        rw [Real.rpow_neg hx1.le, ← inv_pow, ← pow_mul]
        norm_num
      rw [e1, ← Real.rpow_add hx1]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hρ2 : (((a η0 + x ^ 2) / (a η + x ^ 2)) ^ Wq.data.b (θ 1) - 1) ^ 2 ≤ κ' ^ 2 * ((1 + x) ^ 2)⁻¹ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hρ 2 |>.trans_eq' (sq_abs _)
    rw [hgω, mul_pow]
    have hκ'0 : 0 ≤ κ' := by
      rw [hκ']
      have : 0 ≤ κ := div_nonneg (by linarith [(haH η hη).1, (haH η hη).2]) (by have := lt_min halo one_pos; positivity)
      positivity
    calc (((a η0 + x ^ 2) / (a η + x ^ 2)) ^ Wq.data.b (θ 1) - 1) ^ 2 * Real.exp sω ^ 2
        ≤ (κ' ^ 2 * ((1 + x) ^ 2)⁻¹ ^ 2) * (Real.exp (2 * B0) * (Real.exp δ * N ^ δ * (1 + x) ^ δ)) :=
          mul_le_mul hρ2 (hes.trans (mul_le_mul_of_nonneg_left hlam (Real.exp_pos _).le)) (sq_nonneg _)
            (by positivity)
      _ = κ' ^ 2 * Real.exp (2 * B0) * Real.exp δ * N ^ δ * (((1 + x) ^ 2)⁻¹ ^ 2 * (1 + x) ^ δ) := by ring
      _ ≤ κ' ^ 2 * Real.exp (2 * B0) * Real.exp (1 / 2) * Real.exp (4 * Mβ) * (1 + x) ^ (-(7 / 2 : ℝ)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hδh) (by positivity))
            hNδ (by positivity) (by positivity)) hw4 (by positivity) (by positivity)
      _ = G0 * (1 + x) ^ (-(7 / 2 : ℝ)) := by rw [hG0]
  -- integrability of `g²f₀`
  have hw1 : ∀ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by norm_num)
  have hG00 : 0 ≤ G0 := by rw [hG0]; positivity
  have hg2 : Integrable (fun ω => g ω ^ 2 * P.f0 ω) := by
    refine (hfi.const_mul G0).mono' ((hgm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc g ω ^ 2 * P.f0 ω ≤ (G0 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) * P.f0 ω :=
          mul_le_mul_of_nonneg_right (hgpt ω) (hf0 ω).le
      _ ≤ G0 * P.f0 ω := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hG00 (hw1 ω)) (hf0 ω).le
  -- the noisy design density is bounded
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω with hkdef
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (xd n) P.f0_meas σ0sq
  have hkC : ∀ ω, k ω ≤ C₀ := fun ω => by
    have h1 := (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
    exact (ENNReal.ofReal_le_ofReal_iff hC₀).1 h1
  -- the matrix identity
  have hS : Cv.Sig n u.ofLp η - Cv.Sig n u.ofLp Cv.η₀ =
      specCov volume (xd n) (fun ω => g ω * P.f0 ω) := by
    show (specCov volume (xd n) (C.F n u η) + C.nv n u • 1) - (specCov volume (xd n) (C.F n u η0) + C.nv n u • 1) = _
    rw [add_sub_add_right_eq_sub, ← specCov_sub' (xd n) (C.F_int n u η) (C.F_int n u η0)]
    congr 1
    funext ω
    exact (hgf ω).symm
  have hE : Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀ =
      Cv.wh n Cv.η₀ * (Cv.Sig n u.ofLp η - Cv.Sig n u.ofLp Cv.η₀) * (Cv.wh n Cv.η₀)ᵀ := by
    simp only [CovData.Ef, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hE, ← trace_whiten₂ (Cv.wh_whiten n Cv.η₀), hS]
  have hT := P2CovData.trace_specCov_sq_le (C := C) n (P.noisy_F_zero L K xd _ _ σ0sq hσ n) hf0 P.f0_meas hgm hg2
  refine hT.trans ?_
  -- `∫ g²k ≤ G0·C₀·∫(1+|ω|)^{-7/2}`
  have hC₀' : 0 ≤ C₀ := le_trans (hk0 0) (hkC 0)
  have hdom : ∀ ω, g ω ^ 2 * k ω ≤ G0 * C₀ * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) := fun ω => by
    calc g ω ^ 2 * k ω ≤ (G0 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) * C₀ :=
          mul_le_mul (hgpt ω) (hkC ω) (hk0 ω) (by positivity)
      _ = G0 * C₀ * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) := by ring
  calc ∫ ω, g ω ^ 2 * gramDensEps volume (C.x n) P.f0 C.σ0sq ω
      ≤ ∫ ω, G0 * C₀ * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
          (hwi.const_mul _) (Eventually.of_forall hdom)
    _ = G0 * C₀ * Iw := by rw [integral_const_mul]


set_option maxHeartbeats 4000000 in
/-- **(KH) for the (c) model, `d ≤ 3`, with no input**: on the near part of the paper's raw `Θ × S`, uniformly over a
compact `H ∋ η₀` with `a` continuous on `H`, `𝒦ₙ(u,η) ≥ c|u|² − C` (prop:nlorders designs). -/
theorem affModelK_KH_d3_52c (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hCh : 0 < Ch) (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H,
      c' * ‖u‖ ^ 2 - C' ≤ Cv.klM n u.ofLp η := by
  intro M Cv U
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  obtain ⟨Cd, hCd⟩ := affModelK_hdiff_52c a ha hdm hmβ Wq τ0 η0 hd3 hd s L K xd σ0sq hσ hL hD hxD hK A0 w Cn Θr
    hslo hΘr halo haB (haB η0 hη0)
  exact affModelK_KH_paper_52c a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hCh w Cn Θr
    hslo hΘr hHc ⟨η0, hη0⟩ haH hCd

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), joint ML over `Θr × H`, `H` compact, `d ≤ 3`, with (KH) proved**: existence of a
stage-statistic joint maximiser, and the efficiency of every joint maximiser from the three remaining uniform-in-`η`
inputs (FarH), (d3H), (ChH) (prop:nlorders designs, the paper's raw `Θ × S`). -/
theorem affFamilyK_nlbeta_c_jointH_d3_52c (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    -- (FarH)
    P2FarBound M (P2far M 1 L 2 U H) →
    -- (d3H)
    AsymptoticStats.UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
      (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
      (fun n => C.toExper.Γ n C.toExper.η₀) H →
    -- (ChH)
    (∀ {c' : ℝ}, 0 < c' → ∀ {ε : ENNReal}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      ProbabilityTheory.multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M 1 L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
            (C.chaosMat n u η).trace)|} ≤ ε) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro M C U hfar hd3H hfarC
  have hKH := affModelK_KH_d3_52c a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hCh w Cn
    Θr hslo hΘr hHc hη0 haH
  exact affFamilyK_nlbeta_c_jointH_52c a ha hdm hmβ Wq τ0 η0 hd s hs L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill hcK'
    hKn w Cn hw hCn Θr hΘc hslo (fun v hv => (hΘr v hv).2.2.2.2.1) hΘ0 hHc hη0 haH hfar hd3H hKH hfarC

end MLEJets.NlBetaW
