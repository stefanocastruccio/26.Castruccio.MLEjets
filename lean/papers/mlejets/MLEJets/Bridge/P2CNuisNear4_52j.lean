import MLEJets.Bridge.P2CNuisChaosBd_52j

/-!
# The nuisance bounds/52j on a general near region

`affModelK_hdiff_52c` (52c) and `affModelK_hderEta_52j` are stated on the near part of the paper's raw `Θ × S`.
Step 2 of `thm:lk-main`(d) needs them on the cylinders around the lattice centres, which lie in
`P2near(1, L, 4, 2·box)` (`affCyl_subset_near4`). Same proofs, region `|Δₙ₀u₀| ≤ T₀`, `|Δₙ₁u₁| < 4/Lₙ`.

* **`affModelK_hdiff_core_52j`**, **`affModelK_hderEta_core_52j`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Noisy GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`affModelK_hdiff_52c` on a general near region**: for every `u` with `|Δₙ₀u₀| ≤ T₀`, `|Δₙ₁u₁| < 4/Lₙ` (e.g. the
near region `P2near(1, L, 4, box)` containing the cylinders of Step 2) and every `η` with `a(η) ∈ [a₋,a₊]`,
`tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d`, `d ≤ 3`. -/
theorem affModelK_hdiff_core_52j (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hK : Tendsto K atTop atTop) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    (T0 : ℝ)
    {H : Set (P2Vec r)} {alo ahi : ℝ} (halo : 0 < alo) (haH : ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi)
    (haη0 : alo ≤ a η0 ∧ a η0 ≤ ahi) :
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u : P2Vec (2 + 1),
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0 →
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| < 4 / L n → ∀ η ∈ H,
      ((Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀) * (Cv.Ef n u.ofLp η - Cv.Ef n u.ofLp Cv.η₀)).trace ≤ Cd := by
  intro Cv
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
  set B0 := T0 with hB0
  set Bb := Wq.data.b (β0 + 1) with hBb
  have hBb0 : 0 ≤ Bb := (hβm0.trans (Wq.data.lt _)).le
  set κ := (ahi - alo) / (min alo 1 / 2) with hκ
  set κ' := Real.exp (Bb * κ) * (Bb * κ) with hκ'
  set G0 := κ' ^ 2 * Real.exp (2 * B0) * Real.exp (1 / 2) * Real.exp (8 * Mβ) with hG0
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
    hLt.eventually_ge_atTop (max (max 4 (4 / Wq.h)) (16 * Mβ + 1))] with n hK1 hLn u hu0 hu1 η hη
  have hL2 : 4 ≤ L n := (le_max_left _ _).trans ((le_max_left _ _).trans hLn)
  have hLh : 4 / Wq.h ≤ L n := (le_max_right _ _).trans ((le_max_left _ _).trans hLn)
  have hLM : 16 * Mβ + 1 ≤ L n := (le_max_right _ _).trans hLn
  have hL0 : 0 < L n := by linarith
  -- the coordinates
  set v0 := Δ n 0 * u 0 with hv0
  set v1 := Δ n 1 * u 1 with hv1
  have hv0b : |v0| ≤ B0 := hu0
  have hv1b : |v1| < 4 / L n := hu1
  have hv1lo : -(Wq.h) ≤ v1 := by
    have h1 : 4 / L n ≤ Wq.h := by
      rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hh0] at hLh; linarith
    linarith [(abs_lt.1 hv1b).1]
  set δ := 2 * Mβ * |v1| with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδL : δ * L n ≤ 8 * Mβ := by
    calc δ * L n = 2 * Mβ * (|v1| * L n) := by ring
      _ ≤ 2 * Mβ * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := (lt_div_iff₀ hL0).1 hv1b
          linarith
      _ = 8 * Mβ := by ring
  have hδh : δ ≤ 1 / 2 := by
    have h1 : δ * L n ≤ 8 * Mβ := hδL
    have h2 : δ * (16 * Mβ + 1) ≤ δ * L n := mul_le_mul_of_nonneg_left hLM hδ0
    nlinarith
  set N := noiseFreq β0 (K n) with hN
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hK1
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hN0 : 0 < N := by linarith
  have hLnN : L n = Real.log N := by rw [hL n]; rfl
  have hNδ : N ^ δ ≤ Real.exp (8 * Mβ) := by
    rw [Real.rpow_def_of_pos hN0, ← hLnN, mul_comm]
    exact Real.exp_le_exp.2 hδL
  -- the smoothness link at the point
  set θ := P.cpt L Δ n u with hθ
  have hθ1 : θ 1 = β0 + v1 := linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L Δ n u
  have hbθ0 : 0 ≤ Wq.data.b (θ 1) := (hβm0.trans (Wq.data.lt _)).le
  have hbθ : Wq.data.b (θ 1) ≤ Bb := by
    refine Wq.data.mono ?_
    rw [hθ1]
    have : 4 / L n ≤ 1 := by rw [div_le_one hL0]; exact hL2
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
      _ ≤ κ' ^ 2 * Real.exp (2 * B0) * Real.exp (1 / 2) * Real.exp (8 * Mβ) * (1 + x) ^ (-(7 / 2 : ℝ)) := by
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
/-- **`affModelK_hderEta_52j` on a general near region** (`|Δₙ₀u₀| ≤ T₀`, `|Δₙ₁u₁| < 4/Lₙ`). The Hilbert–Schmidt bound of the `η`-derivative of `Σₙ` for the (c) model, `d ≤ 3` (the symbol-level
`C¹` datum in the nuisance direction of Step 2 / Step 3 of `thm:lk-main`(d)). For `f_{u,η} = e^{θ₀}(a(η)+|ω|²)^{-b(θ₁)}`
the derivative in the direction `h` is `∂_η f_{u,η}[h] = −b(θ₁)·(Da(η)h)/(a(η)+|ω|²)·f_{u,η}`; with `t = Da(η)h` the
matrix `Σ[−b t/(a(η)+|ω|²)·f_{u,η}]` has `tr(G⁻¹AG⁻¹A) ≤ C_e t²` uniformly on the near part of the paper's raw
`Θ × S` and over every `η` with `a(η) ∈ [a₋, a₊]`, `G = Σₙ(0,η₀)` (the paper's nuisance bound `|∂_η log f| ≤ C w_{γ'}`,
`γ' = 2`, `2γ' > d`). -/
theorem affModelK_hderEta_core_52j (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hK : Tendsto K atTop atTop) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    (T0 : ℝ)
    {H : Set (P2Vec r)} {alo ahi : ℝ} (halo : 0 < alo) (haH : ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi)
    (haη0 : alo ≤ a η0 ∧ a η0 ≤ ahi) :
    let C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    let P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ᶠ n in atTop, ∀ u : P2Vec (2 + 1),
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0 →
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| < 4 / L n → ∀ η ∈ H, ∀ t : ℝ,
      ((C.Sig n 0 C.η0)⁻¹ *
          specCov volume (C.x n) (fun ω => -(Wq.data.b (P.cpt L (P.natΔ L K xd σ0sq) n u 1) * t /
            (a η + ‖ω‖ ^ 2)) * C.F n u η ω) *
        (C.Sig n 0 C.η0)⁻¹ *
          specCov volume (C.x n) (fun ω => -(Wq.data.b (P.cpt L (P.natΔ L K xd σ0sq) n u 1) * t /
            (a η + ‖ω‖ ^ 2)) * C.F n u η ω)).trace ≤ Ce * t ^ 2 := by
  intro C P
  set Δ := P.natΔ L K xd σ0sq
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
  set B0 := T0 with hB0
  set Bb := Wq.data.b (β0 + 1) with hBb
  have hBb0 : 0 ≤ Bb := (hβm0.trans (Wq.data.lt _)).le
  set κ := (ahi - alo) / (min alo 1 / 2) with hκ
  set κ' := Real.exp (Bb * κ) * (Bb * κ) with hκ'
  set mlo := min alo 1 / 2 with hmlo
  have hmlo0 : 0 < mlo := by have := lt_min halo one_pos; positivity
  set G0 := (Bb * (1 + κ') / mlo) ^ 2 * Real.exp (2 * B0) * Real.exp (1 / 2) * Real.exp (8 * Mβ) with hG0
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  have hfr : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd3' : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 7 / 2 := by
    rw [hfr]; have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
    linarith
  have hwi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) :=
    integrable_one_add_norm hd3'
  set Iw := ∫ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) with hIw
  have hIw0 : 0 ≤ Iw := integral_nonneg fun ω => by positivity
  have hC₀'' : 0 ≤ C₀ := hC₀
  refine ⟨G0 * C₀ * Iw, by positivity, ?_⟩
  have hh0 : 0 < Wq.h := Wq.pos
  filter_upwards [hK.eventually_ge_atTop 1,
    hLt.eventually_ge_atTop (max (max 4 (4 / Wq.h)) (16 * Mβ + 1))] with n hK1 hLn u hu0 hu1 η hη t
  have hL2 : 4 ≤ L n := (le_max_left _ _).trans ((le_max_left _ _).trans hLn)
  have hLh : 4 / Wq.h ≤ L n := (le_max_right _ _).trans ((le_max_left _ _).trans hLn)
  have hLM : 16 * Mβ + 1 ≤ L n := (le_max_right _ _).trans hLn
  have hL0 : 0 < L n := by linarith
  -- the coordinates
  set v0 := Δ n 0 * u 0 with hv0
  set v1 := Δ n 1 * u 1 with hv1
  have hv0b : |v0| ≤ B0 := hu0
  have hv1b : |v1| < 4 / L n := hu1
  have hv1lo : -(Wq.h) ≤ v1 := by
    have h1 : 4 / L n ≤ Wq.h := by
      rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hh0] at hLh; linarith
    linarith [(abs_lt.1 hv1b).1]
  set δ := 2 * Mβ * |v1| with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδL : δ * L n ≤ 8 * Mβ := by
    calc δ * L n = 2 * Mβ * (|v1| * L n) := by ring
      _ ≤ 2 * Mβ * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := (lt_div_iff₀ hL0).1 hv1b
          linarith
      _ = 8 * Mβ := by ring
  have hδh : δ ≤ 1 / 2 := by
    have h1 : δ * L n ≤ 8 * Mβ := hδL
    have h2 : δ * (16 * Mβ + 1) ≤ δ * L n := mul_le_mul_of_nonneg_left hLM hδ0
    nlinarith
  set N := noiseFreq β0 (K n) with hN
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hK1
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hN0 : 0 < N := by linarith
  have hLnN : L n = Real.log N := by rw [hL n]; rfl
  have hNδ : N ^ δ ≤ Real.exp (8 * Mβ) := by
    rw [Real.rpow_def_of_pos hN0, ← hLnN, mul_comm]
    exact Real.exp_le_exp.2 hδL
  -- the smoothness link at the point
  set θ := P.cpt L Δ n u with hθ
  have hθ1 : θ 1 = β0 + v1 := linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L Δ n u
  have hbθ0 : 0 ≤ Wq.data.b (θ 1) := (hβm0.trans (Wq.data.lt _)).le
  have hbθ : Wq.data.b (θ 1) ≤ Bb := by
    refine Wq.data.mono ?_
    rw [hθ1]
    have : 4 / L n ≤ 1 := by rw [div_le_one hL0]; exact hL2
    linarith [(abs_lt.1 hv1b).2]
  -- the symbol `g` of the `η`-derivative (per unit `t`)
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω =>
    -(Wq.data.b (θ 1) / (a η + ‖ω‖ ^ 2)) * C.F n u η ω / P.f0 ω with hg
  have hgm : Measurable g := by
    have h1 : Measurable (C.F n u η) := (P.meas _ _).exp
    have h3 : Measurable (fun ω : EuclideanSpace ℝ (Fin d) => -(Wq.data.b (θ 1) / (a η + ‖ω‖ ^ 2))) := by
      fun_prop
    exact (h3.mul h1).div P.f0_meas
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
    set ρ := ((a η0 + x ^ 2) / (a η + x ^ 2)) ^ Wq.data.b (θ 1) with hρdef
    have hAη : 0 < a η + x ^ 2 := by have := ha η; positivity
    have hgω : g ω = -(Wq.data.b (θ 1) / (a η + x ^ 2)) * ρ * Real.exp sω := by
      simp only [g]
      rw [hFe, hFe0]
      change -(Wq.data.b (θ 1) / (a η + x ^ 2)) * (ρ * (Real.exp sω * P.f0 ω)) / P.f0 ω = _
      field_simp [(hf0 ω).ne']
    have hρ := abs_rpow_ratio_sub_one_le halo (haH η hη) haη0 hbθ0 hbθ hx
    rw [← hκ, ← hκ'] at hρ
    have hκ'0 : 0 ≤ κ' := by
      rw [hκ']
      have : 0 ≤ κ := div_nonneg (by linarith [(haH η hη).1, (haH η hη).2]) hmlo0.le
      positivity
    have hw1' : ((1 + x) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hρb : |ρ| ≤ 1 + κ' := by
      have h1 : |ρ - 1| ≤ κ' := hρ.trans (mul_le_of_le_one_right hκ'0 hw1')
      have h2 := abs_sub_abs_le_abs_sub ρ 1
      rw [abs_one] at h2
      linarith
    have hden : mlo * (1 + x) ^ 2 ≤ a η + x ^ 2 := by
      have h1 := (sq_two_sided (halo.trans_le (haH η hη).1) x hx).1
      have : min alo 1 ≤ min (a η) 1 := min_le_min (haH η hη).1 le_rfl
      simp only [hmlo]
      nlinarith
    have hq : |Wq.data.b (θ 1) / (a η + x ^ 2)| ≤ Bb / mlo * ((1 + x) ^ 2)⁻¹ := by
      rw [abs_div, abs_of_nonneg hbθ0, abs_of_pos hAη, div_le_iff₀ hAη]
      calc Wq.data.b (θ 1) ≤ Bb := hbθ
        _ = Bb / mlo * ((1 + x) ^ 2)⁻¹ * (mlo * (1 + x) ^ 2) := by field_simp
        _ ≤ Bb / mlo * ((1 + x) ^ 2)⁻¹ * (a η + x ^ 2) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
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
    have hq2 : (-(Wq.data.b (θ 1) / (a η + x ^ 2)) * ρ) ^ 2 ≤
        (Bb * (1 + κ') / mlo) ^ 2 * ((1 + x) ^ 2)⁻¹ ^ 2 := by
      have h1 : |-(Wq.data.b (θ 1) / (a η + x ^ 2)) * ρ| ≤ Bb * (1 + κ') / mlo * ((1 + x) ^ 2)⁻¹ := by
        rw [abs_mul, abs_neg]
        calc |Wq.data.b (θ 1) / (a η + x ^ 2)| * |ρ| ≤ (Bb / mlo * ((1 + x) ^ 2)⁻¹) * (1 + κ') :=
              mul_le_mul hq hρb (abs_nonneg _) (by positivity)
          _ = Bb * (1 + κ') / mlo * ((1 + x) ^ 2)⁻¹ := by ring
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2 |>.trans_eq' (sq_abs _)
    rw [hgω, mul_pow]
    calc (-(Wq.data.b (θ 1) / (a η + x ^ 2)) * ρ) ^ 2 * Real.exp sω ^ 2
        ≤ ((Bb * (1 + κ') / mlo) ^ 2 * ((1 + x) ^ 2)⁻¹ ^ 2) *
            (Real.exp (2 * B0) * (Real.exp δ * N ^ δ * (1 + x) ^ δ)) :=
          mul_le_mul hq2 (hes.trans (mul_le_mul_of_nonneg_left hlam (Real.exp_pos _).le)) (sq_nonneg _)
            (by positivity)
      _ = (Bb * (1 + κ') / mlo) ^ 2 * Real.exp (2 * B0) * Real.exp δ * N ^ δ *
            (((1 + x) ^ 2)⁻¹ ^ 2 * (1 + x) ^ δ) := by ring
      _ ≤ (Bb * (1 + κ') / mlo) ^ 2 * Real.exp (2 * B0) * Real.exp (1 / 2) * Real.exp (8 * Mβ) *
            (1 + x) ^ (-(7 / 2 : ℝ)) := by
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
  -- the symbol at `t`
  have hgtm : Measurable (fun ω => t * g ω) := hgm.const_mul t
  have hgt2 : Integrable (fun ω => (t * g ω) ^ 2 * P.f0 ω) := by
    have e : (fun ω => (t * g ω) ^ 2 * P.f0 ω) = fun ω => t ^ 2 * (g ω ^ 2 * P.f0 ω) := by
      funext ω; ring
    rw [e]; exact hg2.const_mul _
  have hS : (fun ω => -(Wq.data.b (θ 1) * t / (a η + ‖ω‖ ^ 2)) * C.F n u η ω) =
      fun ω => (t * g ω) * P.f0 ω := by
    funext ω
    simp only [g]
    field_simp [(hf0 ω).ne']
  rw [hS]
  have hT := P2CovData.trace_specCov_sq_le (C := C) n (P.noisy_F_zero L K xd _ _ σ0sq hσ n) hf0 P.f0_meas hgtm
    hgt2
  refine hT.trans ?_
  have hC₀' : 0 ≤ C₀ := le_trans (hk0 0) (hkC 0)
  have hdom : ∀ ω, (t * g ω) ^ 2 * k ω ≤ t ^ 2 * (G0 * C₀ * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) := fun ω => by
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    calc g ω ^ 2 * k ω ≤ (G0 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) * C₀ :=
          mul_le_mul (hgpt ω) (hkC ω) (hk0 ω) (by positivity)
      _ = G0 * C₀ * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) := by ring
  calc ∫ ω, (t * g ω) ^ 2 * gramDensEps volume (C.x n) P.f0 C.σ0sq ω
      ≤ ∫ ω, t ^ 2 * (G0 * C₀ * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
          ((hwi.const_mul _).const_mul _) (Eventually.of_forall hdom)
    _ = G0 * C₀ * Iw * t ^ 2 := by rw [integral_const_mul, integral_const_mul]; ring

end MLEJets.NlBetaW
