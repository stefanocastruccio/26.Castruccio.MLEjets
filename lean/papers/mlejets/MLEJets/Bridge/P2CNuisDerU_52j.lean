import MLEJets.Bridge.P2CNuisNear4H_52j

/-!
# The Hilbert–Schmidt bound of the `u`-derivative of `Σₙ(u,η)` over a nuisance set

Step 2 of the proof of `thm:lk-main`(d) (`supp/tool_lik.tex` l.300–316): `tr(∂ᵥN)² ≤ C` on `𝒰ₙ × H`. At `η₀` the
`u`-direction bound is `affDerSig_near4`. At `η` the field symbol is
`f_{u,η}(Δ₀v₀ + Δ₁v₁(2Lₙ − log(a(η)+|ω|²)))`; its difference with the `η₀` symbol is
`e^{s}f₀[(ρ_η − 1)S₀ + ρ_ηΔ₁v₁λ_η]`, `ρ_η = ((a(η₀)+|ω|²)/(a(η)+|ω|²))^{b}`, `λ_η = log((a(η₀)+|ω|²)/(a(η)+|ω|²))`,
both `O((1+|ω|)⁻²)` (the paper's nuisance bound), so its Hilbert–Schmidt norm is bounded by
`∫(1+log(1+|ω|))²(1+|ω|)^{-7/2}k^ε < ∞` when `d ≤ 3` (as `affModelK_hdiff_52c`).

* `affF_score_integrable_52j`: `f_{u,η}(c₀ + c₁log(a(η)+|ω|²))` is integrable;
* `abs_log_ratio_le_52j`, `lamE_le_52j`;
* **`affModelK_hderU_near4H_52j`** (`d ≤ 3`): `tr(Σ₀⁻¹A_ηΣ₀⁻¹A_η) ≤ C|v|²` on `P2near(1, L, 4, box) × H`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix Module
open GaussianLean.L2Noisy GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- `|log((A'+x²)/(A+x²))| ≤ κ(1+x)⁻²`, `κ = (a₊ − a₋)/(min(a₋,1)/2)`, for `A, A' ∈ [a₋,a₊]`. -/
lemma abs_log_ratio_le_52j {A A' alo ahi x : ℝ} (halo : 0 < alo) (hA : alo ≤ A ∧ A ≤ ahi)
    (hA' : alo ≤ A' ∧ A' ≤ ahi) (hx : 0 ≤ x) :
    |Real.log (A' + x ^ 2) - Real.log (A + x ^ 2)| ≤ (ahi - alo) / (min alo 1 / 2) * ((1 + x) ^ 2)⁻¹ := by
  have hm : 0 < min alo 1 / 2 := by have := lt_min halo one_pos; positivity
  have hu : 0 < A' + x ^ 2 := by have := halo.trans_le hA'.1; positivity
  have hv : 0 < A + x ^ 2 := by have := halo.trans_le hA.1; positivity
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
    _ = (ahi - alo) / (min alo 1 / 2) * ((1 + x) ^ 2)⁻¹ := by field_simp

/-- `λ_{N⁻¹}(ω) ≤ 1 + log N + log(1+|ω|)`, `N ≥ 1`. -/
lemma lamE_le_52j {N : ℝ} (hN : 1 ≤ N) (ω : EuclideanSpace ℝ (Fin d)) :
    lamE N⁻¹ ω ≤ 1 + Real.log N + Real.log (1 + ‖ω‖) := by
  have hN0 : 0 < N := by linarith
  have hx : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  unfold lamE
  have e : Real.log (N⁻¹ * (1 + ‖ω‖)) = Real.log (1 + ‖ω‖) - Real.log N := by
    rw [Real.log_mul (inv_pos.2 hN0).ne' (by linarith), Real.log_inv]; ring
  rw [e]
  have h1 := Real.log_nonneg hN
  have h2 := Real.log_nonneg hx
  have := abs_sub (Real.log (1 + ‖ω‖)) (Real.log N)
  rw [abs_of_nonneg h1, abs_of_nonneg h2] at this
  linarith

/-- **`f_{u,η}·(c₀ + c₁log(a(η)+|ω|²))` is integrable** (local domination of the family, `locDom`). -/
lemma affF_score_integrable_52j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (u : P2Vec (2 + 1)) (η : P2Vec r) (c0 c1 : ℝ) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n u η ω * (c0 + c1 * Real.log (a η + ‖ω‖ ^ 2))) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  obtain ⟨ε, hε, Kd, s', hs', hK⟩ := P.locDom (P.cpt L (P.natΔ L K xd σ0sq) n u) η
  set Cl := |Real.log (min (a η) 1 / 2)| + |Real.log (max (a η) 1)| + 2 with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  have hKd : 0 ≤ Kd := by
    have h1 := (Real.exp_pos _).le.trans (hK _ (mem_ball_self hε) (0 : EuclideanSpace ℝ (Fin d))).1
    have h2 : 0 < (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left h1 h2
  have hm : Measurable fun ω : EuclideanSpace ℝ (Fin d) => C.F n u η ω * (c0 + c1 * Real.log (a η + ‖ω‖ ^ 2)) :=
    ((P.meas _ _).exp).mul (measurable_const.add (measurable_const.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2)))))
  refine ((integrable_logPow_mul 1 hs').const_mul (Kd * (|c0| + |c1| * Cl))).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have hF : C.F n u η ω ≤ Kd * (1 + ‖ω‖) ^ (-s') := (hK _ (mem_ball_self hε) ω).1
  have hFp : 0 < C.F n u η ω := Real.exp_pos _
  have hlog := abs_log_sq_le (ha η) ‖ω‖ (norm_nonneg _)
  have hL0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hs : |c0 + c1 * Real.log (a η + ‖ω‖ ^ 2)| ≤ (|c0| + |c1| * Cl) * (1 + Real.log (1 + ‖ω‖)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : |c1| * |Real.log (a η + ‖ω‖ ^ 2)| ≤ |c1| * (Cl * (1 + Real.log (1 + ‖ω‖))) :=
      mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    nlinarith [abs_nonneg c0, abs_nonneg c1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hFp]
  calc C.F n u η ω * |c0 + c1 * Real.log (a η + ‖ω‖ ^ 2)|
      ≤ (Kd * (1 + ‖ω‖) ^ (-s')) * ((|c0| + |c1| * Cl) * (1 + Real.log (1 + ‖ω‖))) :=
        mul_le_mul hF hs (abs_nonneg _) (by positivity)
    _ = Kd * (|c0| + |c1| * Cl) * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-s')) := by ring

set_option maxHeartbeats 8000000 in
/-- **The `u`-derivative of `Σₙ(u,η)` is Hilbert–Schmidt bounded on `P2near(1, L, 4, box) × H`, `d ≤ 3`**:
`A_η(u,v) = Σ[f_{u,η}(Δ₀v₀ + Δ₁v₁(2Lₙ − log(a(η)+|ω|²)))] + Δₑvₑe^{Δₑuₑ/σ₀²}I` satisfies
`tr(Σ₀⁻¹A_ηΣ₀⁻¹A_η) ≤ C|v|²` uniformly over `η` with `a(η) ∈ [a₋,a₊]` (prop:nlorders designs). -/
theorem affModelK_hderU_near4H_52j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (B : Fin (2 + 1) → ℝ)
    {H : Set (P2Vec r)} {alo ahi : ℝ} (halo : 0 < alo) (haH : ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi)
    (haη0 : alo ≤ a η0 ∧ a η0 ≤ ahi) :
    let C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    let P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box (P.natΔ L K xd σ0sq) B) n, ∀ η ∈ H, ∀ v : Fin (2 + 1) → ℝ,
      ((C.Sig n 0 C.η0)⁻¹ * (specCov volume (C.x n) (fun ω => C.F n u η ω *
          (P.natΔ L K xd σ0sq n 0 * v 0 + P.natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2)))) +
          (P.natΔ L K xd σ0sq n 2 * v 2 * Real.exp (P.natΔ L K xd σ0sq n 2 * u 2 / σ0sq)) •
            (1 : Matrix _ _ ℝ)) *
        (C.Sig n 0 C.η0)⁻¹ * (specCov volume (C.x n) (fun ω => C.F n u η ω *
          (P.natΔ L K xd σ0sq n 0 * v 0 + P.natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2)))) +
          (P.natΔ L K xd σ0sq n 2 * v 2 * Real.exp (P.natΔ L K xd σ0sq n 2 * u 2 / σ0sq)) •
            (1 : Matrix _ _ ℝ))).trace ≤ C₃ * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  intro C P
  set Δ := P.natΔ L K xd σ0sq
  set Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  have hPβ : P.β0 = β0 := rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β0 := by
    have h1 := P.dim_lt
    rw [hPβ] at h1
    linarith
  have hβm0 : 0 < βm := by linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [NlBetaFamily.f0]; rw [P.even]
  obtain ⟨C₃0, hC₃0, h0⟩ := affDerSig_near4 a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    w Cn (B := B)
  obtain ⟨hΔ0, hΔL⟩ := affNatΔ_small a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  have hsmall : ∀ b, ∀ᶠ n in atTop, |Δ n b| ≤ 1 := fun b =>
    ((hΔ0 b).abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))).mono fun n hn => hn.le
  -- constants
  set Mβ := max P.Cβ 2 with hMβ
  have hM : 0 ≤ Mβ := le_max_of_le_right zero_le_two
  set B0 := B 0 with hB0
  set Bb := Wq.data.b (β0 + 1) with hBb
  have hBb0 : 0 ≤ Bb := (hβm0.trans (Wq.data.lt _)).le
  set mlo := min alo 1 / 2 with hmlo
  have hmlo0 : 0 < mlo := by have := lt_min halo one_pos; positivity
  have hah : alo ≤ ahi := haη0.1.trans haη0.2
  set κ := (ahi - alo) / mlo with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) hmlo0.le
  set κ' := Real.exp (Bb * κ) * (Bb * κ) with hκ'
  have hκ'0 : 0 ≤ κ' := by positivity
  set Q := κ' * (1 + 3 * Mβ) + (1 + κ') * κ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set G1 := 2 * Q ^ 2 * Real.exp (2 * B0) * Real.exp (1 / 2) * Real.exp (8 * Mβ) with hG1
  have hG10 : 0 ≤ G1 := by positivity
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by
    have := P.c0_pos; have := P.C0_pos; positivity)
  have hfr : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd3' : (d : ℝ) < 7 / 2 := by
    have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
    linarith
  have hwi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) := integrable_logPow_mul 2 hd3'
  set Iw := ∫ ω : EuclideanSpace ℝ (Fin d), (1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) with hIw
  have hIw0 : 0 ≤ Iw := integral_nonneg fun ω => by
    have : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
    positivity
  have hC₀0 : 0 ≤ C₀ := hC₀
  refine ⟨2 * C₃0 + 2 * (2 * G1 * C₀ * Iw), by positivity, ?_⟩
  have hh0 : 0 < Wq.h := Wq.pos
  filter_upwards [h0, hK.eventually_ge_atTop 1, hsmall 0, hsmall 1, hΔL,
    hLt.eventually_ge_atTop (max (max 4 (4 / Wq.h)) (16 * Mβ + 1))] with n h0n hK1 hΔ0n hΔ1n hΔLn hLn u hu η hη v
  have hL2 : 4 ≤ L n := (le_max_left _ _).trans ((le_max_left _ _).trans hLn)
  have hLh : 4 / Wq.h ≤ L n := (le_max_right _ _).trans ((le_max_left _ _).trans hLn)
  have hLM : 16 * Mβ + 1 ≤ L n := (le_max_right _ _).trans hLn
  have hL0 : 0 < L n := by linarith
  -- the coordinates of `u`
  set p0 := Δ n 0 * u 0 with hp0
  set p1 := Δ n 1 * u 1 with hp1
  have hp0b : |p0| ≤ B0 := hu.1 0
  have hp1b : |p1| < 4 / L n := hu.2
  have hp1lo : -(Wq.h) ≤ p1 := by
    have h1 : 4 / L n ≤ Wq.h := by
      rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hh0] at hLh; linarith
    linarith [(abs_lt.1 hp1b).1]
  set δ := 2 * Mβ * |p1| with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδL : δ * L n ≤ 8 * Mβ := by
    calc δ * L n = 2 * Mβ * (|p1| * L n) := by ring
      _ ≤ 2 * Mβ * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := (lt_div_iff₀ hL0).1 hp1b
          linarith
      _ = 8 * Mβ := by ring
  have hδh : δ ≤ 1 / 2 := by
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
  set θ := P.cpt L Δ n u with hθ
  have hθ1 : θ 1 = β0 + p1 := linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L Δ n u
  have hbθ0 : 0 ≤ Wq.data.b (θ 1) := (hβm0.trans (Wq.data.lt _)).le
  have hbθ : Wq.data.b (θ 1) ≤ Bb := by
    refine Wq.data.mono ?_
    rw [hθ1]
    have : 4 / L n ≤ 1 := by rw [div_le_one hL0]; exact hL2
    linarith [(abs_lt.1 hp1b).2]
  have hΔ1L : |Δ n 1| * L n ≤ 2 := hΔLn
  -- the symbols
  set S0 : EuclideanSpace ℝ (Fin d) → ℝ := fun ω =>
    Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)) with hS0
  set Sη : EuclideanSpace ℝ (Fin d) → ℝ := fun ω =>
    Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2)) with hSη
  set e0 : EuclideanSpace ℝ (Fin d) → ℝ := fun ω =>
    Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) with he0
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (C.F n u η ω * Sη ω - e0 ω * S0 ω * P.f0 ω) / P.f0 ω with hg
  have hgm : Measurable g := by
    have h1 : Measurable (C.F n u η) := (P.meas _ _).exp
    have hSηm : Measurable Sη := by simp only [hSη]; fun_prop
    have hS0m : Measurable S0 := by simp only [hS0]; fun_prop
    have he0m : Measurable e0 := by simp only [he0]; fun_prop
    exact ((h1.mul hSηm).sub ((he0m.mul hS0m).mul P.f0_meas)).div P.f0_meas
  -- `F(u,η₀) = e₀ f₀`, `F(u,η) = ρ F(u,η₀)`
  have hFe0 : ∀ ω, C.F n u η0 ω = e0 ω * P.f0 ω := fun ω => by
    have hratio := affNlBeta_ratio a ha hdm hmβ Wq τ0 η0 L Δ n u ω hp1lo
    have hl : linG (Δ n 0) (Δ n 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) (fun i => u i) =
        Δ n 0 * u 0 + Δ n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)) := by
      simp only [linG]; ring
    rw [hl, div_eq_iff (hf0 ω).ne'] at hratio
    exact hratio
  -- the pointwise bound
  have hgpt : ∀ ω, g ω ^ 2 ≤ G1 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
      ((1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) := fun ω => by
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg ω
    have hx1 : 0 < 1 + x := by linarith
    have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hFe : C.F n u η ω = ((a η0 + x ^ 2) / (a η + x ^ 2)) ^ Wq.data.b (θ 1) * C.F n u η0 ω :=
      linkEll_exp_ratio a Wq.data ha θ η η0 ω
    set ρ := ((a η0 + x ^ 2) / (a η + x ^ 2)) ^ Wq.data.b (θ 1) with hρdef
    set lam := Real.log (a η0 + x ^ 2) - Real.log (a η + x ^ 2) with hlam
    have hSηe : Sη ω = S0 ω + Δ n 1 * v 1 * lam := by simp only [hSη, hS0, hlam]; ring
    have hgω : g ω = e0 ω * ((ρ - 1) * S0 ω + ρ * (Δ n 1 * v 1 * lam)) := by
      simp only [hg]
      rw [hFe, hFe0, hSηe]
      field_simp [(hf0 ω).ne']
      ring
    have hρ := abs_rpow_ratio_sub_one_le halo (haH η hη) haη0 hbθ0 hbθ hx
    rw [← hmlo, ← hκ, ← hκ'] at hρ
    have hw1' : ((1 + x) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hρb : |ρ| ≤ 1 + κ' := by
      have h1 : |ρ - 1| ≤ κ' := hρ.trans (mul_le_of_le_one_right hκ'0 hw1')
      have h2 := abs_sub_abs_le_abs_sub ρ 1
      rw [abs_one] at h2
      linarith
    have hlamb : |lam| ≤ κ * ((1 + x) ^ 2)⁻¹ := by
      have := abs_log_ratio_le_52j halo (haH η hη) haη0 hx
      rwa [← hmlo, ← hκ] at this
    -- `|S₀| ≤ (|v₀| + |v₁|)(1 + 3Mβ)(1 + log(1+x))`
    have hlamE := lamE_le_52j hN1 ω
    rw [← hLnN] at hlamE
    have henv := link_centred_β_env a ha hdm hmβ Wq τ0 η0 L K hL n hK1 ω
    have hS0b : |S0 ω| ≤ (|v 0| + |v 1|) * (1 + 3 * Mβ) * (1 + Real.log (1 + x)) := by
      have hA : |Δ n 0 * v 0| ≤ |v 0| * (1 + Real.log (1 + x)) := by
        rw [abs_mul]
        have : |Δ n 0| * |v 0| ≤ |v 0| := mul_le_of_le_one_left (abs_nonneg _) hΔ0n
        nlinarith [abs_nonneg (v 0)]
      have hB' : |Δ n 1 * v 1 * (2 * L n - Real.log (a η0 + x ^ 2))| ≤
          |v 1| * (3 * Mβ) * (1 + Real.log (1 + x)) := by
        rw [abs_mul, abs_mul]
        have h1 : |Δ n 1| * (Mβ * lamE N⁻¹ ω) ≤ Mβ * (3 * (1 + Real.log (1 + x))) := by
          have h2 : |Δ n 1| * lamE N⁻¹ ω ≤ 3 * (1 + Real.log (1 + x)) := by
            calc |Δ n 1| * lamE N⁻¹ ω ≤ |Δ n 1| * (1 + L n + Real.log (1 + x)) :=
                  mul_le_mul_of_nonneg_left hlamE (abs_nonneg _)
              _ = |Δ n 1| * (1 + Real.log (1 + x)) + |Δ n 1| * L n := by ring
              _ ≤ 1 * (1 + Real.log (1 + x)) + 2 :=
                  add_le_add (mul_le_mul_of_nonneg_right hΔ1n (by linarith)) hΔ1L
              _ ≤ 3 * (1 + Real.log (1 + x)) := by linarith
          nlinarith
        calc |Δ n 1| * |v 1| * |2 * L n - Real.log (a η0 + x ^ 2)|
            ≤ |Δ n 1| * |v 1| * (Mβ * lamE N⁻¹ ω) :=
              mul_le_mul_of_nonneg_left henv (by positivity)
          _ = |v 1| * (|Δ n 1| * (Mβ * lamE N⁻¹ ω)) := by ring
          _ ≤ |v 1| * (Mβ * (3 * (1 + Real.log (1 + x)))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = |v 1| * (3 * Mβ) * (1 + Real.log (1 + x)) := by ring
      calc |S0 ω| ≤ |Δ n 0 * v 0| + |Δ n 1 * v 1 * (2 * L n - Real.log (a η0 + x ^ 2))| := abs_add_le _ _
        _ ≤ |v 0| * (1 + Real.log (1 + x)) + |v 1| * (3 * Mβ) * (1 + Real.log (1 + x)) := add_le_add hA hB'
        _ ≤ (|v 0| + |v 1|) * (1 + 3 * Mβ) * (1 + Real.log (1 + x)) := by
            have q1 : 0 ≤ |v 0| * (3 * Mβ) * (1 + Real.log (1 + x)) := by positivity
            have q2 : 0 ≤ |v 1| * (1 + Real.log (1 + x)) := by positivity
            nlinarith [q1, q2]
    -- the bracket
    have hin : |(ρ - 1) * S0 ω + ρ * (Δ n 1 * v 1 * lam)| ≤
        ((1 + x) ^ 2)⁻¹ * (Q * ((|v 0| + |v 1|) * (1 + Real.log (1 + x)))) := by
      have hw0 : 0 ≤ ((1 + x) ^ 2)⁻¹ := by positivity
      have hV : 0 ≤ |v 0| + |v 1| := by positivity
      have e1 : |(ρ - 1) * S0 ω| ≤ κ' * ((1 + x) ^ 2)⁻¹ * ((|v 0| + |v 1|) * (1 + 3 * Mβ) * (1 + Real.log (1 + x))) := by
        rw [abs_mul]; exact mul_le_mul hρ hS0b (abs_nonneg _) (by positivity)
      have e2 : |ρ * (Δ n 1 * v 1 * lam)| ≤ (1 + κ') * (|v 1| * (κ * ((1 + x) ^ 2)⁻¹)) := by
        rw [abs_mul, abs_mul, abs_mul]
        refine mul_le_mul hρb ?_ (by positivity) (by positivity)
        have : |Δ n 1| * |v 1| ≤ |v 1| := mul_le_of_le_one_left (abs_nonneg _) hΔ1n
        calc |Δ n 1| * |v 1| * |lam| ≤ |v 1| * (κ * ((1 + x) ^ 2)⁻¹) :=
          mul_le_mul this hlamb (abs_nonneg _) (abs_nonneg _)
          _ = _ := rfl
      have h1l : (1 : ℝ) ≤ 1 + Real.log (1 + x) := by linarith
      calc _ ≤ |(ρ - 1) * S0 ω| + |ρ * (Δ n 1 * v 1 * lam)| := abs_add_le _ _
        _ ≤ κ' * ((1 + x) ^ 2)⁻¹ * ((|v 0| + |v 1|) * (1 + 3 * Mβ) * (1 + Real.log (1 + x))) +
            (1 + κ') * (|v 1| * (κ * ((1 + x) ^ 2)⁻¹)) := add_le_add e1 e2
        _ ≤ ((1 + x) ^ 2)⁻¹ * (Q * ((|v 0| + |v 1|) * (1 + Real.log (1 + x)))) := by
            rw [hQ]
            have hv1 : |v 1| ≤ (|v 0| + |v 1|) * (1 + Real.log (1 + x)) := by
              nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
            have hk : 0 ≤ (1 + κ') * κ * ((1 + x) ^ 2)⁻¹ := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hv1 hk]
    -- `e₀² ≤ e^{2B₀}e^{1/2}e^{8Mβ}(1+x)^δ`
    have hsb : |Δ n 0 * u 0 + Δ n 1 * u 1 * (2 * L n - Real.log (a η0 + x ^ 2))| ≤
        |p0| + Mβ * |p1| * lamE N⁻¹ ω := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      calc |p1| * |2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)| ≤ |p1| * (Mβ * lamE N⁻¹ ω) :=
            mul_le_mul_of_nonneg_left henv (abs_nonneg _)
        _ = Mβ * |p1| * lamE N⁻¹ ω := by ring
    have hes : e0 ω ^ 2 ≤ Real.exp (2 * B0) * Real.exp (δ * lamE N⁻¹ ω) := by
      simp only [he0]
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := le_abs_self (Δ n 0 * u 0 + Δ n 1 * u 1 * (2 * L n - Real.log (a η0 + x ^ 2)))
      push_cast
      nlinarith [hp0b]
    have hlam' := exp_mul_lamE_le hδ0 hN1 ω
    have hw4 : ((1 + x) ^ 2)⁻¹ ^ 2 * (1 + x) ^ δ ≤ (1 + x) ^ (-(7 / 2 : ℝ)) := by
      have e1 : ((1 + x) ^ 2)⁻¹ ^ 2 = (1 + x) ^ (-(4 : ℝ)) := by
        rw [Real.rpow_neg hx1.le, ← inv_pow, ← pow_mul]
        norm_num
      rw [e1, ← Real.rpow_add hx1]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hv2 : (|v 0| + |v 1|) ^ 2 ≤ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      nlinarith [sq_abs (v 0), sq_abs (v 1), sq_nonneg (|v 0| - |v 1|), sq_nonneg (v 2)]
    have hin2 : ((ρ - 1) * S0 ω + ρ * (Δ n 1 * v 1 * lam)) ^ 2 ≤
        ((1 + x) ^ 2)⁻¹ ^ 2 * (Q ^ 2 * ((|v 0| + |v 1|) ^ 2 * (1 + Real.log (1 + x)) ^ 2)) := by
      have := pow_le_pow_left₀ (abs_nonneg _) hin 2
      rw [sq_abs] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [hgω, mul_pow]
    calc e0 ω ^ 2 * ((ρ - 1) * S0 ω + ρ * (Δ n 1 * v 1 * lam)) ^ 2
        ≤ (Real.exp (2 * B0) * (Real.exp δ * N ^ δ * (1 + x) ^ δ)) *
          (((1 + x) ^ 2)⁻¹ ^ 2 * (Q ^ 2 * ((|v 0| + |v 1|) ^ 2 * (1 + Real.log (1 + x)) ^ 2))) :=
          mul_le_mul (hes.trans (mul_le_mul_of_nonneg_left hlam' (Real.exp_pos _).le)) hin2 (sq_nonneg _)
            (by positivity)
      _ = Real.exp (2 * B0) * Real.exp δ * N ^ δ * Q ^ 2 * (|v 0| + |v 1|) ^ 2 *
            (1 + Real.log (1 + x)) ^ 2 * (((1 + x) ^ 2)⁻¹ ^ 2 * (1 + x) ^ δ) := by ring
      _ ≤ Real.exp (2 * B0) * Real.exp (1 / 2) * Real.exp (8 * Mβ) * Q ^ 2 * (2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) *
            (1 + Real.log (1 + x)) ^ 2 * (1 + x) ^ (-(7 / 2 : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hδh) (by positivity)) hNδ
              (by positivity) (by positivity)) (sq_nonneg _)) hv2 (sq_nonneg _) (by positivity))
              (sq_nonneg _)) hw4 (by positivity) (by positivity)
      _ = G1 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * ((1 + Real.log (1 + x)) ^ 2 * (1 + x) ^ (-(7 / 2 : ℝ))) := by
          rw [hG1]; ring
  -- integrability of `g²f₀`
  have hbd1 : ∀ ω : EuclideanSpace ℝ (Fin d), (1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) ≤
      (1 + ‖ω‖) ^ (2 : ℝ) * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) := fun ω => by
    have hx1 : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    have hl : 1 + Real.log (1 + ‖ω‖) ≤ 1 + ‖ω‖ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖ω‖ by linarith)
      linarith [norm_nonneg ω]
    have h0' : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by linarith [Real.log_nonneg hx1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ h0' hl 2
  have hbd2 : ∀ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ^ (2 : ℝ) * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)) ≤ 1 := fun ω => by
    have hx1 : 0 < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    rw [← Real.rpow_add hx1]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by norm_num)
  set V2 := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 with hV2
  have hV20 : 0 ≤ V2 := by positivity
  have hg2 : Integrable (fun ω => g ω ^ 2 * P.f0 ω) := by
    refine (hfi.const_mul (G1 * V2)).mono' ((hgm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc g ω ^ 2 * P.f0 ω ≤ (G1 * V2 * ((1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)))) * P.f0 ω :=
          mul_le_mul_of_nonneg_right (hgpt ω) (hf0 ω).le
      _ ≤ G1 * V2 * P.f0 ω := by
          refine mul_le_mul_of_nonneg_right ?_ (hf0 ω).le
          exact mul_le_of_le_one_right (by positivity) ((hbd1 ω).trans (hbd2 ω))
  -- the noisy design density
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω with hkdef
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkC : ∀ ω, k ω ≤ C₀ := fun ω => by
    have h1 := (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
    exact (ENNReal.ofReal_le_ofReal_iff hC₀).1 h1
  -- the matrix decomposition
  set N0 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
    (Δ n 2 * v 2 * Real.exp (Δ n 2 * u 2 / σ0sq)) • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ) with hN0def
  set A0' := specCov volume (C.x n) (fun ω => e0 ω * S0 ω * P.f0 ω) + N0 with hA0'
  set R := specCov volume (C.x n) (fun ω => g ω * P.f0 ω) with hR
  have hI1 : Integrable (fun ω => C.F n u η ω * Sη ω) := by
    have := affF_score_integrable_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u η
      (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n)) (-(Δ n 1 * v 1))
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [hSη]; ring
  have hI0 : Integrable (fun ω => e0 ω * S0 ω * P.f0 ω) := by
    have := affF_score_integrable_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u η0
      (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n)) (-(Δ n 1 * v 1))
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [hS0]; rw [hFe0]; ring
  have hgf : (fun ω => g ω * P.f0 ω) = fun ω => C.F n u η ω * Sη ω - e0 ω * S0 ω * P.f0 ω := by
    funext ω; simp only [hg]; field_simp [(hf0 ω).ne']
  have hAη : specCov volume (C.x n) (fun ω => C.F n u η ω * Sη ω) + N0 = A0' + R := by
    rw [hR, hgf, specCov_sub' (C.x n) hI1 hI0, hA0']
    abel
  -- whitening
  set Wm : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := Cv.wh n Cv.η₀ with hWm
  have hwh : Wm * C.Sig n 0 C.η0 * Wmᵀ = 1 := Cv.wh_whiten n Cv.η₀
  have hsymN0 : N0ᵀ = N0 := by simp [hN0def]
  have hsymA0 : A0'ᵀ = A0' := by rw [hA0', Matrix.transpose_add, specCov_symm, hsymN0]
  have hsymR : Rᵀ = R := specCov_symm _ _
  have hWsym : ∀ X : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ, Xᵀ = X → (Wm * X * Wmᵀ)ᵀ = Wm * X * Wmᵀ := fun X hX => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
  have hgoal : ((C.Sig n 0 C.η0)⁻¹ * (A0' + R) * (C.Sig n 0 C.η0)⁻¹ * (A0' + R)).trace ≤
      (2 * C₃0 + 2 * (2 * G1 * C₀ * Iw)) * V2 := by
    rw [GaussianLean.trace_whiten₂ hwh]
    have hsplit : Wm * (A0' + R) * Wmᵀ = Wm * A0' * Wmᵀ + Wm * R * Wmᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hsplit, ← hs2_of_symm (by rw [Matrix.transpose_add, hWsym _ hsymA0, hWsym _ hsymR])]
    refine (hs2_add_le _ _).trans ?_
    rw [hs2_of_symm (hWsym _ hsymA0), hs2_of_symm (hWsym _ hsymR), ← GaussianLean.trace_whiten₂ hwh,
      ← GaussianLean.trace_whiten₂ hwh]
    have hA0b : ((C.Sig n 0 C.η0)⁻¹ * A0' * (C.Sig n 0 C.η0)⁻¹ * A0').trace ≤ C₃0 * V2 := h0n u hu v
    have hRb : ((C.Sig n 0 C.η0)⁻¹ * R * (C.Sig n 0 C.η0)⁻¹ * R).trace ≤ 2 * G1 * C₀ * Iw * V2 := by
      have hT := P2CovData.trace_specCov_sq_le (C := C) n (P.noisy_F_zero L K xd _ _ σ0sq hσ n) hf0 P.f0_meas
        hgm hg2
      refine hT.trans ?_
      have hdom : ∀ ω, g ω ^ 2 * k ω ≤ G1 * V2 * C₀ *
          ((1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) := fun ω => by
        calc g ω ^ 2 * k ω ≤ (G1 * V2 * ((1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ)))) * C₀ :=
              mul_le_mul (hgpt ω) (hkC ω) (hk0 ω) (by
                have : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
                positivity)
          _ = _ := by ring
      calc ∫ ω, g ω ^ 2 * gramDensEps volume (C.x n) P.f0 C.σ0sq ω
          ≤ ∫ ω, G1 * V2 * C₀ * ((1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-(7 / 2 : ℝ))) :=
            integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
              (hwi.const_mul _) (Eventually.of_forall hdom)
        _ = G1 * V2 * C₀ * Iw := by rw [integral_const_mul]
        _ ≤ 2 * G1 * C₀ * Iw * V2 := by nlinarith [mul_nonneg (mul_nonneg hG10 hC₀0) hIw0]
    nlinarith
  have e : specCov volume (C.x n) (fun ω => C.F n u η ω *
      (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2)))) +
      (Δ n 2 * v 2 * Real.exp (Δ n 2 * u 2 / σ0sq)) • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ) = A0' + R := hAη
  rw [e]
  exact hgoal

end MLEJets.NlBetaW
