import MLEJets.NlBetaQuNear
import MLEJets.NlBetaQuNorming

/-!
# `prop:qumle`, near region: the (V3) clauses for the centred envelopes on separated quasi-uniform designs

Paper: `supp/part1.tex` l.661-667 (proof of `prop:qumle`, *Near region*: "Proposition `prop:quorders` gives (i)–(iii)
of Lemma `pa-lem:verify`"), with `lem:gdhs`(d) (power envelopes) and the moment clause of `prop:quorders`
(`∫m_β⁴dμ_T ≤ Cn`) for the logarithmic envelope.

For the noiseless β-model with the paper's envelopes `w_j = w_{γ_j}` (`wP`), the centred envelopes
`menvC = (1, 1 + |log(1+|ω|) − Lₙ|, w_{γ_j})` and any norming `Δ` with (iii) `Δₐ²∫_{|ω|<K^{1/d}}mₐ² ≤ C`
(`menvβ`) and `Δ → 0`:

* `menvC_le_mBeta`: `m^c_β ≤ (1 + B_L)m_β` when `|Lₙ − log K/d| ≤ B_L` (`m_β = mBeta`);
* `lintegral_μT_le_christ`: `∫g dμ_T ≤ ∫g dμ^χ` (`k_Tf₀ ≤ christDens`, `gd-lem:christ`);
* **`nlbetaN_V3`**: `∫(|Δₐ|m^cₐ)²dμ_T ≤ C` and `∫(|Δₐ|m^cₐ)⁴dμ_T → 0` for every coordinate, given the moment bound
  `∫m_β⁴dμ^χ ≤ C_mK` (the third clause of `cor_verify_d_paper_unknown`);
* **`nlbetaN_V3_paper`**: the same for `Δ = diag(Iₙ)^{-1/2}` under the hypotheses of `cor_verify_d_paper_unknown`
  (via `nlbetaN_norming`), together with `EigBdd`, `Δ → 0` and `|Δ_β|(1 + log(1+Aₙ) + |Lₙ|) → 0` for any band
  `Aₙ = K^{A₀}` (the norming inputs of `nlbetaN_near_hyps`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- `m^c_β = 1 + |log(1+|ω|) − Lₙ| ≤ (1 + B_L)m_β` for `|Lₙ − log K/d| ≤ B_L`, `K ≥ 1`. -/
lemma menvC_le_mBeta (hd : 0 < d) (w : Fin q → E → ℝ) (L : ℕ → ℝ) (Kd : ℕ → ℕ) {BL : ℝ}
    (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (n : ℕ) (hK : 1 ≤ Kd n) (ω : E) :
    P.menvC w L n P.iβ ω ≤ (1 + BL) * MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω := by
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL n)
  have hK1 : (1 : ℝ) ≤ Kd n := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < Kd n := by linarith
  have hm1 := one_le_mBeta (d := d) (Kd n : ℝ) d ω
  have hpos : (0:ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hlog : Real.log ((1 + ‖ω‖) * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) = Real.log (1 + ‖ω‖) - Real.log (Kd n) / d := by
    rw [Real.log_mul hpos.ne' (Real.rpow_pos_of_pos hK0 _).ne', Real.log_rpow hK0]
    ring
  unfold menvC
  simp only [ite_eq_right P.τβ.symm, ite_true]
  have hm : MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω = 1 + |Real.log (1 + ‖ω‖) - Real.log (Kd n) / d| := by
    unfold MLEJets.Part1Partials.mBeta; rw [hlog]
  have htri : |Real.log (1 + ‖ω‖) - L n| ≤ |Real.log (1 + ‖ω‖) - Real.log (Kd n) / d| + BL := by
    have := abs_sub_le (Real.log (1 + ‖ω‖)) (Real.log (Kd n) / d) (L n)
    rw [abs_sub_comm (Real.log (Kd n) / d) (L n)] at this
    linarith [hL n]
  rw [hm] at hm1 ⊢
  nlinarith

/-- The ratio bound of `gd-lem:christ` for `f₀`: `f₀(ω) ≤ (C₀/c₀)(1+|ζ|)^{2β₀}f₀(ω−ζ)`. -/
lemma f0_ratio (ω ζ : E) : P.f0 ω ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) * P.f0 (ω - ζ) := by
  have hβ0 : 0 ≤ P.β0 := by have := P.dim_lt; have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith
  simp only [f0]
  have h1 := P.hi ω
  have h2 := P.lo (ω - ζ)
  have hpos1 : (0:ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hpos2 : (0:ℝ) < 1 + ‖ω - ζ‖ := by linarith [norm_nonneg (ω - ζ)]
  have hpos3 : (0:ℝ) < 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have htri : 1 + ‖ω - ζ‖ ≤ (1 + ‖ζ‖) * (1 + ‖ω‖) := by
    have := norm_sub_le ω ζ
    nlinarith [norm_nonneg ω, norm_nonneg ζ, mul_nonneg (norm_nonneg ω) (norm_nonneg ζ)]
  have hk : (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ (1 + ‖ζ‖) ^ (2 * P.β0) * (1 + ‖ω - ζ‖) ^ (-(2 * P.β0)) := by
    rw [Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos2 _), inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hpos1 _),
      ← Real.mul_rpow hpos3.le hpos1.le]
    exact Real.rpow_le_rpow hpos2.le htri (by linarith)
  have hc0 := P.c0_pos
  calc Real.exp (P.ℓ P.ϑ0 P.η0 ω) ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0)) := h1
    _ ≤ P.C0 * ((1 + ‖ζ‖) ^ (2 * P.β0) * (1 + ‖ω - ζ‖) ^ (-(2 * P.β0))) :=
        mul_le_mul_of_nonneg_left hk P.C0_pos.le
    _ = P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) * (P.c0 * (1 + ‖ω - ζ‖) ^ (-(2 * P.β0))) := by
        field_simp
    _ ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) * Real.exp (P.ℓ P.ϑ0 P.η0 (ω - ζ)) := by
        have : 0 ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) :=
          mul_nonneg (div_nonneg P.C0_pos.le hc0.le) (by positivity)
        gcongr

/-- `∫g dμ_T ≤ ∫g dμ^χ`: the design density is dominated by the Christoffel density (`gd-lem:christ`, even `f₀`,
distinct points). -/
lemma lintegral_μT_le_christ (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) (g : E → ℝ≥0∞) :
    ∫⁻ ω, g ω ∂(P.p1CovC L Kd x Δ).μT n ≤
      ∫⁻ ω, g ω ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n)))) := by
  classical
  refine lintegral_mono' (withDensity_mono (Eventually.of_forall fun ω => ?_)) le_rfl
  exact GaussianLean.gramDens_le_christDens (hx n) (P.integrable_exp _ _) (fun ω => Real.exp_pos _)
    (fun ω => by simp only [f0, P.even]) ω

/-- The power envelopes as radial non-increasing profiles: `ψ(t) = (1 + max(t,0))^{-γ}`. -/
def psiP (γ : ℝ) (t : ℝ) : ℝ := (1 + max t 0) ^ (-γ)

lemma psiP_norm (γ : ℝ) (ω : E) : psiP γ ‖ω‖ = wP γ ω := by
  unfold psiP; rw [max_eq_left (norm_nonneg ω)]; rfl

lemma psiP_antitone {γ : ℝ} (hγ : 0 ≤ γ) : Antitone (psiP γ) := fun s t hst => by
  unfold psiP
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [max_le_max_right 0 hst]) (by linarith)

lemma psiP_mem {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) : 0 ≤ psiP γ t ∧ psiP γ t ≤ 1 := by
  unfold psiP
  exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right t 0]) (by linarith)⟩

/-- **(V3) for the centred envelopes** on designs of distinct points in a bounded set (`lem:gdhs`(d), the moment
clause of `prop:quorders`): with `w_j = w_{γ_j}`, `0 ≤ γ_j`, `|Lₙ − log K/d| ≤ B_L`, (iii)
`Δₐ²∫_{|ω|<K^{1/d}}mₐ² ≤ C` and the moment bound `∫m_β⁴dμ^χ ≤ C_mK`:
`∫(|Δₐ|m^cₐ)²dμ_T ≤ C'` eventually, and, with `Δ → 0`, `∫(|Δₐ|m^cₐ)⁴dμ_T → 0`. -/
theorem nlbetaN_V3 (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (hK : ∀ n, 1 ≤ Kd n) {Dset : Set E} (hDb : Bornology.IsBounded Dset)
    (hxD : ∀ n j, x n j ∈ Dset) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) {BL : ℝ}
    (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    (hiii : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * P.menvβ Kd γ n a ≤ C)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hmom : ∃ Cm : ℝ, ∀ n, 1 ≤ Kd n → ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
      ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n)))) ≤
        ENNReal.ofReal (Cm * Kd n)) :
    (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC (fun j => wP (γ j)) L n a ω) ^ 2)
      ∂(P.p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal C') ∧
    (∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC (fun j => wP (γ j)) L n a ω) ^ 4)
      ∂(P.p1CovC L Kd x Δ).μT n) atTop (𝓝 0)) := by
  classical
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  set w : Fin q → E → ℝ := fun j => wP (γ j)
  set C := P.p1CovC L Kd x Δ
  obtain ⟨Ci, hCi⟩ := hiii
  obtain ⟨Cm, hCm⟩ := hmom
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  set V1 := volume.real (ball (0 : E) 1)
  have hV1 : 0 < V1 := by
    simp only [V1, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  -- `K V₁ ≤ menvβ_β`
  have hmβ : ∀ n, 1 ≤ Kd n → (Kd n : ℝ) * V1 ≤ P.menvβ Kd γ n P.iβ := fun n hn => by
    rw [← integral_ball_one hd]
    unfold menvβ mfun
    simp only [ite_eq_right P.τβ.symm, ite_true]
    refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      |>.mono_set ball_subset_closedBall) ?_ measurableSet_ball fun ω _ => ?_
    · exact ((Wendland.continuous_mBeta (d := d) (by exact_mod_cast hn : (0 : ℝ) < (Kd n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) _) |>.mono_set ball_subset_closedBall
    · have := one_le_mBeta (d := d) (Kd n : ℝ) d ω; nlinarith
  have hΔβK : ∀ᶠ n in atTop, Δ n P.iβ ^ 2 * Kd n ≤ Ci / V1 := by
    filter_upwards [hCi] with n hn
    rw [le_div_iff₀ hV1]
    have := mul_le_mul_of_nonneg_left (hmβ n (hK n)) (sq_nonneg (Δ n P.iβ))
    linarith [hn P.iβ]
  -- the power part via `lem:gdhs`(d): profiles `1` (for `τ`, `β`) and `w_{γ_j}`
  set ψ : Fin q → ℝ → ℝ := fun a => if a = P.iτ ∨ a = P.iβ then fun _ => 1 else psiP (γ a)
  set mp : Fin q → E → ℝ := fun a ω => ψ a ‖ω‖
  have hψ : ∀ a, Antitone (ψ a) := fun a => by
    simp only [ψ]; split_ifs
    · exact fun _ _ _ => le_rfl
    · exact psiP_antitone (hγ a)
  have hψm : ∀ a t, 0 ≤ ψ a t ∧ ψ a t ≤ 1 := fun a t => by
    simp only [ψ]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact psiP_mem (hγ a) t
  -- `m^c_a = mp_a` for `a ≠ β`
  have hmc : ∀ n a ω, a ≠ P.iβ → P.menvC w L n a ω = mp a ω := fun n a ω ha => by
    simp only [menvC, mp, ψ, w]
    by_cases haτ : a = P.iτ
    · simp [haτ]
    · simp [haτ, ha, psiP_norm]
  -- `J_a ≤ menvβ_a`
  have hJ : ∀ n a, 1 ≤ Kd n → ∫ ω in ball (0 : E) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹)), mp a ω ^ 2 ≤ P.menvβ Kd γ n a := by
    intro n a hn
    by_cases hτβ : a = P.iτ ∨ a = P.iβ
    · have e : ∫ ω in ball (0 : E) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹)), mp a ω ^ 2 = (Kd n : ℝ) * V1 := by
        simp only [mp, ψ, ite_eq_left hτβ, one_pow]
        exact integral_ball_one hd
      rw [e]
      rcases hτβ with h | h
      · subst h
        unfold menvβ mfun
        simp only [ite_true, one_pow]
        exact (integral_ball_one hd).symm.le
      · subst h; exact hmβ n hn
    · push Not at hτβ
      unfold menvβ mfun
      simp only [ite_eq_right hτβ.1, ite_eq_right hτβ.2]
      refine le_of_eq (setIntegral_congr_fun measurableSet_ball fun ω _ => ?_)
      simp only [mp, ψ, ite_eq_right (not_or.2 hτβ), psiP_norm]
  obtain ⟨Cp, hCp⟩ := C.L2_of_gdhs hDb (P.C0 / P.c0) (2 * P.β0) (div_nonneg P.C0_pos.le P.c0_pos.le)
    (fun ω ζ => P.f0_ratio ω ζ) (fun ω => by simp only [C, p1CovC_f0, f0, P.even]) hx hxD hK ψ hψ
    (fun a t => (hψm a t).1) (fun a t => (hψm a t).2) (m := mp) (fun a ω => rfl) Δ
    (fun n a => ∫ ω in ball (0 : E) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹)), mp a ω ^ 2) (fun n a => rfl)
    ⟨Ci, hCi.mono fun n hn a => (mul_le_mul_of_nonneg_left (hJ n a (hK n)) (sq_nonneg _)).trans (hn a)⟩
  -- the β part: `(|Δ_β|m^c_β)^k ≤ (1+B_L)^kΔ_β^k m_β^4` (`m_β ≥ 1`, `k ≤ 4`)
  have hβpt : ∀ n (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ ω, ENNReal.ofReal ((|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k) ≤
      ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) *
        ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4) := by
    intro n k hk1 hk4 ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := P.menvC_le_mBeta hd w L Kd hL n (hK n) ω
    have hm0 := P.menvC_nonneg w (fun j ω => (psiP_mem (hγ j) ‖ω‖).1.trans_eq (psiP_norm _ ω)) L n P.iβ ω
    have hm1 := one_le_mBeta (d := d) (Kd n : ℝ) d ω
    have h1 : (|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k ≤
        (|Δ n P.iβ| * ((1 + BL) * MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω)) ^ k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) k
    have h2 : MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ k ≤ MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4 :=
      pow_le_pow_right₀ hm1 hk4
    calc _ ≤ _ := h1
      _ = (1 + BL) ^ k * |Δ n P.iβ| ^ k * MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ k := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hβint : ∀ n (k : ℕ), 1 ≤ k → k ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal ((|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k) ∂C.μT n ≤
        ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k * (Cm * Kd n)) := by
    intro n k hk1 hk4
    calc ∫⁻ ω, ENNReal.ofReal ((|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k) ∂C.μT n
        ≤ ∫⁻ ω, ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) *
            ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4) ∂C.μT n :=
          lintegral_mono fun ω => hβpt n k hk1 hk4 ω
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) *
            ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
            ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n)))) :=
          P.lintegral_μT_le_christ L Kd x Δ hx n _
      _ = ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) * ∫⁻ ω,
            ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
            ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n)))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) * ENNReal.ofReal (Cm * Kd n) := by
          gcongr; exact hCm n (hK n)
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
  set Cm' := max Cm 0
  have hCm' : 0 ≤ Cm' := le_max_right _ _
  have hβbound : ∀ᶠ n in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal ((|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k) ∂C.μT n ≤
        ENNReal.ofReal ((1 + BL) ^ k * Cm' * (Ci / V1) * |Δ n P.iβ| ^ (k - 2)) := by
    filter_upwards [hΔβK] with n hn k hk2 hk4
    refine (hβint n k (by omega) hk4).trans (ENNReal.ofReal_le_ofReal ?_)
    have hK0 : (0:ℝ) ≤ Kd n := Nat.cast_nonneg _
    have h1 : Cm * Kd n ≤ Cm' * Kd n := mul_le_mul_of_nonneg_right (le_max_left _ _) hK0
    have hpow : |Δ n P.iβ| ^ k = |Δ n P.iβ| ^ 2 * |Δ n P.iβ| ^ (k - 2) := by
      rw [← pow_add]; congr 1; omega
    have hsq : |Δ n P.iβ| ^ 2 = Δ n P.iβ ^ 2 := sq_abs _
    calc (1 + BL) ^ k * |Δ n P.iβ| ^ k * (Cm * Kd n)
        ≤ (1 + BL) ^ k * |Δ n P.iβ| ^ k * (Cm' * Kd n) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + BL) ^ k * Cm' * (Δ n P.iβ ^ 2 * Kd n) * |Δ n P.iβ| ^ (k - 2) := by rw [hpow, hsq]; ring
      _ ≤ (1 + BL) ^ k * Cm' * (Ci / V1) * |Δ n P.iβ| ^ (k - 2) := by gcongr
  -- the other coordinates
  have hpw2 : ∀ n a, a ≠ P.iβ → ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 2) ∂C.μT n =
      ∫⁻ ω, ENNReal.ofReal ((Δ n a * mp a ω) ^ 2) ∂(volume.withDensity (C.DT n)) := fun n a ha => by
    refine lintegral_congr fun ω => ?_
    rw [hmc n a ω ha, mul_pow, mul_pow, sq_abs]
  have hpw4 : ∀ n a, a ≠ P.iβ → ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 4) ∂C.μT n ≤
      ENNReal.ofReal (Δ n a ^ 2) * ∫⁻ ω, ENNReal.ofReal ((Δ n a * mp a ω) ^ 2)
        ∂(volume.withDensity (C.DT n)) := fun n a ha => by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), hmc n a ω ha]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := hψm a ‖ω‖
    have h1 : (Δ n a * mp a ω) ^ 2 ≤ Δ n a ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hm.1 hm.2)
    have : (|Δ n a| * mp a ω) ^ 4 = (Δ n a * mp a ω) ^ 2 * (Δ n a * mp a ω) ^ 2 := by
      rw [show (4:ℕ) = 2 + 2 by rfl, pow_add, mul_pow, mul_pow, sq_abs]
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  refine ⟨⟨max Cp ((1 + BL) ^ 2 * Cm' * (Ci / V1)), ?_⟩, fun a => ?_⟩
  · filter_upwards [hCp, hβbound] with n h1 h2 a
    by_cases ha : a = P.iβ
    · subst ha
      refine (h2 2 le_rfl (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact le_max_right _ _
    · rw [hpw2 n a ha]
      exact (h1 a).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · by_cases ha : a = P.iβ
    · subst ha
      have hlim : Tendsto (fun n => ENNReal.ofReal ((1 + BL) ^ 4 * Cm' * (Ci / V1) * |Δ n P.iβ| ^ (4 - 2)))
          atTop (𝓝 0) := by
        have h := (((hΔ P.iβ).abs).pow (4 - 2)).const_mul ((1 + BL) ^ 4 * Cm' * (Ci / V1))
        simpa using ENNReal.tendsto_ofReal h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => bot_le) ?_
      filter_upwards [hβbound] with n h
      exact h 4 (by norm_num) le_rfl
    · have hlim : Tendsto (fun n => ENNReal.ofReal (Δ n a ^ 2) * ENNReal.ofReal Cp) atTop (𝓝 0) := by
        have h := ENNReal.tendsto_ofReal (((hΔ a).pow 2))
        rw [show (0:ℝ) ^ 2 = 0 by norm_num, ENNReal.ofReal_zero] at h
        simpa using ENNReal.Tendsto.mul_const h (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => bot_le) ?_
      filter_upwards [hCp] with n h
      refine (hpw4 n a ha).trans ?_
      have := h a
      gcongr

end NlBetaFamily

end MLEJets.NlBeta
