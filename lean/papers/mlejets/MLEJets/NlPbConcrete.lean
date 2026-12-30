import MLEJets.NlPbLower
import MLEJets.NlPbBook
import MLEJets.NlOrders
import GaussianLean.Fourier.TaperInterior

/-!
# `thm:part2`(a)(iii) and LAN with the paper's norming, on the concrete noisy model, from the paper's assumptions

Paper: `sections/part2.tex`, `thm:part2`(a)(iii) and (b); `supp/part2.tex`, proof of `prop:nlorders`
(*The lower bound in direction `v`*, `M = 1`), Assumptions `ass:nlnondeg`, `ass:quasi` (first part).

* `Dℓ_even`, `DrE_one_zero`, `DrE_one_integrable`: facts about the family `P` (`ℓ` even in `ω` gives even scores;
  `∂_uF/f₀` at `u = 0`, `Δ = 1`, is `(f_{θ₀,η}/f₀)∂ℓ_{θ₀,η}`, integrable against `f₀` by `locDom`).
* `exists_lpr_degree`: an LPR degree `m` with `closeExp d m < 1 - d/(2β)`.
* `Jε_le_bSqP`: `J^ε_{n,j} = ∫_{|ω|≤N_n}w_{γ_j}² ≤ V₁ + b_j(K')²` for `K' ≥ N_n`.
* **`noisy_nlPbInputs`**: all fields of `NlPbInputs` on the noisy model. The test vectors are those of the noisy
  Construction 2 (`constr2HypCN_concrete`) at the paper's `K' = M⁻¹h^{-d/(2β)}` (`M` a fixed constant chosen so
  that `K'_n = n^{1/(2β)} = N_n`), with inner radius `ρ_n = max(2, log K'_n) → ∞`; the noise bound is
  `tv_noise_power_h` (`M` fixed, so `ε_N = O(1)` and `κ_Uϖ⁻¹ ≥ c`); `eq:pb-lower` is `noisy_pb_lower_fixed`
  plus the bookkeeping `nl_err_le`, and the band `1 ≤ |ω| ≤ ρ_n` is `o(B(v))` (`nl_band_le`, `bSqP_logRho_ratio`).
  The Gram condition is `ass:nlnondeg` (the two hypotheses `hbl`, `hgr`).
* **`noisy_hinfo`**: `I_{n,aa} ≥ cJ^ε_{n,a}` for every jet coordinate (`nlorders_lower`), i.e. the jet part of
  `ass:infoeps` is a theorem on quasi-uniform designs.
* **`noisy_lan_paper`**: `thm:part2`(b) on quasi-uniform designs: LAN at `η₀` with `Δₙ = diag(Iₙ)^{-1/2}`, from the
  paper's assumptions only (`noisy_lan_natural` with `noisy_hinfo`).

The assumptions are those of `ass:nlnondeg` (power bounds on `f₀` and on the scores are fields of `P`; slow variation
`SlowVar f₀`; `|∇s_a| ≤ Cw_{γ_a+1}` in the envelope-system form `henv` that it gives, `BoundaryScoreAss.envSys_pow`;
`b_a(K)² ≥ c∫w_{γ_a}²` and the Gram bound), `γ_a ≤ d/2`, `n` distinct locations in a bounded `D` with nonempty
interior and fill distance `≤ Cn^{-1/d}` (`ass:quasi`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open MeasureTheory GaussianLean GaussianLean.R1 GaussianLean.Taper

/-- **Power envelope system from the score bounds of `ass:nlnondeg`** (`|s_a| ≤ C_ew_{γ_a}`,
`|∇s_a| ≤ C_gw_{γ_a+1}`, `0 ≤ γ_a ≤ d/2`): the general form of `BoundaryScoreAss.envSys_pow` (same proof; no
distinguished coordinate), with `C₀ > 0`. -/
theorem envSys_pow_of_grad {d q : ℕ} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ}
    (hdiff : ∀ a, Differentiable ℝ (s a)) {Ce Cg : ℝ} (hCe0 : 0 ≤ Ce) (hCe : ∀ a ω, |s a ω| ≤ Ce * wP (γ a) ω)
    (hCg : ∀ a ω, ‖fderiv ℝ (s a) ω‖ ≤ Cg * wP (γ a + 1) ω) (hγ : ∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2) :
    ∃ C₀ Cs : ℝ, 0 < C₀ ∧ ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (v : Fin q → ℝ),
      EnvSys K (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs := by
  set G : ℝ := (d : ℝ) / 2 + 1 with hGdef
  have hG1 : 1 ≤ G := by simp only [hGdef]; have : (0 : ℝ) ≤ d / 2 := by positivity
                         linarith
  set T : ℝ := (2 : ℝ) ^ G with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by linarith)
  set C₀ : ℝ := max (max (2 * Ce) (max Cg 0 * T)) 1 with hC₀
  have hC₀p : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC₀0 : 0 ≤ C₀ := hC₀p.le
  have hCe2 : 2 * Ce ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hCgT : max Cg 0 * T ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hγG : ∀ a, γ a ≤ G := fun a => by have := (hγ a).2; simp only [hGdef]; linarith
  refine ⟨C₀, T ^ 2, hC₀p, fun K v => ?_⟩
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hnear : ∀ (ω k : EuclideanSpace ℝ (Fin d)), ‖ω - k‖ ≤ ‖k‖ / 2 → ∀ a,
      wP (γ a) ω ≤ T * wP (γ a) k ∧ wP (γ a) k ≤ T * wP (γ a) ω := fun ω k h a =>
    rpow_neg_near h (hγ a).1 (hγG a)
  have hnear1 : ∀ (ω k : EuclideanSpace ℝ (Fin d)), ‖ω - k‖ ≤ ‖k‖ / 2 →
      wP 1 ω ≤ T * wP 1 k ∧ wP 1 k ≤ T * wP 1 ω := fun ω k h =>
    rpow_neg_near h zero_le_one hG1
  have hT0 : 0 < T := by linarith
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω k h => ?_, fun ω k h => ?_, fun ω _ => ?_, fun k _ ω => ?_,
    fun k _ ω h => ?_⟩
  · unfold powM
    exact mul_nonneg hC₀0 (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _))
  · unfold powO
    exact mul_nonneg hC₀0 (Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (wP_nonneg _ _)) (wP_nonneg _ _))
  · -- `m` comparable
    have hup : ∑ a, |v a| * wP (γ a) ω ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e1 := mul_le_mul_of_nonneg_left (hnear ω k h a).1 (abs_nonneg (v a))
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTT (wP_nonneg (γ a) k)) (abs_nonneg (v a))
      nlinarith
    have hlo : ∑ a, |v a| * wP (γ a) k ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e1 := mul_le_mul_of_nonneg_left (hnear ω k h a).2 (abs_nonneg (v a))
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTT (wP_nonneg (γ a) ω)) (abs_nonneg (v a))
      nlinarith
    unfold powM
    have hT2 : 0 < T ^ 2 := by positivity
    constructor
    · rw [inv_mul_le_iff₀ hT2]; nlinarith
    · nlinarith
  · -- `o` comparable
    have hprod : ∀ a, |v a| * wP (γ a) ω * wP 1 ω ≤ T ^ 2 * (|v a| * wP (γ a) k * wP 1 k) ∧
        |v a| * wP (γ a) k * wP 1 k ≤ T ^ 2 * (|v a| * wP (γ a) ω * wP 1 ω) := by
      intro a
      obtain ⟨h1, h2⟩ := hnear ω k h a
      obtain ⟨h3, h4⟩ := hnear1 ω k h
      have := wP_nonneg (γ a) k; have := wP_nonneg (γ a) ω; have := wP_nonneg 1 k; have := wP_nonneg 1 ω
      have hv := abs_nonneg (v a)
      constructor
      · have : wP (γ a) ω * wP 1 ω ≤ (T * wP (γ a) k) * (T * wP 1 k) := mul_le_mul h1 h3 (by positivity) (by positivity)
        nlinarith
      · have : wP (γ a) k * wP 1 k ≤ (T * wP (γ a) ω) * (T * wP 1 ω) := mul_le_mul h2 h4 (by positivity) (by positivity)
        nlinarith
    have hup : ∑ a, |v a| * wP (γ a) ω * wP 1 ω ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) k * wP 1 k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hprod a).1
    have hlo : ∑ a, |v a| * wP (γ a) k * wP 1 k ≤ T ^ 2 * ∑ a, |v a| * wP (γ a) ω * wP 1 ω := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hprod a).2
    unfold powO
    have hT2 : 0 < T ^ 2 := by positivity
    constructor
    · rw [inv_mul_le_iff₀ hT2]; nlinarith
    · nlinarith
  · -- (S1a)
    unfold powM
    calc |∑ b, v b * s b ω| ≤ ∑ b, |v b| * |s b ω| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (Ce * wP (γ b) ω) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hCe b ω) (abs_nonneg _)
      _ = Ce * ∑ b, |v b| * wP (γ b) ω := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ C₀ * ∑ b, |v b| * wP (γ b) ω := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _)
            (wP_nonneg _ _))
          exact le_trans (by linarith) hCe2
  · -- (S1b), Peetre
    rw [finrank_euclideanSpace_fin]
    have hP : 1 ≤ 1 + ‖ω - k‖ := by linarith [norm_nonneg (ω - k)]
    set P : ℝ := (1 + ‖ω - k‖) ^ ((d : ℝ) / 2)
    have hP1 : 1 ≤ P := Real.one_le_rpow hP (by positivity)
    have hb : ∀ b, |s b ω - s b k| ≤ 2 * Ce * P * wP (γ b) k := by
      intro b
      have h1 : wP (γ b) ω ≤ P * wP (γ b) k := by
        unfold wP
        refine (peetre_rpow ω k (hγ b).1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact Real.rpow_le_rpow_of_exponent_le hP (hγ b).2
      have := hCe b ω; have := hCe b k; have := wP_nonneg (γ b) k
      calc |s b ω - s b k| ≤ |s b ω| + |s b k| := abs_sub _ _
        _ ≤ Ce * wP (γ b) ω + Ce * wP (γ b) k := add_le_add (hCe b ω) (hCe b k)
        _ ≤ Ce * (P * wP (γ b) k) + Ce * (P * wP (γ b) k) := by
            gcongr; nlinarith
        _ = 2 * Ce * P * wP (γ b) k := by ring
    unfold powM
    calc |∑ b, v b * s b ω - ∑ b, v b * s b k| = |∑ b, v b * (s b ω - s b k)| := by
          rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
      _ ≤ ∑ b, |v b| * |s b ω - s b k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (2 * Ce * P * wP (γ b) k) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
      _ = P * (2 * Ce * ∑ b, |v b| * wP (γ b) k) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ P * (C₀ * ∑ b, |v b| * wP (γ b) k) := by
          gcongr
          · exact Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
  · -- (S2), mean value theorem on `B(k, |k|/2)`
    have hb : ∀ b, |s b ω - s b k| ≤ ‖ω - k‖ * (max Cg 0 * T * (wP (γ b) k * wP 1 k)) := by
      intro b
      have hconv : Convex ℝ (Metric.closedBall k (‖k‖ / 2)) := convex_closedBall _ _
      have hbd : ∀ ξ ∈ Metric.closedBall k (‖k‖ / 2), ‖fderiv ℝ (s b) ξ‖ ≤ max Cg 0 * T * (wP (γ b) k * wP 1 k) := by
        intro ξ hξ
        rw [Metric.mem_closedBall, dist_eq_norm] at hξ
        have h1 := (rpow_neg_near hξ (by linarith [(hγ b).1] : 0 ≤ γ b + 1)
          (by linarith [hγG b, (hγ b).2] : γ b + 1 ≤ G)).1
        have h1' : wP (γ b + 1) ξ ≤ T * (wP (γ b) k * wP 1 k) := by
          have : wP (γ b + 1) ξ ≤ T * wP (γ b + 1) k := h1
          rwa [wP_add_one (γ b) k] at this
        refine (hCg b ξ).trans ?_
        have := wP_nonneg (γ b + 1) ξ
        calc Cg * wP (γ b + 1) ξ ≤ max Cg 0 * wP (γ b + 1) ξ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) this
          _ ≤ max Cg 0 * (T * (wP (γ b) k * wP 1 k)) := by
              exact mul_le_mul_of_nonneg_left h1' (le_max_right _ _)
          _ = _ := by ring
      have hk : k ∈ Metric.closedBall k (‖k‖ / 2) := Metric.mem_closedBall_self (by positivity)
      have hω : ω ∈ Metric.closedBall k (‖k‖ / 2) := by rw [Metric.mem_closedBall, dist_eq_norm]; exact h
      have := hconv.norm_image_sub_le_of_norm_fderiv_le (fun ξ _ => ((hdiff b) ξ)) hbd hk hω
      rw [Real.norm_eq_abs] at this
      linarith
    unfold powO
    calc |∑ b, v b * s b ω - ∑ b, v b * s b k| = |∑ b, v b * (s b ω - s b k)| := by
          rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
      _ ≤ ∑ b, |v b| * |s b ω - s b k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ b, |v b| * (‖ω - k‖ * (max Cg 0 * T * (wP (γ b) k * wP 1 k))) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
      _ = ‖ω - k‖ * (max Cg 0 * T * ∑ b, |v b| * wP (γ b) k * wP 1 k) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      _ ≤ ‖ω - k‖ * (C₀ * ∑ b, |v b| * wP (γ b) k * wP 1 k) := by
          gcongr
          · exact Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (abs_nonneg _) (wP_nonneg _ _))
              (wP_nonneg _ _)

end MLEJets.Part1Lower

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The scores of an even log-density are even. -/
lemma Dℓ_even (θ : Fin q → ℝ) (η : P2Vec r) (ω : E) : P.Dℓ θ η (-ω) = P.Dℓ θ η ω := by
  have h : (fun t => P.ℓ t η (-ω)) = fun t => P.ℓ t η ω := funext fun t => P.even t η ω
  have h2 := P.d1 θ η ω
  rw [← h] at h2
  exact (P.d1 θ η (-ω)).unique h2

/-- `|∂_bℓ₀| ≤ C_ℓw_{γ_b}`, in the `wP` form. -/
lemma Dℓ_le_wP (b : Fin q) (ω : E) : |P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)| ≤ P.Cℓ * wP (P.γ b) ω := by
  have := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem b ω
  simpa only [wN, wP, abs_norm] using this

lemma DrE_one_zero (n : ℕ) (η : P2Vec r) (ω : E) (a : Fin q) :
    P.DrE (fun _ _ => 1) n 0 η ω (Pi.single a 1) =
      Real.exp (P.ℓ P.θ0 η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) * P.Dℓ P.θ0 η ω (Pi.single a 1) := by
  rw [DrE_single, p3Loc_zero, one_mul]

lemma DrE_one_integrable (n : ℕ) (η : P2Vec r) (a : Fin q) :
    Integrable fun ω : E => P.DrE (fun _ _ => 1) n 0 η ω (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
  obtain ⟨ε, hε, C, hC⟩ := P.locDom P.θ0 η
  have heq : (fun ω : E => P.DrE (fun _ _ => 1) n 0 η ω (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)) =
      fun ω => P.Dℓ P.θ0 η ω (Pi.single a 1) * Real.exp (P.ℓ P.θ0 η ω) := by
    funext ω
    rw [DrE_one_zero]
    field_simp
  rw [heq]
  refine ((P.integrable_exp P.θ0 η).const_mul C).mono'
    ((P.measD _ _ _).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right ((hC P.θ0 (mem_ball_self hε) ω).2 a) (Real.exp_pos _).le

/-- An LPR degree with `d ≤ m`, `2β < 2m+2+d` and `closeExp d m < 1 - d/(2β)`. -/
lemma exists_lpr_degree {β : ℝ} (hβ : (d : ℝ) < 2 * β) :
    ∃ m : ℕ, d ≤ m ∧ 2 * β < 2 * (m : ℝ) + 2 + d ∧ closeExp d m < 1 - d / (2 * β) := by
  have hβ0 : 0 < 2 * β := lt_of_le_of_lt (Nat.cast_nonneg d) hβ
  have hpos : 0 < 1 - d / (2 * β) := by rw [sub_pos, div_lt_one hβ0]; exact hβ
  have h0 : Tendsto (fun m : ℕ => closeExp d m) atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ => (m : ℝ) + 1 + d) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [closeExp] using (tendsto_const_nhds (x := 2 * (d : ℝ))).div_atTop hden
  obtain ⟨m, hm1, hm2, hm3⟩ := ((eventually_ge_atTop d).and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop β
    |>.and (h0.eventually (gt_mem_nhds hpos)))).exists
  exact ⟨m, hm1, by linarith [(by positivity : (0 : ℝ) ≤ d)], hm3⟩

/-- `J^ε_{n,j} ≤ ∫_{|ω|≤1}w_{γ_j}² + b_j(K')²` whenever `1 ≤ N_n ≤ K'`. -/
lemma Jε_le_bSqP (n : ℕ) (j : Fin q) {Kp : ℝ} (h1 : 1 ≤ ((K n : ℕ) : ℝ) ^ P.s⁻¹)
    (hN : ((K n : ℕ) : ℝ) ^ P.s⁻¹ ≤ Kp) :
    P.Jε K n j ≤ (∫ ω in (closedAnnulus 0 1 : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ j))) + bSqP d (P.γ j) Kp := by
  set R := ((K n : ℕ) : ℝ) ^ P.s⁻¹
  have hint : IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ j))) (closedBall 0 R) :=
    ((continuous_const.add continuous_norm).rpow_const fun ω =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne').continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hnn : ∀ ω : E, 0 ≤ (1 + ‖ω‖) ^ (-(2 * P.γ j)) := fun ω => by positivity
  have hJ : P.Jε K n j = ∫ ω in closedBall (0 : E) R, (1 + ‖ω‖) ^ (-(2 * P.γ j)) := by
    simp only [Jε]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint.aestronglyMeasurable]
  have hset : (closedBall (0 : E) R) = closedAnnulus 0 R := by
    ext ω; simp [closedAnnulus, mem_closedBall, dist_zero_right]
  rw [hJ, hset]
  refine (setIntegral_closedAnnulus_split_le volume hnn (integrableOn_wpow_closedAnnulus _ _ _ _) zero_le_one h1).trans
    (add_le_add le_rfl ?_)
  rw [bSqP_eq]
  exact setIntegral_mono_set (integrableOn_wpow_closedAnnulus _ _ _ _) (Eventually.of_forall hnn)
    (Eventually.of_forall fun ω hω => ⟨hω.1, hω.2.trans hN⟩)

/-- With `h = C'y^{-1/d}` and `M⁻¹ = C'^{d/(2β)}`: `M⁻¹(h^{-d})^{1/(2β)} = y^{1/(2β)}`. -/
lemma kp_scale_eq (hd : 0 < d) {β C' y : ℝ} (hC : 0 < C') (hy : 0 < y) :
    C' ^ ((d : ℝ) / (2 * β)) * ((C' * y ^ (-(1 / (d : ℝ)))) ^ (-(d : ℝ))) ^ (1 / (2 * β)) = y ^ (1 / (2 * β)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : (C' * y ^ (-(1 / (d : ℝ)))) ^ (-(d : ℝ)) = C' ^ (-(d : ℝ)) * y := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le]
    congr 1
    rw [show -(1 / (d : ℝ)) * -(d : ℝ) = 1 by field_simp, Real.rpow_one]
  rw [h1, Real.mul_rpow (Real.rpow_nonneg hC.le _) hy.le, ← Real.rpow_mul hC.le, ← mul_assoc, ← Real.rpow_add hC,
    show (d : ℝ) / (2 * β) + -(d : ℝ) * (1 / (2 * β)) = 0 by ring, Real.rpow_zero, one_mul]

/-- `y^{1/(2β)} ≤ (C'y^{-1/d})^{-(1-a)}` for large `y`, when `a < 1 - d/(2β)`. -/
lemma kp_scale_le (hd : 0 < d) {β C' a : ℝ} (hβ : 0 < β) (hC : 0 < C') (ha : a < 1 - d / (2 * β)) :
    ∀ᶠ y : ℝ in atTop, y ^ (1 / (2 * β)) ≤ (C' * y ^ (-(1 / (d : ℝ)))) ^ (-(1 - a)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set δ : ℝ := (1 - a) / d - 1 / (2 * β)
  have hδ : 0 < δ := by
    have : (d : ℝ) / (2 * β) = d * (1 / (2 * β)) := by ring
    have h2 : d * (1 / (2 * β)) < 1 - a := by linarith
    simp only [δ, sub_pos, lt_div_iff₀ hd0]; linarith
  filter_upwards [(tendsto_rpow_atTop hδ).eventually_ge_atTop (C' ^ (1 - a)), eventually_gt_atTop (0 : ℝ)]
    with y hy hy0
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hy0.le _), ← Real.rpow_mul hy0.le,
    show -(1 / (d : ℝ)) * -(1 - a) = 1 / (2 * β) + δ by simp only [δ]; field_simp; ring,
    Real.rpow_add hy0]
  have hp : 0 < y ^ (1 / (2 * β)) := Real.rpow_pos_of_pos hy0 _
  have hc : C' ^ (-(1 - a)) * C' ^ (1 - a) = 1 := by rw [← Real.rpow_add hC]; simp
  have hcpos : 0 < C' ^ (-(1 - a)) := Real.rpow_pos_of_pos hC _
  calc y ^ (1 / (2 * β)) = C' ^ (-(1 - a)) * (y ^ (1 / (2 * β)) * C' ^ (1 - a)) := by
        rw [mul_comm (y ^ _), ← mul_assoc, hc, one_mul]
    _ ≤ C' ^ (-(1 - a)) * (y ^ (1 / (2 * β)) * y ^ δ) := by gcongr

set_option maxHeartbeats 2000000 in
/-- **`prop:nlorders`, all inputs on the noisy model** (`NlPbInputs` with `menv = J^ε`, `B(v) = ∑v_a²b_a(K'_n)²`,
`S = ∫_{1≤|ω|≤K'_n}s_v²`), from the paper's assumptions (see the module docstring). -/
theorem noisy_nlPbInputs (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (henv : ∃ C₀ Cs : ℝ, 0 < C₀ ∧ ∀ (S : Set E) (vj : Fin q → ℝ),
      EnvSys S (fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
        (powM C₀ (fun b => |vj b|) P.γ) (powO C₀ (fun b => |vj b|) P.γ) Cs)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ (b2 : ℕ → Fin (q + 1) → ℝ) (Sf : ℕ → (Fin (q + 1) → ℝ) → ℝ) (τ : ℝ → ℝ),
      NlPbInputs (P.rawInfo K x σ0sq) (Fin.last q) (fun n => Fin.lastCases (0 : ℝ) fun j => P.Jε K n j) b2 Sf
        (fun _ => Sf) τ := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set β : ℝ := P.s / 2 with hβdef
  have h2β : 2 * β = P.s := by ring
  have hβ : (d : ℝ) < 2 * β := by rw [h2β]; exact P.s_gt
  have hβ0 : 0 < β := by linarith
  obtain ⟨C₀, Cs, hC₀, henv'⟩ := henv
  -- the density
  have hflo : ∀ ω : E, P.c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ (P.cov K x fun _ _ => 1).f0 ω := fun ω => by
    rw [h2β]; exact P.lo ω
  have hfup : ∀ ω : E, (P.cov K x fun _ _ => 1).f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [h2β]; exact P.hi ω
  have hC0 : 0 < P.C0 := by
    have h := (P.lo 0).trans (P.hi 0)
    have : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-P.s) := by positivity
    nlinarith [P.c0_pos]
  have hf : DensityRatio (fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω)) (P.C0 / P.c0) (2 * β) :=
    densityRatio_of_power P.c0_pos hβ0.le (Real.measurable_exp.comp (P.meas _ _)) hflo hfup
  have heven : ∀ ω : E, (P.cov K x fun _ _ => 1).f0 (-ω) = (P.cov K x fun _ _ => 1).f0 ω := fun ω => by
    show Real.exp _ = Real.exp _; rw [P.even]
  -- the scores
  have hsenv : ∀ b (ω : E), |P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)| ≤ P.Cℓ * wP (P.γ b) ω := fun b ω => by
    have := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem b ω
    simpa only [wN, wP, abs_norm] using this
  have hsm : ∀ b, Measurable fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) := fun b => P.measD _ _ _
  have hseven : ∀ b (ω : E), P.Dℓ P.θ0 P.η0 (-ω) (Pi.single b 1) = P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) :=
    fun b ω => by rw [P.Dℓ_even]
  have hDs : ∀ n b (ω : E), P.DrE (fun _ _ => 1) n 0 (P.cov K x fun _ _ => 1).η0 ω (Pi.single b 1) =
      P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) := fun n b ω => by
    show P.DrE (fun _ _ => 1) n 0 P.η0 ω (Pi.single b 1) = _
    rw [DrE_one_zero, div_self (Real.exp_pos _).ne', one_mul]
  have hdri : ∀ n η a, Integrable fun ω : E =>
      P.DrE (fun _ _ => 1) n 0 η ω (Pi.single a 1) * (P.cov K x fun _ _ => 1).f0 ω :=
    fun n η a => P.DrE_one_integrable n η a
  -- the taper
  obtain ⟨c, hc⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c (r := ε / 4) (by positivity)
  set K₂ : Set E := closedBall c (ε / 2)
  have hK₂D : K₂ ⊆ D := (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  have hK₂ : tsupport χ ⊆ interior K₂ :=
    hχs.trans ((ball_subset_ball (by linarith)).trans (interior_maximal ball_subset_closedBall isOpen_ball))
  obtain ⟨a0, L, hL, hcube⟩ := GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 L := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c, by rw [hχc]; exact one_ne_zero⟩
  -- the LPR degree
  obtain ⟨m, hmd, hβm, ham⟩ := exists_lpr_degree hβ
  -- the design scale `h_n = C'K_n^{-1/d}` and `K'_n = M⁻¹h_n^{-d/(2β)} = K_n^{1/(2β)}`
  set Ch' : ℝ := max Ch 1
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKmT : Tendsto Km atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hK
  set h : ℕ → ℝ := fun n => Ch' * Km n ^ (-(1 / (d : ℝ)))
  have hh : ∀ n, 0 < h n := fun n => mul_pos hCh' (Real.rpow_pos_of_pos (hKm0 n) _)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hKmT).const_mul Ch'
    simpa [h] using this
  set M : ℝ := (Ch' ^ ((d : ℝ) / (2 * β)))⁻¹
  have hM : 0 < M := inv_pos.2 (Real.rpow_pos_of_pos hCh' _)
  set Kp : ℕ → ℝ := fun n => M⁻¹ * (h n ^ (-(d : ℝ))) ^ (1 / (2 * β))
  have hKpeq : ∀ n, Kp n = Km n ^ (1 / (2 * β)) := fun n => by
    simp only [Kp, M, inv_inv, h]; exact kp_scale_eq hd0 hCh' (hKm0 n)
  have hKpT : Tendsto Kp atTop atTop := by
    refine ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * β))).comp hKmT).congr fun n => ?_
    simp only [Function.comp, hKpeq]
  have hKp_le : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m)) := by
    filter_upwards [hKmT.eventually (kp_scale_le hd0 hβ0 hCh' ham)] with n hn
    rw [hKpeq]; exact hn
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist ((P.cov K x fun _ _ => 1).x n i) y ≤ h n := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y (hK₂D hy)
    refine ⟨i, hi.trans ?_⟩
    simp only [h, Km, max_eq_left hn1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  -- the inner radius `ρ_n = max(2, log K'_n)`
  set ρ : ℕ → ℝ := fun n => max 2 (Real.log (Kp n))
  have hρ1 : ∀ n, 1 ≤ ρ n := fun n => le_trans (by norm_num) (le_max_left _ _)
  have hρT : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hKpT)
  have hρK : ∀ ρ₀ : ℝ, ∀ᶠ n in atTop, ρ₀ < ρ n ∧ ρ n ≤ Kp n := fun ρ₀ => by
    filter_upwards [hρT.eventually_gt_atTop ρ₀, hKpT.eventually_ge_atTop 2] with n hn hn2
    refine ⟨hn, max_le hn2 ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Kp n); linarith
  -- the noisy Construction 2
  obtain ⟨k, e, he, Wh', ε', εU, CN, hε', hεU0, hεU, hCN, hC2⟩ :=
    constr2HypCN_concrete (P.cov K x fun _ _ => 1) hd P.c0_pos hC0 hβ hflo hfup heven hχ hne h1 a0 hL hsupp hK₂ m
      hmd hβm (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) P.γ P.γ_nonneg hγd P.Cℓ_nonneg hsenv hsm hseven hC₀
      hx h hh hh0 hfill' (P.DrE fun _ _ => 1) ρ hdri hDs Kp hKp_le
      ((hKpT.eventually_ge_atTop 0))
  -- the noise bound (`lem:tv-noise`, `M` fixed)
  set CN' : ℝ := Real.sqrt (CN * 2 ^ (2 * β) * M ^ (-(2 * β)))
  have hεN : ∀ᶠ n in atTop, Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β)) ≤ CN' := by
    filter_upwards [hKpT.eventually_ge_atTop 1] with n hn
    refine Real.sqrt_le_sqrt ?_
    have := tv_noise_power_h hβ0 hM (hh n) hCN (dd := (d : ℝ)) hn
    rwa [Real.rpow_natCast] at this
  -- `eq:pb-lower` at fixed `R`, `η`
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hfix⟩ := P.noisy_pb_lower_fixed K x σ0sq hσ P.γ C₀ hf hslow hχ hne a0 hL
    hsupp h1 (aτ := 2 * β + (d : ℝ) / 2) le_rfl Cs CN' henv'
  -- the bookkeeping
  obtain ⟨C', hC', herr⟩ := nl_err_le hd0 P.γ (fun a => ⟨P.γ_nonneg a, hγd a⟩) (C₀ := C₀) hCc hCb
  obtain ⟨oB, hoB, hband⟩ := nl_band_le hd0 P.γ (fun a => ⟨P.γ_nonneg a, hγd a⟩)
    (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) (fun a ω _ => hsenv a ω) hKpT
    (ρ := ρ) (fun a => bSqP_logRho_ratio hd0 (P.γ_nonneg a) (hγd a) hKpT)
  -- the objects of `NlPbInputs`
  set b2 : ℕ → Fin (q + 1) → ℝ := fun n => Fin.lastCases (0 : ℝ) fun j => bSqP d (P.γ j) (Kp n)
  set Sf : ℕ → (Fin (q + 1) → ℝ) → ℝ := fun n v =>
    ∫ ω in (closedAnnulus 1 (Kp n) : Set E), (∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2
  have hnlB : ∀ n v, nlB (b2 n) v = ∑ j : Fin q, v j.castSucc ^ 2 * bSqP d (P.γ j) (Kp n) := fun n v => by
    simp only [nlB, b2, Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
  refine ⟨b2, Sf, fun R => tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R, ⟨?_, tauR_taper_tendsto hχ _, ?_, ?_, ?_, ?_⟩⟩
  · -- `pb`
    refine ⟨κ, C' * q, hκ, by positivity, fun R hR η hη0 hη1 => ?_⟩
    obtain ⟨o, ho, herrn⟩ := herr Kp ε' ρ (√d * (2 * Real.pi / L)) R η
      (tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R) hKpT hε' (by positivity) (hρK _) hρ1 hη0 hη1
    have hbig : ∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n :=
      hρT.eventually_ge_atTop _
    have hfixn := hfix k e he Wh' Kp ρ ε' εU (fun n => Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β))) hC2 hεU0
      hεU (fun n => Real.sqrt_nonneg _) hεN R η (by linarith) hη0 hη1 hbig
    refine ⟨fun n => o n + oB n, by simpa using ho.add hoB, ?_⟩
    filter_upwards [hfixn, herrn, hband, hρK 0] with n hf1 hf2 hf3 hρn v hv
    set g : E → ℝ := fun ω => ∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)
    have hgm : Measurable g := Finset.measurable_sum _ fun b _ => (hsm b).const_mul _
    have hgb : ∀ ω, |g ω| ≤ ∑ b : Fin q, |v b.castSucc| * P.Cℓ := fun ω => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((hsenv b ω).trans ?_) (abs_nonneg _)
      have := wP_nonneg (P.γ b) ω
      have : wP (P.γ b) ω ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
        (by linarith [P.γ_nonneg b])
      nlinarith [P.Cℓ_nonneg]
    have hint : IntegrableOn (fun ω => g ω ^ 2) (closedAnnulus 1 (Kp n) : Set E) := by
      refine Measure.integrableOn_of_bounded (M := (∑ b : Fin q, |v b.castSucc| * P.Cℓ) ^ 2)
        ((measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 (Kp n) : Set E)) =>
          (mem_closedBall_zero_iff.2 hω.2 : ω ∈ closedBall (0 : E) (Kp n)))).trans_lt measure_closedBall_lt_top).ne
        (hgm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω) 2
    have hsplit := setIntegral_closedAnnulus_split_le volume (fun ω => sq_nonneg (g ω)) hint (hρ1 n) hρn.2
    have hBd0 : 0 ≤ ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ^ 2 :=
      setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
    have h2 := hf2 (fun b => v b.castSucc)
    have h3 := hf3 (fun b => v b.castSucc)
    have h1' := hf1 v hv
    rw [hnlB]
    simp only [Sf]
    set X := ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), g ω ^ 2
    set Bd := ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ^ 2
    set Sfn := ∫ ω in (closedAnnulus 1 (Kp n) : Set E), g ω ^ 2
    set B := ∑ j : Fin q, v j.castSucc ^ 2 * bSqP d (P.γ j) (Kp n)
    set El := ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b.castSucc|) P.γ)
      (powO C₀ (fun b => |v b.castSucc|) P.γ)
    set Ed := EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n)
      (powM C₀ (fun b => |v b.castSucc|) P.γ) (powO C₀ (fun b => |v b.castSucc|) P.γ)
    have hkey : (1 - η) * Sfn - (η⁻¹ * (C' * q) * tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R ^ 2 +
        (o n + oB n)) * B ≤ (1 - η) * (X - El) - η⁻¹ * Ed := by
      have hη' : 0 ≤ 1 - η := by linarith
      have e1 : (1 - η) * Sfn ≤ (1 - η) * Bd + (1 - η) * X := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hη'
      have e2 : (1 - η) * Bd ≤ Bd := by nlinarith
      nlinarith
    calc κ / 2 * ((1 - η) * Sfn - (η⁻¹ * (C' * q) * tauR (angFT (cplx χ)) (2 * β + (d : ℝ) / 2) R ^ 2 +
          (o n + oB n)) * B) ≤ κ / 2 * ((1 - η) * (X - El) - η⁻¹ * Ed) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ _ := by linarith
  · -- `band` (the band is absorbed into `pb`)
    exact fun R _ => ⟨0, Eventually.of_forall fun n v _ => by simp⟩
  · -- `gram` (`ass:nlnondeg`)
    obtain ⟨cb, hcb, hbl'⟩ := hbl
    obtain ⟨lam, hlam, hgr'⟩ := hgr
    refine ⟨lam * cb / 2, by positivity, ?_⟩
    filter_upwards [hKpT.eventually hbl', hKpT.eventually hgr'] with n hb hg v _
    rw [hnlB]
    refine le_trans ?_ (hg fun b => v b.castSucc)
    rw [show 2 * (lam * cb / 2) = lam * cb by ring, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hlam.le
    rw [bSqP_eq]
    have := mul_le_mul_of_nonneg_left (hb j) (sq_nonneg (v j.castSucc))
    nlinarith
  · -- `bdiv`
    intro a ha
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    simp only [b2, Fin.lastCases_castSucc]
    exact (bSqP_tendsto_atTop hd0 (P.γ_nonneg j) (hγd j)).comp hKpT
  · -- `bN`: `K'_n ≥ N_n`
    refine ⟨1 / 2, by norm_num, ?_⟩
    have hV : ∀ᶠ n in atTop, ∀ j : Fin q,
        (∫ ω in (closedAnnulus 0 1 : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ j))) ≤ bSqP d (P.γ j) (Kp n) :=
      eventually_all.2 fun j => ((bSqP_tendsto_atTop hd0 (P.γ_nonneg j) (hγd j)).comp hKpT).eventually_ge_atTop _
    have hs' : 0 ≤ P.s⁻¹ := inv_nonneg.2 (by linarith)
    filter_upwards [hV, hK.eventually_ge_atTop 1] with n hVn hn1 a ha
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    simp only [b2, Fin.lastCases_castSucc]
    have hN1 : 1 ≤ ((K n : ℕ) : ℝ) ^ P.s⁻¹ := Real.one_le_rpow hn1 hs'
    have hNK : ((K n : ℕ) : ℝ) ^ P.s⁻¹ ≤ Kp n := by
      rw [hKpeq, show 1 / (2 * β) = P.s⁻¹ by rw [h2β, one_div]]
      exact Real.rpow_le_rpow (by positivity) (le_max_left _ _) hs'
    have := P.Jε_le_bSqP K n j hN1 hNK
    linarith [hVn j]


/-- **`prop:nlorders` on the noisy model, quasi-uniform designs**: the jet part of `ass:infoeps`,
`I_{n,aa} ≥ cJ^ε_{n,a} = c∫_{|ω|≤N_n}w_{γ_a}²`, from the paper's assumptions (`nlorders_lower`). -/
theorem noisy_hinfo (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
  obtain ⟨Cg, hCg⟩ := hgrad
  have henv := envSys_pow_of_grad (s := fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) hdiff P.Cℓ_nonneg
    (fun b ω => P.Dℓ_le_wP b ω) hCg (fun b => ⟨P.γ_nonneg b, by linarith [hγd b]⟩)
  obtain ⟨b2, Sf, τ, hin⟩ := P.noisy_nlPbInputs K x σ0sq hσ hd hγd hslow henv hbl hgr hDi hx hK hfill
  obtain ⟨c, hc, hlow⟩ := nlorders_lower hin
  refine ⟨c, hc, hlow.mono fun n hn j => ?_⟩
  have h := hn (Pi.single (Fin.castSucc j) 1) (by simp [Fin.castSucc_ne_last])
  have e1 : ∑ a, (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (q + 1) → ℝ) a ^ 2 *
      (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) = P.Jε K n j := by
    rw [Finset.sum_eq_single (Fin.castSucc j) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e2 : (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
      (P.rawInfo K x σ0sq n *ᵥ Pi.single (Fin.castSucc j) 1) = P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
    simp
  rw [e1, e2] at h
  exact h

/-- **`thm:part2`(b) at `η₀` on quasi-uniform designs, from the paper's assumptions**: the noisy model normed by
`Δₙ = diag(Iₙ)^{-1/2}` is LAN at `η₀`, and its norming is eventually exactly `diag(Iₙ)^{-1/2}`. -/
theorem noisy_lan_paper (hσ : 0 < σ0sq) (A : P2Atoms (q + 1) r K) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    let M := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).toModel A
    M.LAN M.η0 ∧ ∀ᶠ n in atTop, ∀ a, M.Δ n a = (Real.sqrt (M.Info n 0 M.η0 a a))⁻¹ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact P.noisy_lan_natural K x σ0sq hσ A hU hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)

end MLEJets.Bridge.P1ScoreFamily
