import MLEJets.Bridge.P1CorVerifyGridEnv
import MLEJets.Bridge.P1CorVerifyGridWitness

/-!
# `cor:verify`(c) on grids: the witness through the full route

Paper: `supp/part1.tex`, Corollary `cor:verify`(c).

* `exp_sub_one_sq_ge`: `e^{-2T}t² ≤ (eᵗ-1)²` for `|t| ≤ T`.
* `P1ScoreLocal'.rGrid_ret_scale`: for a scale coordinate on a retraction extension, `r_u ≡ e^{Δₙu}-1` on the grid,
  `Δₙ = (Kₙ/2)^{-1/2}`.
* **`P1ScoreLocal'.globalAss_ret_scale`**: `ass:global` (`∫_{C_h} r_u² ≥ c|u|²`) for a scale coordinate, whenever
  `|C_h| = (2π/h)^d ≥ κ Kₙ`.
* **`cor_verify_c_witness_full`**: the smooth witness of `cor_verify_c_witness` satisfies every hypothesis of
  `P1ScoreLocal'.cor_verify_c_main1b_full`, with `ass:global` derived (not assumed), the `ω`-gradient bounds of
  `ℓ_ϑ` at every `ϑ ∈ Θ`, and `L_ϑ = L_{ϑ₀}`. Conclusions: `ass:info`, `ass:ident` and the ML clause of `thm:main1`(b).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
open GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `e^{-2T}t² ≤ (eᵗ-1)²` for `|t| ≤ T`. -/
lemma exp_sub_one_sq_ge {t T : ℝ} (hT : |t| ≤ T) : Real.exp (-2 * T) * t ^ 2 ≤ (Real.exp t - 1) ^ 2 := by
  have hT0 : 0 ≤ T := (abs_nonneg t).trans hT
  have key : Real.exp (-T) * |t| ≤ |Real.exp t - 1| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
      have h1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith [Real.add_one_le_exp t]
    · rw [abs_of_neg ht, abs_of_neg (by have := Real.exp_lt_exp.2 ht; rw [Real.exp_zero] at this; linarith : Real.exp t - 1 < 0)]
      have h1 : Real.exp (-T) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith [neg_abs_le t])
      have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have h4 : Real.exp t * (1 - t) ≤ 1 := by
        calc Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = 1 := h3
      nlinarith [Real.exp_pos t]
  have hsq := pow_le_pow_left₀ (by positivity) key 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  rw [show Real.exp (-2 * T) = Real.exp (-T) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
  exact hsq

/-- `vol(C_h) = (2π/h)^d`. -/
lemma volume_real_Ch {h : ℝ} (hh : 0 < h) : volume.real (Ch h : Set E) = (2 * π / h) ^ d := by
  rw [MLEJets.PcLower.Ch_eq_preimage hh, measureReal_def,
    (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage
      (show MeasurableSet (gridCube (d := d) h 0) from measurableSet_Icc).nullMeasurableSet]
  exact volume_gridCube_zero hh

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' 1 N d)

/-- `foldE` is homogeneous. -/
lemma foldE_const_mul (h c : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : E) :
    foldE h (fun v => c * f v) ω = c * foldE h f ω := by
  unfold foldE foldSum; exact tsum_mul_left

/-- **For a scale coordinate on a retraction extension, `r_u ≡ e^{Δₙu}-1` on the grid**, `Δₙ = (Kₙ/2)^{-1/2}`. -/
lemma rGrid_ret_scale (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) {Θ : Set (Fin 1 → ℝ)}
    (hΘW : Θ ⊆ D.W) (hscale : ∀ θ ∈ Θ, ∀ ω, P.ℓ θ P.η0 ω = (θ 0 - P.θ0 0) + P.ℓ P.θ0 P.η0 ω)
    (h : ℕ → ℝ) (n : ℕ) (hh : 0 < h n) (hh1 : h n ≤ 1) (v : P3Vec 1)
    (hv : WithLp.ofLp v ∈ (D.extend R hR).locSet ((D.extend R hR).Δn K x hx) Θ n) (ω : E) :
    (D.extend R hR).rGrid ((D.extend R hR).Δn K x hx) h n v ω = Real.exp (1 / √(K n / 2) * WithLp.ofLp v 0) - 1 := by
  set Pe := D.extend R hR
  set θ := p3Loc Pe.θ0 (Pe.Δn K x hx n) (WithLp.ofLp v) with hθ
  have hθΘ : θ ∈ Θ := hv
  have hη : P.η0 ∈ P.toLocal.HR R := ⟨P.η0_mem, mem_ball_self hR⟩
  have hΔ : Pe.Δn K x hx n 0 = 1 / √(K n / 2) := P.Δn_ret D hR hx hu n 0
  have ht : θ 0 - P.θ0 0 = 1 / √(K n / 2) * WithLp.ofLp v 0 := by
    simp only [hθ, p3Loc, Pi.add_apply, hΔ]; show P.θ0 0 + _ - P.θ0 0 = _; ring
  have hf : Pe.fLoc (Pe.Δn K x hx) n (WithLp.ofLp v) = fun w => Real.exp (θ 0 - P.θ0 0) * Pe.f0R w := by
    funext w
    show Real.exp (D.ℓe R θ P.η0 _) = Real.exp (θ 0 - P.θ0 0) * Real.exp (D.ℓe R P.θ0 P.η0 _)
    have h1 : D.ℓe R θ P.η0 (WithLp.toLp 2 w) = P.ℓ θ P.η0 (WithLp.toLp 2 w) := D.ℓe_eq R hR (hΘW hθΘ) hη _
    have h2 : D.ℓe R P.θ0 P.η0 (WithLp.toLp 2 w) = P.ℓ P.θ0 P.η0 (WithLp.toLp 2 w) := D.ℓe_eq R hR D.θ0_mem hη _
    rw [h1, h2, hscale θ hθΘ, Real.exp_add]
  unfold P1ScoreFamily.rGrid
  rw [hf, foldE_const_mul, mul_div_assoc, div_self (foldE_pos_of_foldDens (Pe.foldDens_f0R hh hh1)
    (fun _ => Real.exp_pos _) ω).ne', mul_one, ht]

/-- **`ass:global` for a scale coordinate on a retraction extension, on any grid with `|C_h| ≥ κKₙ`**:
`∫_{C_h} r_u² = (2π/h)^d(e^{Δₙu}-1)² ≥ 2κe^{-2T}|u|²` on `Uₙ = Δₙ⁻¹(Θ-ϑ₀)`. -/
theorem globalAss_ret_scale (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) {Θ : Set (Fin 1 → ℝ)}
    (hΘW : Θ ⊆ D.W) (hscale : ∀ θ ∈ Θ, ∀ ω, P.ℓ θ P.η0 ω = (θ 0 - P.θ0 0) + P.ℓ P.θ0 P.η0 ω) {T : ℝ}
    (hT : ∀ θ ∈ Θ, |θ 0 - P.θ0 0| ≤ T) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hK : ∀ n, 1 ≤ K n) {κ : ℝ} (hκ : 0 < κ) (hvol : ∀ n, κ * K n ≤ (2 * π / h n) ^ d) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : P3Vec 1,
      WithLp.ofLp v ∈ (D.extend R hR).locSet ((D.extend R hR).Δn K x hx) Θ n →
      c * ‖v‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E),
        (D.extend R hR).rGrid ((D.extend R hR).Δn K x hx) h n v ω ^ 2 := by
  refine ⟨2 * κ * Real.exp (-2 * T), 0, by positivity, Eventually.of_forall fun n v hv => ?_⟩
  set Pe := D.extend R hR
  set θ := p3Loc Pe.θ0 (Pe.Δn K x hx n) (WithLp.ofLp v) with hθ
  have hθΘ : θ ∈ Θ := hv
  have hΔ : Pe.Δn K x hx n 0 = 1 / √(K n / 2) := P.Δn_ret D hR hx hu n 0
  set t := 1 / √(K n / 2) * WithLp.ofLp v 0 with htdef
  have ht : θ 0 - P.θ0 0 = t := by
    simp only [hθ, p3Loc, Pi.add_apply, hΔ, htdef]; show P.θ0 0 + _ - P.θ0 0 = _; ring
  have htT : |t| ≤ T := ht ▸ hT θ hθΘ
  have hKp : (0 : ℝ) < K n / 2 := by
    have : (1 : ℝ) ≤ K n := by exact_mod_cast hK n
    linarith
  have ht2 : t ^ 2 = 2 / K n * (WithLp.ofLp v 0) ^ 2 := by
    rw [htdef, mul_pow, div_pow, one_pow, Real.sq_sqrt hKp.le]; field_simp
  have hv2 : ‖v‖ ^ 2 = (WithLp.ofLp v 0) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hint : ∫ ω in (Ch (h n) : Set E), Pe.rGrid (Pe.Δn K x hx) h n v ω ^ 2 =
      (2 * π / h n) ^ d * (Real.exp t - 1) ^ 2 := by
    rw [setIntegral_congr_fun (measurableSet_Ch (h n)) (fun ω _ => by
      rw [P.rGrid_ret_scale D hR hx hu hΘW hscale h n (hh n) (hh1 n) v hv ω])]
    rw [setIntegral_const, smul_eq_mul, volume_real_Ch (hh n)]
  rw [hint, sub_zero, hv2]
  have h1 := exp_sub_one_sq_ge htT
  have hK0 : (0 : ℝ) < K n := by linarith
  have h2 : κ * K n * (Real.exp (-2 * T) * t ^ 2) ≤ (2 * π / h n) ^ d * (Real.exp t - 1) ^ 2 :=
    mul_le_mul (hvol n) h1 (by positivity) (by have := hh n; positivity)
  refine le_trans (le_of_eq ?_) h2
  rw [ht2]; field_simp

end P1ScoreLocal'

/-! ### The witness -/

section Witness

variable (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ')

/-- The `ω`-gradient of `ℓ_{ϑ,η₀} = ϑ − (s/2)log(1+|ω|²)` in coordinates `ℝ^d` (independent of `ϑ`). -/
noncomputable def smLω (w : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ((-(s / 2)) • ((1 + ‖(WithLp.toLp 2 w : E)‖ ^ 2)⁻¹ • (2 • innerSL ℝ (WithLp.toLp 2 w : E)))).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap

lemma sm_hLd (θ : Fin 1 → ℝ) (w : Fin d → ℝ) :
    HasFDerivAt (fun w' : Fin d → ℝ => (smLocal (d := d) s γ' hs hγ').ℓ θ (smLocal (d := d) s γ' hs hγ').η0
      (WithLp.toLp 2 w')) (smLω s w) w := by
  set T : (Fin d → ℝ) →L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have h1 : HasFDerivAt (fun ω : E => ‖ω‖ ^ 2) (2 • innerSL ℝ (WithLp.toLp 2 w : E)) (WithLp.toLp 2 w) := by
    simpa using (hasFDerivAt_id (WithLp.toLp 2 w : E)).norm_sq
  have h2 := (((h1.const_add 1).log (by positivity)).const_mul (-(s / 2))).const_add (θ 0)
  have h3 := h2.comp w T.hasFDerivAt
  convert h3 using 1
  · funext w'
    show smℓ s γ' θ 0 _ = _
    simp only [smℓ, Function.comp_apply, zero_mul, add_zero]
    ring
  · rfl

lemma sm_Lω_norm {s : ℝ} (hs0 : 0 ≤ s) (w : Fin d → ℝ) :
    ‖smLω (d := d) s w‖ ≤ 2 * s * max 1 √d * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ := by
  set T : (Fin d → ℝ) →L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hT : ∀ x, T x = WithLp.toLp 2 x := fun x => rfl
  have hTn : ‖T‖ ≤ max 1 √d := T.opNorm_le_bound (by positivity) fun x => by
    rw [hT]; exact (norm_toLp_le_sqrt x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  set X : E →L[ℝ] ℝ := (-(s / 2)) • ((1 + ‖(WithLp.toLp 2 w : E)‖ ^ 2)⁻¹ • (2 • innerSL ℝ (WithLp.toLp 2 w : E)))
  have hX : ‖X‖ ≤ 2 * s * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ := by
    have h := smF_deriv_norm s 0 hs0 (WithLp.toLp 2 w : E)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    have hp := Real.exp_pos (smℓ s 0 0 0 (WithLp.toLp 2 w : E))
    rw [mul_comm (2 * s * _)] at h
    exact le_of_mul_le_mul_left h hp
  unfold smLω
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖X‖ * ‖T‖ ≤ (2 * s * (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹) * max 1 √d :=
        mul_le_mul hX hTn (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma sm_Lω_le {s : ℝ} (hs0 : 0 ≤ s) (w : Fin d → ℝ) : ‖smLω (d := d) s w‖ ≤ 2 * s * max 1 √d := by
  refine (sm_Lω_norm hs0 w).trans ?_
  have : (1 + ‖(WithLp.toLp 2 w : E)‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg (WithLp.toLp 2 w : E)])
  have h0 : 0 ≤ 2 * s * max 1 √d := by positivity
  nlinarith

lemma sm_Lω_wN {s : ℝ} (hs0 : 0 ≤ s) (w : Fin d → ℝ) :
    ‖smLω (d := d) s w‖ ≤ 2 * s * max 1 √d * wN 1 ‖(WithLp.toLp 2 w : E)‖ := by
  rw [wN, abs_of_nonneg (norm_nonneg _), Real.rpow_neg_one]
  exact sm_Lω_norm hs0 w

/-- **`cor:verify`(c) on a concrete grid through `cor_verify_c_main1b_full`.** For the smooth witness
`f_{τ,η} = e^τ e^{ηw_{γ'}}(1+|ω|²)^{-s/2}` (`smLocal`, `q = 1`, `s > d`, `2γ' > d`), `Θ = [-1/2,1/2]`,
`H = [-1/2,1/2]`, `R = 1`, on the full grid `hℤ^d ∩ [0,1]^d`, `h = 1/(n+1)`, every hypothesis of
`P1ScoreLocal'.cor_verify_c_main1b_full` holds: the `ω`-gradient bounds of `ℓ_ϑ` at every `ϑ ∈ Θ`
(`L_ϑ = L_{ϑ₀}`, `|L| ≤ A(1+|ω|)⁻¹`) and **`ass:global` derived** (`globalAss_ret_scale` with `κ = π^d`). In contrast
with `cor_verify_c_witness`, `ass:ident` is not proved separately but comes out of the theorem. -/
theorem cor_verify_c_witness_full [Nontrivial (EuclideanSpace ℝ (Fin d))] (hd : 1 ≤ d) :
    let P := smLocal (d := d) s γ' hs hγ'
    let Pe := (P1ScoreLocal.retΘ P.toLocal wΘ_compact wΘ_convex (smΘ_U s γ' hs hγ')
      (mem_of_mem_nhds (smΘ_nhds s γ' hs hγ'))).extend 1 one_pos
    let M := P1ScoreFamily.model Pe (gN d) (gx d) gx_inj wΘ (cubeD d)
      (P1ScoreFamily.fieldO Pe (gN d) (gx d) gx_inj (cubeD d)) (P1ScoreFamily.trG Pe (gN d) (gx d) gx_inj)
      (P1ScoreFamily.klG Pe (gN d) (gx d) gx_inj) (P1ScoreFamily.klM' Pe (gN d) (gx d) gx_inj)
    InfoAss M ∧ IdentAss M wH ∧
    (∀ H₁ ∈ ({{(0 : ℝ)}, wH} : Set (Set ℝ)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (gN d n)) → (Fin 1 → ℝ) × ℝ,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ wH, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro P Pe M
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  set cD := (volume (closure (cubeD d))).toReal / (2 * π) ^ d with hcD
  have hcD0 : 0 < cD := div_pos cubeD_vol_pos (by positivity)
  have hγ0 : ∀ a, P.γ a = 0 := fun a => rfl
  have hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (gh n) 0, mEnv (gh n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD gh n a a := by
    refine ⟨2 / cD, fun n a => le_of_eq ?_⟩
    rw [sm_whJL]
    have e : (fun ω : Fin d → ℝ => mEnv (gh n) (P.γ a) ω ^ 2) = fun _ => (1 : ℝ) := by
      funext ω; rw [hγ0, mEnv, neg_zero, Real.rpow_zero, one_pow]
    rw [e]; field_simp
  have hW : ∀ a b, Tendsto (fun n => P.whJL cD gh n a a ^ (-(1 : ℝ) / 2) * P.whJL cD gh n a b *
      P.whJL cD gh n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 ((1 : Matrix (Fin 1) (Fin 1) ℝ) a b)) := by
    intro a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.one_apply_eq]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [P1ScoreFamily.rpow_half_mul_self_mul]
    rw [sm_whJL]; exact mul_pos (by positivity) (gridCube_int_pos n)
  have hvol : ∀ n, π ^ d * (gN d n : ℝ) ≤ (2 * π / gh n) ^ d := fun n => by
    rw [gN_eq]; push_cast
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [gh, div_div_eq_mul_div, div_one]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.pi_pos]
  have hglob := P.globalAss_ret_scale _ one_pos gx_inj (sm_unit s γ' hs hγ') (smΘ_W s γ' hs hγ')
    (sm_scale s γ' hs hγ') (smΘ_T s γ' hs hγ') gh gh_pos gh_le_one (fun n => Nat.le_add_left 1 _)
    (pow_pos Real.pi_pos d) hvol
  have hmain := P.cor_verify_c_main1b_full (hR := one_pos) (hΘc := wΘ_compact) (hΘcv := wΘ_convex)
    (hΘU := smΘ_U s γ' hs hγ') (hΘ := smΘ_nhds s γ' hs hγ') hd cubeD_isClosed.measurableSet cubeD_bounded
    cubeD_vol_pos cubeD_frontier (gN d) gh (gridM d) gh_pos gh_le_one gridM_injective
    (fun n k => gridParams_hgrid n k) (x := gx d) gx_inj (fun n => rfl) (fun n => Nat.le_add_left 1 _)
    (gN_tendsto hd) (smLocal_scoreC2 s γ' hs hγ') (f' := smF' s γ') (Aω := 2 * s * max 1 √d) (by positivity)
    (sm_hfω s γ' hs hγ') (sm_hfω' s γ' hs hγ') (g' := fun _ => smF' s γ')
    (fun a v _ => by rw [sm_g0L]; exact sm_hfω s γ' hs hγ' v)
    (fun a v _ => by
      rw [hγ0, neg_zero, Real.rpow_zero, mul_one]; exact sm_hfω' s γ' hs hγ' v)
    (gridParams_h0 (d := d)) (fun a => by rw [hγ0]; simp) hcD hC1 Matrix.PosDef.one hW
    (smH_HR s γ' hs hγ') (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero wH_int
    (fun _ w => smLω s w) (AL := 2 * s * max 1 √d) (by positivity)
    (fun θ _ w _ => sm_hLd s γ' hs hγ' θ w) (fun θ _ w _ => sm_Lω_le hs0 w)
    (fun w _ => sm_Lω_wN hs0 w)
    (fun θ _ w _ => by
      rw [sub_self, norm_zero]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _)))
    hglob (fun η hη => closedBall_subset_ball (by norm_num) hη) (fun η hη => closedBall_subset_ball (by norm_num) hη)
    wH_zero
  exact hmain

end Witness

end MLEJets.Bridge
