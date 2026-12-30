import MLEJets.Bridge.NlBetaPertFam_53v
import MLEJets.Bridge.NlBetaJointHFar_53v

/-!
# witnesses for `nlbeta_c_jointH_paper_53v`

* **`famW_c_jointH_53v`** (inert nuisance): for the Matérn instance `famW` (`d ≥ 4`, cube grid), every hypothesis of
  `nlbeta_c_jointH_paper_53v` holds, (FarH) included (`famW_jointH_inputs_53m`): the conclusion holds with NO
  input.
* `gW`: `g_s(ω) = (1+|ω|²)^{-s/2}` (smooth, even, `0 < g_s ≤ 1`, `g_s ≤ 2^{s/2}w_s`, `|∇g_s| ≤ 2s(1+|ω|)^{-1}`).
* **`famWP`**: the Matérn family with a GENUINE nuisance, `ℓ'(ϑ,η,ω) = ℓ_W(ϑ,ω) + η₁(1+|ω|²)^{-d/2}`,
  `H = B̄(0,1) ⊆ ℝ¹`, `η₀ = 0`.
* **`famWP_inputs_53v`**: for `famWP` on the cube grid, the hypotheses of `nlbeta_c_jointH_paper_53v` other than
  (FarH) hold simultaneously (`NlBetaAssH2_53o`, `QuNearF3w`, ass:infoeps, the design), and the nuisance is not inert:
  `ℓ'(ϑ,η) − ℓ'(ϑ,η₀) = η₁g(ω)` with `g > 0`, nuisance score `Dηℓ' ≠ 0`.
* **`famWP_c_jointH_53v`**: hence, for this genuine-nuisance family, prop:nlbeta(c) jointly over `H` with (FarH)
  the only input.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53v

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge GaussianLean.Taper
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53h MLEJets.Bridge.MaternNlBetaR53m MLEJets.Part1Lower

variable {d : ℕ}

/-! ### The inert instance: no input left -/

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c) jointly over `H` for the Matérn instance `famW` (`d ≥ 4`, cube grid): every hypothesis of
`nlbeta_c_jointH_paper_53v` discharged** ((FarH) by `matern_FarH_53m`; the nuisance is inert, `H = {0}`). -/
theorem famW_c_jointH_53v (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → Real.log 2 < κ →
    ∀ (A0 : P2Atoms (3 + 1) 0 (fun n => n)) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    let M := (famW hd).modelG_52m (fun θ _ ω a => mD2ℓ θ ω a) (fun _ => GaussianLean.R1.wP 2)
      (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
      ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq)
      ((famW hd).natΔ_pos (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := (famW hd).noisyRawSet_52m (fun n => Lsc (famW hd).β0 n)
      ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq (thWb d)
      (Icc (σ0sq / 2) (2 * σ0sq))
    ∀ uh eh, M.IsMax M.L U {0} uh eh → M.Expand uh (famW hd).η0 := by
  obtain ⟨c, h⟩ := MLEJets.Bridge.R53o.famW_nlBetaAssH2_53o hd4 hd
  obtain ⟨c', CG, -, hF3, hIE, hm1, hm2, hm3, hfill, hfar⟩ := famW_jointH_inputs_53m hd4 hd σ0sq hσ
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
  have hd0 : 0 < d := by omega
  obtain ⟨Cs0, hmain⟩ := (famW hd).nlbeta_c_jointH_paper_53v (fun θ _ ω a => mD2ℓ θ ω a)
    (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq hσ h hF3 hS hSκ (fun n => rfl) tendsto_id
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn => ?_⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd unitCube_bounded (fun n j => cubePt_mem j) hIE
    unitCube_interior_nonempty (4 * d) hm1 hm2 hm3 (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill
    (hfar κ Cs A0 wN Cn)

/-! ### A smooth decaying nuisance direction -/

/-- `g_s(ω) = (1 + |ω|²)^{-s/2}`. -/
def gW (s : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖ω‖ ^ 2) ^ (-(s / 2))

lemma gW_meas (s : ℝ) : Measurable (gW (d := d) s) :=
  (measurable_const.add (measurable_norm.pow_const 2)).pow_const _

lemma gW_even (s : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : gW s (-ω) = gW s ω := by
  simp [gW]

lemma gW_pos (s : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 < gW s ω := by
  unfold gW; positivity

lemma gW_le_one {s : ℝ} (hs : 0 ≤ s) (ω : EuclideanSpace ℝ (Fin d)) : |gW s ω| ≤ 1 := by
  rw [abs_of_pos (gW_pos s ω)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ω‖]) (by linarith)

lemma gW_le_wP {s : ℝ} (hs : 0 ≤ s) (ω : EuclideanSpace ℝ (Fin d)) :
    |gW s ω| ≤ 2 ^ (s / 2) * (1 + ‖ω‖) ^ (-s) := by
  rw [abs_of_pos (gW_pos s ω)]
  set r := ‖ω‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg ω
  have h1 : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  have hA : 0 < 1 + r ^ 2 := by positivity
  have hB : 0 < 1 + r := by positivity
  have e1 : (1 + r) ^ s = ((1 + r) ^ 2) ^ (s / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; congr 1; push_cast; ring
  have h2 : (1 + r) ^ s ≤ 2 ^ (s / 2) * (1 + r ^ 2) ^ (s / 2) := by
    rw [e1, ← Real.mul_rpow (by norm_num) hA.le]
    exact Real.rpow_le_rpow (by positivity) h1 (by linarith)
  unfold gW
  rw [← hr, Real.rpow_neg hA.le, Real.rpow_neg hB.le]
  have hp1 : 0 < (1 + r ^ 2) ^ (s / 2) := by positivity
  have hp2 : 0 < (1 + r) ^ s := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp1 hp2]
  linarith [h2]

lemma gW_deriv {s : ℝ} (hs : 0 ≤ s) (ω : EuclideanSpace ℝ (Fin d)) :
    ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt (gW s) G ω ∧ ‖G‖ ≤ (2 * s) * (1 + ‖ω‖)⁻¹ := by
  set p := -(s / 2) with hp
  have hA : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  have h0 := ((hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add 1).rpow_const (p := p) (Or.inl hA.ne')
  refine ⟨_, h0, ?_⟩
  set r := ‖ω‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg ω
  have hB : 0 < 1 + r := by positivity
  have hpow : (1 + r ^ 2) ^ (p - 1) ≤ (1 + r ^ 2)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg r]) (by rw [hp]; linarith)
  have hpow0 : 0 ≤ (1 + r ^ 2) ^ (p - 1) := by positivity
  have habs : |p * (1 + r ^ 2) ^ (p - 1)| = s / 2 * (1 + r ^ 2) ^ (p - 1) := by
    rw [abs_mul, abs_of_nonneg hpow0, hp, abs_neg, abs_of_nonneg (by linarith)]
  have hn2 : ‖(2 : ℕ) • (innerSL ℝ ω : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ 2 * r := by
    refine norm_nsmul_le.trans ?_
    rw [innerSL_apply_norm]; norm_num [hr]
  have hA' : 0 < 1 + r ^ 2 := by positivity
  calc ‖(p * (1 + r ^ 2) ^ (p - 1)) • (2 : ℕ) • (innerSL ℝ ω : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖
      ≤ (s / 2 * (1 + r ^ 2) ^ (p - 1)) * (2 * r) := by
        rw [norm_smul, Real.norm_eq_abs, habs]
        exact mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ ≤ (s / 2 * (1 + r ^ 2)⁻¹) * (2 * r) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (by positivity)
    _ = s * r / (1 + r ^ 2) := by field_simp
    _ ≤ 2 * s * (1 + r)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hA' hB]
        have : r * (1 + r) ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
        nlinarith [mul_le_mul_of_nonneg_left this hs]

/-! ### The Matérn family with a genuine nuisance -/

/-- **The Matérn instance with a genuine one-dimensional nuisance**:
`ℓ'(ϑ,η,ω) = ℓ_W(ϑ,ω) + η₁(1+|ω|²)^{-d/2}`, `η₀ = 0`. -/
def famWP (hd : 1 ≤ d) : NlBetaFamily 3 1 d :=
  pertFam (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one (Nat.cast_nonneg d))

/-- The constant of the nuisance direction. -/
def CgW (d : ℕ) : ℝ := max (2 ^ ((d : ℝ) / 2)) (2 * d)

set_option maxHeartbeats 4000000 in
/-- **The hypotheses of `nlbeta_c_jointH_paper_53v` other than (FarH) hold for the genuine-nuisance family `famWP`**
(`d ≥ 4`, cube grid, `H = B̄(0,1) ⊆ ℝ¹`), and the nuisance is not inert. -/
theorem famWP_inputs_53v (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ c C CG : ℝ, (famWP hd).NlBetaAssH2_53o (thWb d) (thW d) (closedBall 0 1) (ball 0 (2 * 1))
        ((d : ℝ) - 1 / 8) ((d : ℝ) + 1) (fun _ => 2) d (fun θ _ ω a => mD2ℓ θ ω a) (pertDη (gW (d : ℝ))) c C ∧
      (famWP hd).QuNearF3w (thW d) (fun _ => 2) CG ∧
      (famWP hd).NlBetaInfoEps_52u (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq
        (fun _ => GaussianLean.R1.wP 2) ∧
      d ≤ 4 * d ∧ 2 * (famWP hd).β0 < 2 * ((4 * d : ℕ) : ℝ) + 2 ∧
      closeExp d (4 * d) < 1 - d / (2 * (famWP hd).β0) ∧
      (∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i, dist (cubePt d n i) y ≤
        √(d : ℝ) * max ((n : ℕ) : ℝ) 1 ^ (-(1 / (d : ℝ)))) ∧
      -- the nuisance is genuine
      (∀ θ (η : P2Vec 1) ω, (famWP hd).ℓ θ η ω - (famWP hd).ℓ θ (famWP hd).η0 ω = η 0 * gW (d : ℝ) ω) ∧
      (∀ ω : EuclideanSpace ℝ (Fin d), 0 < gW (d : ℝ) ω) ∧
      (∀ θ η (ω : EuclideanSpace ℝ (Fin d)), pertDη (q := 3) (gW (d : ℝ)) θ η ω ≠ 0) := by
  obtain ⟨c, h⟩ := famW_nlBetaAss hd4
  obtain ⟨c', CG, -, hF3, hIE, hm1, hm2, hm3, hfill, -⟩ := famW_jointH_inputs_53m hd4 hd σ0sq hσ
  have hs : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hCg : 0 ≤ CgW d := le_trans (by positivity) (le_max_left _ _)
  have hgw : ∀ ω : EuclideanSpace ℝ (Fin d), |gW (d : ℝ) ω| ≤ CgW d * GaussianLean.R1.wP d ω := fun ω =>
    (gW_le_wP hs ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wP_nonneg' _ ω))
  have hgd : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt (gW (d : ℝ)) G ω ∧
      ‖G‖ ≤ CgW d * (1 + ‖ω‖)⁻¹ := fun ω => by
    obtain ⟨G, hG, hGn⟩ := gW_deriv hs ω
    exact ⟨G, hG, hGn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hH2 := pert_nlBetaAssH2 (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) h hCg hgw hgd
    one_pos
  refine ⟨_, _, CG, hH2, pert_quNearF3w (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) hF3,
    pert_infoEps (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) _ _ _ σ0sq _ hIE,
    hm1, hm2, hm3, hfill, fun θ η ω => ?_, gW_pos _, fun θ η ω => ?_⟩
  · have e1 := pert_ℓ0 (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) θ ω
    have e2 := pert_ℓ (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs) θ η ω
    show (pertFam (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs)).ℓ θ η ω -
      (pertFam (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs)).ℓ θ
        (pertFam (famW hd) (gW (d : ℝ)) (gW_meas _) (gW_even _) (gW_le_one hs)).η0 ω = _
    rw [e1, e2]; ring
  · intro h0
    have := congrArg (fun T : P2Vec 1 →L[ℝ] ℝ => T (EuclideanSpace.single 0 1)) h0
    simp [pertDη] at this
    exact (gW_pos _ ω).ne' this

end MLEJets.Bridge.R53v
