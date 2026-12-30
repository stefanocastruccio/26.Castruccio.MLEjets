import MLEJets.Bridge.SemiparIvLan_53l
import MLEJets.Bridge.NlBetaFarMaternTB_53h

/-!
# `thm:semipar` branch (iv): satisfiability of the hypothesis set with a NON-Matérn truth

The working family is the Matérn `(τ,β)` family `fam2W` (`d ≥ 4`, range fixed at the truth, `r = 0`),
whose hypotheses `NlBetaAss_52m`, `QuNearF3w` are `fam2W_nlBetaAss`, `fam2W_quNearF3w`. The deviation is
`h_⋆(ω) = (1+|ω|²)^{-d}` (`hsW_53l`, `γ' = d > d/2`): even, measurable, `0 ≤ h_⋆ ≤ 2^d(1+|ω|)^{-d}`, `1 + h_⋆ ≥ 1`,
and `|∇h_⋆| ≤ 4d2^d w_d(ω)(1+|ω|)^{-1}` (`hsW_grad_53l`), so the truth `f_⋆ = f_{ϑ₀}(1+h_⋆)` is not Matérn.

* **`semipar_iv_witness_53l`**: the conclusions of `semipar_iv_lan_truth_53l` (LAN at the truth) and
  `semipar_iv_working_star_53l` (working ML under `f_⋆`, centred at `Z⋆`, with (c1)–(c3)) for this instance on the
  cube design `cubePt d (n+1)` of `[0,1]^d` (`Lₙ = log N_n`, `S = [σ₀²/2,2σ₀²]`, `κ₀ = log 2`, `m = 4d`, design atoms
  `trivDesign`): every hypothesis is discharged.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.SemiparIvR53l

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c MLEJets.Bridge.MaternNlBetaR53h
open MLEJets.Bridge.SemiparGrid52e (augJ)

variable {d : ℕ}

/-- `(1+t)^{-γ} = ((1+t)^d)⁻¹` for `γ = d`. -/
lemma rpow_neg_nat (t : ℝ) (ht : 0 ≤ t) (d : ℕ) : (1 + t) ^ (-(d : ℝ)) = ((1 + t) ^ d)⁻¹ := by
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast]

/-- `((1+t²)⁻¹)^d ≤ 2^d((1+t)^d)⁻¹`. -/
lemma inv_pow_le (t : ℝ) (ht : 0 ≤ t) (d : ℕ) : ((1 + t ^ 2)⁻¹) ^ d ≤ 2 ^ d * ((1 + t) ^ d)⁻¹ := by
  have h1 : 0 < 1 + t := by linarith
  have hg : 0 < 1 + t ^ 2 := by positivity
  have hle : 1 + t ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1 / 2)]
  have e1 : ((1 + t ^ 2)⁻¹) ^ d = 1 / (1 + t ^ 2) ^ d := by rw [inv_pow, one_div]
  have e2 : (2 : ℝ) ^ d * ((1 + t) ^ d)⁻¹ = 2 ^ d / (1 + t) ^ d := (div_eq_mul_inv _ _).symm
  rw [e1, e2, div_le_div_iff₀ (show (0 : ℝ) < (1 + t ^ 2) ^ d by positivity)
    (show (0 : ℝ) < (1 + t) ^ d by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ h1.le hle d

/-- **The witness deviation** `h_⋆(ω) = (1+|ω|²)^{-d}`, of relative order `γ' = d > d/2`. -/
def hsW_53l (d : ℕ) : HStar d (d : ℝ) where
  h ω := ((1 + ‖ω‖ ^ 2)⁻¹) ^ d
  C := 2 ^ d
  c := 1
  meas := ((measurable_const.add (measurable_norm.pow_const 2)).inv).pow_const d
  even ω := by simp only [norm_neg]
  c_pos := one_pos
  bd ω := by
    have h0 : 0 ≤ ((1 + ‖ω‖ ^ 2)⁻¹) ^ d := by positivity
    rw [abs_of_nonneg h0]
    unfold wN
    rw [abs_of_nonneg (norm_nonneg ω), rpow_neg_nat _ (norm_nonneg ω)]
    exact inv_pow_le _ (norm_nonneg ω) d
  lo ω := by
    have : 0 ≤ ((1 + ‖ω‖ ^ 2)⁻¹) ^ d := by positivity
    linarith

/-- **The gradient bound of the Setting** for `hsW_53l`: `|∇h_⋆| ≤ 4d2^d w_d(ω)(1+|ω|)^{-1}`. -/
lemma hsW_grad_53l (hd : 1 ≤ d) (ω : EuclideanSpace ℝ (Fin d)) : ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
    HasFDerivAt (hsW_53l d).h G ω ∧
      ‖G‖ ≤ (4 * d * 2 ^ d) * (GaussianLean.R1.wP (d : ℝ) ω * (1 + ‖ω‖)⁻¹) := by
  set t := ‖ω‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg ω
  set g := 1 + t ^ 2 with hgdef
  have hg : 0 < g := by positivity
  have hn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => 1 + ‖x‖ ^ 2) (2 • innerSL ℝ ω) ω :=
    ((hasStrictFDerivAt_norm_sq ω).hasFDerivAt).const_add 1
  have hi := (hasDerivAt_inv hg.ne').comp_hasFDerivAt ω hn
  have hp := (hasDerivAt_pow d (g⁻¹)).comp_hasFDerivAt ω hi
  refine ⟨_, hp, ?_⟩
  have hy0 : 0 ≤ g⁻¹ := by positivity
  have hyd := inv_pow_le t ht0 d
  have hty : t * g⁻¹ ≤ 2 * (1 + t)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hg (by positivity)]
    nlinarith [sq_nonneg (t - 1)]
  have hpow : g⁻¹ ^ (d - 1) * (g ^ 2)⁻¹ = g⁻¹ ^ d * g⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, ← inv_pow]
    ring
  have hN : ‖((d : ℝ) * g⁻¹ ^ (d - 1)) • ((-(g ^ 2)⁻¹) • (2 • innerSL ℝ ω))‖ ≤
      ((d : ℝ) * g⁻¹ ^ (d - 1)) * ((g ^ 2)⁻¹ * (2 * t)) := by
    rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_nsmul_le.trans ?_) (by positivity))
      (by positivity)
    rw [innerSL_apply_norm, ← ht]
    norm_num
  refine hN.trans ?_
  unfold GaussianLean.R1.wP
  rw [rpow_neg_nat _ ht0]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) * g⁻¹ ^ (d - 1) * ((g ^ 2)⁻¹ * (2 * t)) = 2 * d * (g⁻¹ ^ d) * (t * g⁻¹) := by
        rw [show (d : ℝ) * g⁻¹ ^ (d - 1) * ((g ^ 2)⁻¹ * (2 * t)) = 2 * d * t * (g⁻¹ ^ (d - 1) * (g ^ 2)⁻¹) by ring,
          hpow]
        ring
    _ ≤ 2 * d * (2 ^ d * ((1 + t) ^ d)⁻¹) * (2 * (1 + t)⁻¹) := by
        gcongr
    _ = 4 * d * 2 ^ d * (((1 + t) ^ d)⁻¹ * (1 + t)⁻¹) := by ring

/-- The scale `Lₙ = log N_n` of the witness (cube design with `n+1` points). -/
abbrev Lw (d : ℕ) : ℕ → ℝ := fun n => Lsc (d : ℝ) (n + 1)

/-- The second derivatives of the witness log-density. -/
abbrev D2w (d : ℕ) : (Fin 2 → ℝ) → P2Vec 0 → EuclideanSpace ℝ (Fin d) → Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
  fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL

open MLEJets.NlBeta.NlBetaFamily MLEJets.Part1Lower in
set_option maxHeartbeats 4000000 in
/-- **`thm:semipar`(iv) is not vacuous, with a non-Matérn truth**: for the Matérn `(τ,β)` working family `fam2W`
(`d ≥ 4`) and the deviation `h_⋆ = (1+|ω|²)^{-d}`, on the cube design: (1) the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` is LAN at
the truth (every atoms); (2) every exact maximiser of the WORKING likelihood over `Θ × {η₀} × [σ₀²/2,2σ₀²]` that is
a statistic of the stage data satisfies `ûₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)` under `f_⋆`, and (c1)–(c3) hold. -/
theorem semipar_iv_witness_53l (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    (∀ A : P2Atoms (2 + 1) (0 + 1) (fun n => n + 1),
      ((((fam2W hd).aug_52o (hsW_53l d) (Nat.cast_nonneg d) 1 ⟨zero_le_one, le_rfl⟩).noisyCov (Lw d)
        (fun n => n + 1) (fun n => cubePt d (n + 1))
        (((fam2W hd).aug_52o (hsW_53l d) (Nat.cast_nonneg d) 1 ⟨zero_le_one, le_rfl⟩).natΔ (Lw d)
          (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        (((fam2W hd).aug_52o (hsW_53l d) (Nat.cast_nonneg d) 1 ⟨zero_le_one, le_rfl⟩).natΔ_pos (Lw d)
          (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel A).LAN
      ((((fam2W hd).aug_52o (hsW_53l d) (Nat.cast_nonneg d) 1 ⟨zero_le_one, le_rfl⟩).noisyCov (Lw d)
        (fun n => n + 1) (fun n => cubePt d (n + 1))
        (((fam2W hd).aug_52o (hsW_53l d) (Nat.cast_nonneg d) 1 ⟨zero_le_one, le_rfl⟩).natΔ (Lw d)
          (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        (((fam2W hd).aug_52o (hsW_53l d) (Nat.cast_nonneg d) 1 ⟨zero_le_one, le_rfl⟩).natΔ_pos (Lw d)
          (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel A).η0) ∧
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → Real.log 2 < κ →
    ∀ (A0 : P2Atoms (2 + 1) (0 + 1) (fun n => n + 1)) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∀ (Aw : P2Atoms (2 + 1) 0 (fun n => n + 1))
      (uh : ℕ → (∀ n, Fin (n + 1) → ℝ) → P2Vec (2 + 1)) (eh : ℕ → (∀ n, Fin (n + 1) → ℝ) → P2Vec 0),
      (((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).IsMax
        (((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
          ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
          ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).L
        ((fam2W hd).noisyRawSet_52m (Lw d) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
          σ0sq) σ0sq (th2Wb d) (Icc (σ0sq / 2) (2 * σ0sq))) {(fam2W hd).η0} uh eh →
      ((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toGauss.IsStageStat
          uh →
      TendstoInMeasure ((fam2W hd).starLaw_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw d) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq hσ
          ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
          ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq))
        (fun n ω => uh n ω -
          P2act ((((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
            ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
            ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel
              Aw).Γn n (fam2W hd).η0)⁻¹
          (((((fam2W hd).augW_53l (hsW_53l d) (Nat.cast_nonneg d)).noisyCov (Lw d) (fun n => n + 1)
            (fun n => cubePt d (n + 1))
            ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
            ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel
              A0).Z n (augJ (fam2W hd).η0 1) ω)) atTop 0 ∧
      (fam2W hd).AugStabConcl_53l (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) (hsW_53l d)
        (Nat.cast_nonneg d) σ0sq hσ ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) A0 := by
  have hd0 : 0 < d := by omega
  obtain ⟨c, h⟩ := fam2W_nlBetaAss hd4
  obtain ⟨CG, hF3⟩ := fam2W_quNearF3w hd
  have h2 : ∀ b : Fin 2, b = (fam2W hd).iτ ∨ b = (fam2W hd).iβ := fun b => by
    rw [fam2W_iτ, fam2W_iβ]; fin_cases b <;> simp
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i, dist (cubePt d (n + 1) i) y ≤
      √(d : ℝ) * max (((n + 1 : ℕ) : ℕ) : ℝ) 1 ^ (-(1 / (d : ℝ))) := Eventually.of_forall fun n => by
    have hm : max (((n + 1 : ℕ) : ℕ) : ℝ) 1 = ((n + 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast Nat.le_add_left 1 n)
    rw [hm]
    exact cubePt_fill hd0 (Nat.le_add_left 1 n)
  have hβm : 2 * (fam2W hd).β0 < 2 * ((4 * d : ℕ) : ℝ) + 2 := by
    rw [fam2W_β0]; push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hcl : GaussianLean.Taper.closeExp d (4 * d) < 1 - d / (2 * (fam2W hd).β0) := by
    rw [fam2W_β0]; exact closeExp_witness hd
  have hCg : (0 : ℝ) ≤ 4 * d * 2 ^ d := by positivity
  refine ⟨fun A => ?_, ?_⟩
  · exact (fam2W hd).semipar_iv_lan_truth_53l (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq hσ
      (hsW_53l d) (Nat.cast_nonneg d) (D2w d) h hCg (hsW_grad_53l hd) hF3 h2 (fun n => rfl)
      (tendsto_add_atTop_nat 1) A hd unitCube_bounded (fun n j => cubePt_mem j) unitCube_interior_nonempty
      (4 * d) (by omega) hβm hcl (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill
  · obtain ⟨Cs0, hmain⟩ := (fam2W hd).semipar_iv_working_star_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw d)
      (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq hσ (D2w d) h hCg (hsW_grad_53l hd) hF3 h2 hS hSκ
      (fun n => rfl) (tendsto_add_atTop_nat 1)
    refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn Aw uh eh hmax hst => ?_⟩
    exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd unitCube_bounded (fun n j => cubePt_mem j)
      (MLEJets.NlBetaW.trivDesign _ (fun _ _ => 0)) unitCube_interior_nonempty (4 * d) (by omega) hβm hcl
      (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill trivial (Or.inl trivial) Aw uh eh hmax hst

end MLEJets.Bridge.SemiparIvR53l
