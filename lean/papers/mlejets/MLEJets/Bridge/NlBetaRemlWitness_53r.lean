import MLEJets.Bridge.NlBetaRemlTop_53r
import MLEJets.Bridge.NlBetaFarMaternTB_53h

/-!
# Satisfiability of the hypothesis set of `nlbeta_reml_c_paper_53r`

* `trivRegressors_53r`: regressor/contrast data exist for every design size (`r₀ = 0`, `X = 0 : Kₙ × 0`,
  `Ac = 1`; `range 1 = ℝ^{Kₙ} = ker 0ᵀ`). Any full-rank `X` with a basis of `ker Xᵀ` as `Ac` is allowed by the
  theorem; this instance only shows that the regressor hypotheses are consistent.
* **`nlbeta_reml_c_paper_witness_53r`**: the CONCLUSION of `nlbeta_reml_c_paper_53r` (REML and profile, every `ξ`,
  expansion and limit law) for the Matérn `(τ, β)` instance `fam2W` (`d ≥ 4`, `Θ = th2Wb`,
  `Θ' = th2W`), the cube design `cubePt d (n+1)` on `[0,1]^d`, `Lₙ = log N_n`, `S = [σ₀²/2, 2σ₀²]`, `κ₀ = log 2`,
  LPR degree `m = 4d`, design atoms `trivDesign`, every `σ₀² > 0`, atoms `A₀`, `w_N ≥ 0`, `C_n ≥ 0`,
  `κ > log 2`, `C_s` large, and every regressor/contrast pair; every hypothesis is discharged.
* **`nlbeta_reml_c_paper_witness_triv_53r`**: the same with the regressor data of `trivRegressors_53r` plugged in,
  so that no hypothesis at all is left (the full hypothesis set, regressors included, is jointly satisfiable).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.MaternNlBetaR53r

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c MLEJets.Bridge.MaternNlBetaR53h
open MLEJets.MeanE MLEJets.Bridge.R53r
open scoped Matrix

variable {d : ℕ}

/-- **Regressor/contrast data exist** (`r₀ = 0`, `X = 0`, `Ac = 1`). -/
theorem trivRegressors_53r (K : ℕ → ℕ) :
    ∃ (X : ∀ n, Matrix (Fin (K n)) (Fin 0) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
      (Ac : ∀ n, Matrix (Fin (K n)) (Fin (K n)) ℝ),
      (∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) ∧ (∀ n, K n + 0 = K n) := by
  refine ⟨fun n => 0, fun n a b _ => funext fun i => i.elim0, fun n => 1, fun n => ?_, fun n => rfl⟩
  rw [Matrix.mulVecLin_one, LinearMap.range_id, Matrix.transpose_zero]
  ext v
  simp

open MLEJets.Part1Lower MLEJets.NlBeta.NlBetaFamily in
set_option maxHeartbeats 4000000 in
/-- **The hypothesis set of `nlbeta_reml_c_paper_53r` is satisfiable**: its conclusion for the Matérn `(τ, β)`
instance `fam2W` (see the module docstring), for every regressor/contrast pair. -/
theorem nlbeta_reml_c_paper_witness_53r (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → Real.log 2 < κ →
    ∀ (A0 : P2Atoms (2 + 1) 0 (fun n => n + 1)) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∀ {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (n + 1)) (Fin r₀) ℝ)
      (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (n + 1)) (Fin (k n)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin)
      (hk : ∀ n, k n + r₀ = n + 1) {Dm : MeanData (fun n => n + 1) (2 + 1) (P2Vec 0) r₀},
      Dm = meanDataOfSpan ((fam2W hd).covG_53r (fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL)
        (fun _ => GaussianLean.R1.wP 2) (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk →
      RemlStmt_53r Dm (fun n => {u | WithLp.toLp 2 u ∈ (fam2W hd).noisyRawSet_52m (fun n => Lsc (d : ℝ) (n + 1))
        ((fam2W hd).natΔ (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq
        (th2Wb d) (Icc (σ0sq / 2) (2 * σ0sq)) n}) {(fam2W hd).η0} := by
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
  obtain ⟨Cs0, hmain⟩ := nlbeta_reml_c_paper_53r (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
    (fun n => cubePt d (n + 1)) (fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL) σ0sq hσ h hF3 h2 hS hSκ
    (fun n => rfl) (tendsto_add_atTop_nat 1)
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn r₀ k X hX Ac hspan hk Dm hDm => ?_⟩
  have hβm : 2 * (fam2W hd).β0 < 2 * ((4 * d : ℕ) : ℝ) + 2 := by
    rw [fam2W_β0]; push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hcl : GaussianLean.Taper.closeExp d (4 * d) < 1 - d / (2 * (fam2W hd).β0) := by
    rw [fam2W_β0]; exact closeExp_witness hd
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd unitCube_bounded (fun n j => cubePt_mem j)
    (MLEJets.NlBetaW.trivDesign _ (fun _ _ => 0)) unitCube_interior_nonempty (4 * d) (by omega) hβm hcl
    (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill trivial (Or.inl trivial) X hX Ac hspan hk hDm

open MLEJets.Part1Lower MLEJets.NlBeta.NlBetaFamily in
set_option maxHeartbeats 4000000 in
/-- **The full hypothesis set, regressors included, is jointly satisfiable**: `nlbeta_reml_c_paper_witness_53r`
with the regressor data of `trivRegressors_53r` (`r₀ = 0`, `X = 0`, `Ac = 1`). -/
theorem nlbeta_reml_c_paper_witness_triv_53r (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → Real.log 2 < κ →
    ∀ (A0 : P2Atoms (2 + 1) 0 (fun n => n + 1)) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∃ (X : ∀ n, Matrix (Fin (n + 1)) (Fin 0) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
      (Ac : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin)
      (hk : ∀ n, n + 1 + 0 = n + 1),
      RemlStmt_53r (meanDataOfSpan ((fam2W hd).covG_53r (fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL)
        (fun _ => GaussianLean.R1.wP 2) (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk)
        (fun n => {u | WithLp.toLp 2 u ∈ (fam2W hd).noisyRawSet_52m (fun n => Lsc (d : ℝ) (n + 1))
          ((fam2W hd).natΔ (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq
          (th2Wb d) (Icc (σ0sq / 2) (2 * σ0sq)) n}) {(fam2W hd).η0} := by
  obtain ⟨Cs0, hmain⟩ := nlbeta_reml_c_paper_witness_53r hd4 hd σ0sq hσ
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn => ?_⟩
  obtain ⟨X, hX, Ac, hspan, hk⟩ := trivRegressors_53r (fun n => n + 1)
  exact ⟨X, hX, Ac, hspan, hk, hmain Cs κ hCs hκ A0 wN Cn hwN hCn X hX Ac hspan hk rfl⟩

end MLEJets.Bridge.MaternNlBetaR53r
