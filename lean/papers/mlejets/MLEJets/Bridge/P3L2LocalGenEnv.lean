import MLEJets.Bridge.P3L2RepLocal

/-!
# `LocalM` for the `L²(C_h)` representation of any folded covariance, general envelopes

`P3FoldCov.l2Rep_localM_env`: the envelope generalisation of `P3FoldModelAB.l2RepEnv_localM`. For any `P3FoldCov`
(e.g. the centred model `centModel` of `sec:unknown`) and its `L²(C_h)` representation with
`M_a = C_*Δ_aa m_a(ω)`, where `m_a = Me n a` is **any** measurable, nonnegative, per-`n` bounded envelope (not only
`m_γ ≤ 1`; the logarithmic `Λ̄_h ≤ Clog(1/h)` of `sec:unknown` is admitted), the local hypotheses `LocalM` follow
from a Christoffel bound `Π ≤ C₀`, the grid envelope system `GridEnvSys (Me · a, Δ_aa)` (any growth exponent;
(e2), (e3b) are used) and the pointwise symbol hypothesis (V2) (`L2PcLocalSymbEnv`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Skeleton GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldCov

/-- The envelope on `X = E × Fin 2` read from an envelope of `ω`. -/
noncomputable def l2EnvG (Me : ℕ → Fin q → (Fin d → ℝ) → ℝ) : ℕ → Fin q → E × Fin 2 → ℝ :=
  fun n a x => Me n a (WithLp.ofLp x.1)

/-- **(V2) of `lem:pc-local` with a general envelope, pointwise in `ω`**: balls in `𝒰ₙ`, measurable `∂_ar` at `η₀`,
`C²` in `u` with `|∂_{u_a}r_u| ≤ C_bΔ_aa m_a`, `|∂_{u_a}∂_{u_b}r_u| ≤ C_bΔ_aaΔ_bb m_a m_b` on `𝒰ₙ`. -/
def L2PcLocalSymbEnv {N : ℕ → ℕ} (R : L2Rep q (P3Vec r) N (E × Fin 2)) (Δ : ℕ → Fin q → ℝ)
    (Me : ℕ → Fin q → (Fin d → ℝ) → ℝ) (Cb : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) : Prop :=
  (∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) ∧
  (∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n)) ∧
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ x,
    HasFDerivAt (fun v => R.r n v R.η₀ x) (R.Dr n u R.η₀ x) u ∧
    (∀ a, HasFDerivAt (fun v => R.Dr n v R.η₀ x (Pi.single a 1)) (R.D2r n a u R.η₀ x) u) ∧
    (∀ a, |R.Dr n u R.η₀ x (Pi.single a 1)| ≤ Cb * (Δ n a * l2EnvG Me n a x)) ∧
    (∀ a b, |R.D2r n a u R.η₀ x (Pi.single b 1)| ≤
      Cb * ((Δ n a * l2EnvG Me n a x) * (Δ n b * l2EnvG Me n b x)))

/-- `∫ g(ω) dνₙ = 2∫_{C_h} g` for a bounded measurable function of `ω` only. -/
lemma integral_csMeas_fst' {h : ℝ} (hh : 0 < h) {g : (Fin d → ℝ) → ℝ} (hgm : Measurable g) {B : ℝ}
    (hgB : ∀ ω, |g ω| ≤ B) :
    ∫ x, g (WithLp.ofLp (x : E × Fin 2).1) ∂csMeas (volume.restrict (Ch h : Set E)) =
      2 * ∫ ω in gridCube (d := d) h 0, g ω :=
  P3FoldModelAB.integral_csMeas_fst hh hgm hgB

variable (C : P3FoldCov q r d)

/-- **`LocalM` for the `L²(C_h)` representation of a folded covariance, general envelope** (bounded case of
`thm:lk-verify`, local part, as in the proof of `lem:pc-local`): from a Christoffel bound `Π ≤ C₀`, the envelope
systems `(Me · a, Δ_aa)` (any exponent) with `Me` measurable, `≥ 0`, bounded for each `n`, and (V2). -/
theorem l2Rep_localM_env (hh : ∀ n, 0 < C.h n) {W : ∀ n, Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ}
    {hpos : ∀ n ω, 0 < C.F n 0 C.η0 ω} {hmeas : ∀ n, Measurable (C.F n 0 C.η0)}
    {hW : ∀ n, IsUnit (W n).det} {hWW : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0}
    {Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {ρ : ℕ → E × Fin 2 → ℝ} {Δ : ℕ → Fin q → ℝ} {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cb Cs Aex C₀ : ℝ}
    (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs) (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hMm : ∀ n a, Measurable (Me n a)) (hM0 : ∀ n a ω, 0 ≤ Me n a ω) (hMB : ∀ n a, ∃ B, ∀ ω, Me n a ω ≤ B)
    (hC₀ : 0 ≤ C₀)
    (hchr : ∀ n x, chrW ((C.l2Rep W hpos hmeas hW hWW Dr D2r
      (fun n a x => Cs * (Δ n a * l2EnvG Me n a x)) ρ).φ n) x ≤ C₀)
    (hES : ∀ a, GridEnvSys (d := d) C.h (fun n => Me n a) (fun n => Δ n a) Aex)
    {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hsymb : L2PcLocalSymbEnv (C.l2Rep W hpos hmeas hW hWW Dr D2r
      (fun n a x => Cs * (Δ n a * l2EnvG Me n a x)) ρ) Δ Me Cb 𝒰) :
    (C.l2Rep W hpos hmeas hW hWW Dr D2r (fun n a x => Cs * (Δ n a * l2EnvG Me n a x)) ρ).LocalM := by
  set R := C.l2Rep W hpos hmeas hW hWW Dr D2r (fun n a x => Cs * (Δ n a * l2EnvG Me n a x)) ρ
  obtain ⟨hball, hdm, hV2⟩ := hsymb
  choose B hB using hMB
  have hB0 : ∀ n a, 0 ≤ B n a := fun n a => (hM0 n a 0).trans (hB n a 0)
  have hΔm : ∀ n a x, 0 ≤ Δ n a * l2EnvG Me n a x := fun n a x => mul_nonneg (hΔ0 n a) (hM0 _ _ _)
  have hmeasE : ∀ n a, Measurable (l2EnvG Me n a : E × Fin 2 → ℝ) := fun n a =>
    (hMm n a).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)
  have hmeas2 : ∀ n a, Measurable (fun x : E × Fin 2 => (Δ n a * l2EnvG Me n a x) ^ 2) := fun n a =>
    (measurable_const.mul (hmeasE n a)).pow_const 2
  have hsq : ∀ n a ω, (Δ n a * Me n a ω) ^ 2 ≤ (Δ n a * B n a) ^ 2 := fun n a ω =>
    pow_le_pow_left₀ (mul_nonneg (hΔ0 n a) (hM0 _ _ _))
      (mul_le_mul_of_nonneg_left (hB n a ω) (hΔ0 n a)) 2
  have hbdd : ∀ n a x, |(Δ n a * l2EnvG Me n a x) ^ 2| ≤ (Δ n a * B n a) ^ 2 := fun n a x => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact hsq n a _
  have hint : ∀ n a, Integrable (fun x => (Δ n a * l2EnvG Me n a x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    fun n a => integrable_bdd_mul_chrW (R.ortho n) ⟨(hmeas2 n a).aestronglyMeasurable, ae_of_all _ (hbdd n a)⟩
  refine R.localM_of_bounds (mₑ := l2EnvG Me) hball hCb hCs (fun n a x => rfl) hΔm hdm hV2 hint ?_ ?_
  · choose C2 hC2 using fun a => (hES a).e2
    refine ⟨C₀ * (2 * ∑ a, C2 a), Eventually.of_forall fun n a => ?_⟩
    have hfin : IsFiniteMeasure (R.ν n) := by
      show IsFiniteMeasure (csMeas (volume.restrict (Ch (C.h n) : Set E)))
      have : IsFiniteMeasure (volume.restrict (Ch (C.h n) : Set E)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (volume_Ch_ne_top _).lt_top⟩
      unfold csMeas; infer_instance
    have hi2 : Integrable (fun x => (Δ n a * l2EnvG Me n a x) ^ 2) (R.ν n) :=
      Integrable.of_bound (hmeas2 n a).aestronglyMeasurable _
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbdd n a x)
    have hfst : ∫ x, (Δ n a * l2EnvG Me n a x) ^ 2 ∂R.ν n =
        2 * (Δ n a ^ 2 * ∫ ω in gridCube (d := d) (C.h n) 0, Me n a ω ^ 2) := by
      have := integral_csMeas_fst' (d := d) (hh n)
        (g := fun ω => (Δ n a * Me n a ω) ^ 2)
        ((measurable_const.mul (hMm n a)).pow_const 2) (B := (Δ n a * B n a) ^ 2)
        (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq n a ω)
      rw [show (fun x : E × Fin 2 => (Δ n a * l2EnvG Me n a x) ^ 2) =
        fun x => (fun ω => (Δ n a * Me n a ω) ^ 2) (WithLp.ofLp x.1) from rfl]
      refine this.trans ?_
      simp_rw [mul_pow]; rw [integral_const_mul]
    calc ∫ x, (Δ n a * l2EnvG Me n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n
        ≤ ∫ x, C₀ * (Δ n a * l2EnvG Me n a x) ^ 2 ∂R.ν n :=
          integral_mono (hint n a) (hi2.const_mul C₀) fun x => by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hchr n x) (sq_nonneg _)
      _ = C₀ * (2 * (Δ n a ^ 2 * ∫ ω in gridCube (d := d) (C.h n) 0, Me n a ω ^ 2)) := by
          rw [integral_const_mul, hfst]
      _ ≤ C₀ * (2 * ∑ b, C2 b) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) hC₀
          refine (hC2 a n).trans ?_
          exact Finset.single_le_sum (f := C2) (fun b _ => le_trans (by
            exact mul_nonneg (sq_nonneg _) (setIntegral_nonneg (measurableSet_Icc) fun ω _ => sq_nonneg _))
            (hC2 b n)) (Finset.mem_univ a)
  · intro a ε hε
    filter_upwards [(hES a).e3b ε hε] with n hn x using hn _

end P3FoldCov

end MLEJets.Bridge
