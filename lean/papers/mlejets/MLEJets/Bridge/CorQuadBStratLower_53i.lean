import Mathlib
import MLEJets.Bridge.CorQuadBStratML_53i
import MLEJets.Bridge.CorQuadBStrat_53i
import MLEJets.Bridge.P1CorVerifyDBessel
import MLEJets.Bridge.P2NoisyMinimax

/-!
# `cor:quad`(b), design (II): `I^eff_n(θ_j)V_j` of exact order `(n/N^d)^{1-2γ_j/d}`, and maximum likelihood,
under `cor:verify`(d)

Paper, proof of `prop:quad`(c), design (II): `ass:info` gives
`I^eff_n(θ_j) = Δ_{n,jj}^{-2}/(Γ_n⁻¹)_{jj} ≥ λ_min(Γ_n)I_{n,jj} ≥ c∫_{|ω|≤n^{1/d}}w_{γ_j}² ≥ cn^{1-2γ_j/d}`, and
`V_j ≥ cN^{-(d-2γ_j)}`.

* `Jm_ge_53i`: `∫_{|ω|<n^{1/d}} m_a² ≥ 2^{-2γ_a}|B₁| n^{1-2γ_a/d}`; `Jm_le_53i`: `≤ C n^{1-2γ_a/d}` for
  `γ_a < d/2` (polar coordinates, `integral_polar_53e`);
* `quad_diag_53i`, `effInfo_ge_of_infoAss_53i`: `1/(I⁻¹)_{jj} ≥ λ I_{jj}` from the eigenvalue bound of
  `Γ = ΔIΔ`, `Δ = diag(I)^{-1/2}`;
* **`cor_quad_b_strat_d_53i`**: on design (II), every realization, under the conditions of `cor:verify`(d):
  `c(n/N^d)^{1-2γ_j/d} ≤ I^eff_n(θ_b)V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually (upper bound: `I^eff ≤ I_{bb} ≤ CJ_b`,
  `Iθ_diag_le_Jm`), together with `ass:info`, `ass:ident` and the efficiency of maximum likelihood for the same
  model.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Set Asymptotics
open scoped Topology

namespace MLEJets.StratInfoR53i

open GaussianLean MLEJets.Bridge AsymptoticStats.RandomDesign GaussianLean.Skeleton.LK
open GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.PolarR53e MLEJets.QuadCoupR53e

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- `∫_{|ω|<K^{1/d}} m_a² ≥ 2^{-2γ_a}|B₁| K^{1-2γ_a/d}`. -/
theorem Jm_ge_53i (P : P1ScoreFamily q N d) (hd : 0 < d) (a : Fin q) (hγ0 : 0 ≤ P.γ a) (K : ℕ → ℕ) (n : ℕ)
    (hn : 1 ≤ K n) :
    (2 : ℝ) ^ (-(2 * P.γ a)) * (volume (ball (0 : E) 1)).toReal * (K n : ℝ) ^ (1 - 2 * P.γ a / d) ≤
      P.Jm K n a := by
  have := MLEJets.PolarR53e.nontrivial_freq_53e hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set γ := P.γ a
  set R : ℝ := (K n : ℝ) ^ ((d : ℝ)⁻¹)
  have hK1 : (1 : ℝ) ≤ K n := by exact_mod_cast hn
  have hR1 : 1 ≤ R := Real.one_le_rpow hK1 (by positivity)
  have hR0 : 0 < R := by linarith
  set c : ℝ := (2 * R) ^ (-(2 * γ))
  have hm : ∀ ω : E, P.m a ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω => by
    simp only [P1ScoreFamily.m, wN, abs_norm]
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hmcont : Continuous fun ω : E => P.m a ω ^ 2 := by
    simp only [hm]
    exact (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (ne_of_gt (by show (0:ℝ) < 1 + ‖ω‖; positivity))
  have hle : ∀ ω ∈ ball (0 : E) R, c ≤ P.m a ω ^ 2 := fun ω hω => by
    rw [hm]
    rw [mem_ball_zero_iff] at hω
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [hγ0])
  have hint : IntegrableOn (fun ω : E => P.m a ω ^ 2) (ball 0 R) :=
    (hmcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set ball_subset_closedBall
  have h1 : ∫ ω in ball (0 : E) R, c ≤ P.Jm K n a :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint measurableSet_ball hle
  refine le_trans (le_of_eq ?_) h1
  rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.addHaar_ball volume 0 hR0.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  have hRd : R ^ d = (K n : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity), inv_mul_cancel₀ hdR.ne', rpow_one]
  have hc : c = (2 : ℝ) ^ (-(2 * γ)) * R ^ (-(2 * γ)) := mul_rpow (by norm_num) hR0.le
  have hRγ : R ^ (-(2 * γ)) * (K n : ℝ) = (K n : ℝ) ^ (1 - 2 * γ / d) := by
    have hK0 : (0 : ℝ) < K n := by linarith
    rw [show R ^ (-(2 * γ)) = (K n : ℝ) ^ ((d : ℝ)⁻¹ * (-(2 * γ))) from (rpow_mul hK0.le _ _).symm,
      ← rpow_add_one hK0.ne']
    congr 1; field_simp; ring
  rw [hc, hRd]
  calc (2 : ℝ) ^ (-(2 * γ)) * (volume (ball (0 : E) 1)).toReal * (K n : ℝ) ^ (1 - 2 * γ / d)
      = (2 : ℝ) ^ (-(2 * γ)) * (volume (ball (0 : E) 1)).toReal * (R ^ (-(2 * γ)) * (K n : ℝ)) := by
        rw [hRγ]
    _ = _ := by ring

/-- `∫_{|ω|<K^{1/d}} m_a² ≤ C K^{1-2γ_a/d}` for `γ_a < d/2`. -/
theorem Jm_le_53i (P : P1ScoreFamily q N d) (hd : 0 < d) (a : Fin q) (hγ0 : 0 ≤ P.γ a)
    (hγ : P.γ a < d / 2) : ∃ C : ℝ, ∀ (K : ℕ → ℕ) (n : ℕ), 1 ≤ K n →
      P.Jm K n a ≤ C * (K n : ℝ) ^ (1 - 2 * P.γ a / d) := by
  have := nontrivial_freq_53e hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set γ := P.γ a
  have hx : 0 < (d : ℝ) - 2 * γ := by linarith
  set S : ℝ := ∫ y : sphere (0 : E) 1, (1 : ℝ) ∂(volume : Measure E).toSphere
  have hS : 0 ≤ S := integral_nonneg fun _ => zero_le_one
  refine ⟨S / ((d : ℝ) - 2 * γ), fun K n hn => ?_⟩
  set R : ℝ := (K n : ℝ) ^ ((d : ℝ)⁻¹)
  have hK1 : (1 : ℝ) ≤ K n := by exact_mod_cast hn
  have hR0 : 0 < R := by positivity
  have hm : ∀ ω : E, P.m a ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω => by
    simp only [P1ScoreFamily.m, wN, abs_norm]
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1; push_cast; ring
  set r : ℝ → ℝ := (Iio R).indicator fun t => (1 + t) ^ (-(2 * γ))
  have hpol := integral_polar_53e (volume : Measure E) (fun _ => (1 : ℝ)) r
  rw [finrank_euclideanSpace_fin] at hpol
  have hJ : P.Jm K n a = ∫ x : E, (fun _ => (1 : ℝ)) (‖x‖⁻¹ • x) * r ‖x‖ := by
    simp only [P1ScoreFamily.Jm, one_mul]
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = r ‖x‖
    by_cases hxR : ‖x‖ < R
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hxR), show r ‖x‖ = _ from
        indicator_of_mem (show ‖x‖ ∈ Iio R from hxR) _, hm]
    · rw [indicator_of_notMem (fun h => hxR (mem_ball_zero_iff.1 h)), show r ‖x‖ = _ from
        indicator_of_notMem (show ‖x‖ ∉ Iio R from hxR) _]
  rw [hJ, hpol]
  -- the radial integral
  set p : ℝ := (d : ℝ) - 1 - 2 * γ
  have hp : -1 < p := by simp only [p]; linarith
  have hrad : ∫ t in Ioi (0 : ℝ), t ^ (d - 1) * r t ≤ R ^ ((d : ℝ) - 2 * γ) / ((d : ℝ) - 2 * γ) := by
    have hpt : ∀ t ∈ Ioi (0 : ℝ), t ^ (d - 1) * r t ≤ (Ioc (0 : ℝ) R).indicator (fun t => t ^ p) t := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      by_cases htR : t < R
      · rw [show r t = _ from indicator_of_mem (show t ∈ Iio R from htR) _,
          indicator_of_mem (show t ∈ Ioc (0 : ℝ) R from ⟨ht0, htR.le⟩)]
        have h1 : (1 + t) ^ (-(2 * γ)) ≤ t ^ (-(2 * γ)) :=
          Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
        calc t ^ (d - 1) * (1 + t) ^ (-(2 * γ)) ≤ t ^ (d - 1) * t ^ (-(2 * γ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = t ^ p := by
              rw [← rpow_natCast, ← rpow_add ht0, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd.ne'), Nat.cast_one]
              congr 1
      · rw [show r t = _ from indicator_of_notMem (show t ∉ Iio R from htR) _, mul_zero]
        by_cases htR' : t ≤ R
        · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) R from ⟨ht0, htR'⟩)]; positivity
        · rw [indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) R) => htR' h.2)]
    have hint : IntegrableOn (fun t => (Ioc (0 : ℝ) R).indicator (fun t => t ^ p) t) (Ioi 0) := by
      have h1 : IntegrableOn (fun t : ℝ => t ^ p) (Ioc 0 R) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le).1 (intervalIntegral.intervalIntegrable_rpow' hp)
      exact (h1.integrable_indicator measurableSet_Ioc).integrableOn
    calc ∫ t in Ioi (0 : ℝ), t ^ (d - 1) * r t
        ≤ ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) R).indicator (fun t => t ^ p) t := by
          refine integral_mono_of_nonneg ?_ hint ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall hpt))
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
          have ht0 : (0 : ℝ) < t := ht
          have : 0 ≤ r t := by
            simp only [r]
            by_cases htR : t ∈ Iio R
            · rw [indicator_of_mem htR]; positivity
            · rw [indicator_of_notMem htR]
          exact mul_nonneg (by positivity) this
      _ = ∫ t in Ioc (0 : ℝ) R, t ^ p := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Ioc_inter_Ioi, max_self]
      _ = R ^ ((d : ℝ) - 2 * γ) / ((d : ℝ) - 2 * γ) := by
          rw [← intervalIntegral.integral_of_le hR0.le, integral_rpow (Or.inl hp), zero_rpow (by linarith),
            sub_zero, show p + 1 = (d : ℝ) - 2 * γ by simp only [p]; ring]
  have hRpow : R ^ ((d : ℝ) - 2 * γ) = (K n : ℝ) ^ (1 - 2 * γ / d) := by
    rw [← rpow_mul (by positivity)]; congr 1; field_simp
  calc S * ∫ t in Ioi (0 : ℝ), t ^ (d - 1) * r t ≤ S * (R ^ ((d : ℝ) - 2 * γ) / ((d : ℝ) - 2 * γ)) :=
        mul_le_mul_of_nonneg_left hrad hS
    _ = S / ((d : ℝ) - 2 * γ) * (K n : ℝ) ^ (1 - 2 * γ / d) := by rw [hRpow]; ring


omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
lemma quad_diag_53i (δ : Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (w : Fin q → ℝ) :
    quad (diagonal δ * A * diagonal δ) w = quad A (fun a => δ a * w a) := by
  simp only [quad, dotProduct, mulVec, mul_diagonal, diagonal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- `1/(I⁻¹)_{jj} ≥ c I_{jj}` when `Γ = ΔIΔ`, `Δ = diag(I)^{-1/2}`, has smallest eigenvalue `≥ c`. -/
lemma effInfo_ge_53i {I : Matrix (Fin q) (Fin q) ℝ} (hpos : ∀ a, 0 < I a a) {c : ℝ} (hc : 0 < c)
    (heig : ∀ x : Fin q → ℝ, c * (x ⬝ᵥ x) ≤
      quad (diagonal (fun a => 1 / √(I a a)) * I * diagonal (fun a => 1 / √(I a a))) x) (j : Fin q) :
    c * I j j ≤ 1 / I⁻¹ j j := by
  have hlow : ∀ v : Fin q → ℝ, c * ∑ a, v a ^ 2 * I a a ≤ quad I v := fun v => by
    have h := heig (fun a => v a * √(I a a))
    rw [quad_diag_53i] at h
    have e1 : (fun a => 1 / √(I a a) * (v a * √(I a a))) = v := funext fun a => by
      have : √(I a a) ≠ 0 := (Real.sqrt_pos.2 (hpos a)).ne'
      field_simp
    have e2 : (fun a => v a * √(I a a)) ⬝ᵥ (fun a => v a * √(I a a)) = ∑ a, v a ^ 2 * I a a := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun a _ => by
        rw [show v a * √(I a a) * (v a * √(I a a)) = v a ^ 2 * (√(I a a) * √(I a a)) by ring,
          Real.mul_self_sqrt (hpos a).le]
    rwa [e1, e2] at h
  have := (MLEJets.Quad.eff_info_ge hc one_pos hpos hlow (fun a => by rw [one_mul]) j).2
  simpa using this

set_option maxHeartbeats 8000000 in
/-- **`cor:quad`(b), design (II), under `cor:verify`(d): the lower bound and the efficiency of maximum
likelihood**, every realization of the stratified points: for a coordinate `b` of order `γ_j < d/2`,
`I^eff_n(θ_b)V_j ≥ c(n/N^d)^{1-2γ_j/d}` eventually, with `ass:info`, `ass:ident` and `thm:main1`(b) for the same
model (`ml_efficient_strat_d_53i`). -/
theorem cor_quad_b_strat_d_53i (P : P1ScoreLocal' q N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hC2 : P.ScoreC2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m) (T : ℕ → (Fin d → ℤ) → E)
    (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * GaussianLean.R1.wP 1 ω)
    (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hSd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω)
    (hSb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      ‖Sω θ a ω‖ ≤ AL * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the quadrature side: the variance of a coordinate of order `γ_j < d/2`
    {J : ℕ} {bq eq : Fin (J + 1) → E → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} {χ : E → ℝ}
    (HV : ContBasisValue_52s bq eq β γ γR) (he_even : ∀ j y, eq j (-y) = eq j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, eq j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {aN : ℝ} (ha0 : 0 < aN) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj) {V : ℕ → ℝ}
    (hV : ∀ m, V m = L ^ (d : ℝ) / (Dvol * eff) * Gj / contD_53b bq χ L K₀ (cutoff_53b aN (h m)) j)
    (b : Fin q) (hγb : P.γ b = γ j) :
    ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun _ =>
      stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
    let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    (∃ c > (0 : ℝ), ∀ᶠ m in atTop,
      c * ((K m : ℝ) / (h (m + m₀) ^ (-aN)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) ≤ 1 / (M.I m)⁻¹ b b * V (m + m₀)) ∧
    (∃ C : ℝ, ∀ᶠ m in atTop,
      1 / (M.I m)⁻¹ b b * V (m + m₀) ≤ C * ((K m : ℝ) / (h (m + m₀) ^ (-aN)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨m₀, hK1, hrest⟩ := ml_efficient_strat_d_53i P hR hΘc hΘcv hΘU hΘ hd hC2 hDb hfr hvol hh hhpos T hT hγd
    hdiff hgrad hbl hgr Lω hAL hLd hLb Sω hSd hSb hglob hH hHR hHc hHv hη₀ hint hηs
  refine ⟨m₀, hK1, ?_⟩
  intro Pe K x hx M
  have hinfo : InfoAss M := hrest.1
  have hrest2 := hrest.2
  obtain ⟨⟨c₁, hc₁, hdiag⟩, ⟨c₂, hc₂, heig⟩, -⟩ := id hinfo
  have hΓ : ∀ m, M.E.Γ m M.E.η₀ = diagonal (M.Δ m) * M.I m * diagonal (M.Δ m) := fun m =>
    Pe.info_scale K x hx (Pe.Δn K x hx) m Pe.η0
  -- `J_a > 0` and `I_aa > 0`
  set B1 := (volume (ball (0 : E) 1)).toReal
  have hB1 : 0 < B1 := by
    have := MLEJets.PolarR53e.nontrivial_freq_53e hd0
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hJpos : ∀ m a, 0 < M.Jm m a := fun m a => by
    have hJ := Jm_ge_53i Pe hd0 a (Pe.γ_nonneg a) K m (hK1 m)
    have hK0 : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK1 m
    exact lt_of_lt_of_le (by positivity) hJ
  -- `V_j ∼ K_V N^{-(d-2γ_j)}` along the shifted index
  have hh' : Tendsto (fun m => h (m + m₀)) atTop (𝓝[>] 0) := hh.comp (tendsto_add_atTop_nat m₀)
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd0 j (by linarith) (hne j)
  have hej : 0 < ejConst_53b eq γ j := mul_pos hx' hI
  set KV := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b eq γ j)
  have hKV : 0 < KV := by positivity
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd0 hL hK ha0 hh' j hj hDvol heff
    (V := fun m => V (m + m₀)) (fun m => hV _)
  have hf : ∀ᶠ m in atTop, 0 < (h (m + m₀) ^ (-aN)) ^ (-((d : ℝ) - 2 * γ j)) := by
    filter_upwards [hh' self_mem_nhdsWithin] with m hm
    exact rpow_pos_of_pos (rpow_pos_of_pos hm _) _
  have hVb := MLEJets.Quad.bounds_of_isEquivalent hKV hf hV'
  refine ⟨?_, ?_, hinfo, hrest2.1, hrest2.2⟩
  swap
  · -- the upper bound: `I^eff ≤ I_{bb} ≤ C J_b ≤ C' n^{1-2γ_j/d}`
    have hxD : ∀ m k, x m k ∈ D := fun m k =>
      stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos _)) (hT _) k
    obtain ⟨CI, hCI, hIle⟩ := Pe.Iθ_diag_le_Jm hd0 hDb hx hxD
    have hγbj : Pe.γ b < (d : ℝ) / 2 := by rw [show Pe.γ b = γ j from hγb]; exact hj
    obtain ⟨CJ, hCJ⟩ := Jm_le_53i Pe hd0 b (Pe.γ_nonneg b) hγbj
    refine ⟨CI * max CJ 0 * (2 * KV), ?_⟩
    filter_upwards [hdiag, heig, hVb, hh' self_mem_nhdsWithin] with m hdm heigm hVm hhm
    have hIpos : ∀ a, 0 < M.I m a a := fun a => lt_of_lt_of_le (mul_pos hc₁ (hJpos m a)) (hdm a)
    have hsym : (M.I m).IsHermitian := by
      have hs := Pe.Iθ_isSymm K x hx m
      ext i k
      rw [Matrix.conjTranspose_apply, star_trivial]
      exact congrFun (congrFun hs i) k
    have hPD : (M.I m).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv => ?_
      have heig' := heigm (fun a => v a * √(M.I m a a))
      rw [hΓ m, quad_diag_53i] at heig'
      have e1 : (fun a => M.Δ m a * (v a * √(M.I m a a))) = v := funext fun a => by
        have : √(M.I m a a) ≠ 0 := (Real.sqrt_pos.2 (hIpos a)).ne'
        show 1 / √(M.I m a a) * (v a * √(M.I m a a)) = v a
        field_simp
      rw [e1] at heig'
      obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hv (funext hcon)
      have hpos : 0 < (fun a => v a * √(M.I m a a)) ⬝ᵥ (fun a => v a * √(M.I m a a)) := by
        simp only [dotProduct]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => mul_self_nonneg (v i * √(M.I m i i)))
          (Finset.mem_univ a))
        have hw : v a * √(M.I m a a) ≠ 0 := mul_ne_zero ha (Real.sqrt_pos.2 (hIpos a)).ne'
        exact mul_self_pos.2 hw
      have : 0 < quad (M.I m) v := lt_of_lt_of_le (mul_pos hc₂ hpos) heig'
      simpa [quad, star_trivial] using this
    have h1 := MLEJets.Bridge.PosDef.one_le_diag_mul_inv_diag hPD b
    have hinvpos : 0 < (M.I m)⁻¹ b b := by
      have := hPD.inv.diag_pos (i := b)
      simpa using this
    have hEffle : 1 / (M.I m)⁻¹ b b ≤ M.I m b b := by
      rw [div_le_iff₀ hinvpos]; linarith
    have hK0 : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK1 m
    have hN : 0 < h (m + m₀) ^ (-aN) := rpow_pos_of_pos hhm _
    have hJb := hCJ K m (hK1 m)
    rw [show Pe.γ b = γ j from hγb] at hJb
    have hIb : M.I m b b ≤ CI * max CJ 0 * (K m : ℝ) ^ (1 - 2 * γ j / d) := by
      have h2 := hIle m (hK1 m) b
      have h3 : M.Jm m b ≤ max CJ 0 * (K m : ℝ) ^ (1 - 2 * γ j / d) :=
        hJb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc M.I m b b ≤ CI * M.Jm m b := h2
        _ ≤ CI * (max CJ 0 * (K m : ℝ) ^ (1 - 2 * γ j / d)) := mul_le_mul_of_nonneg_left h3 hCI.le
        _ = _ := by ring
    have hV0 : 0 ≤ V (m + m₀) := le_trans (by positivity) hVm.1
    exact MLEJets.Quad.quad_c_upper hK0 hN hdR hV0 (by positivity) (hEffle.trans hIb) hVm.2
  set cJ := (2 : ℝ) ^ (-(2 * γ j)) * B1
  refine ⟨c₂ * (c₁ * cJ) * (KV / 2), by positivity, ?_⟩
  filter_upwards [hdiag, heig, hVb, hh' self_mem_nhdsWithin] with m hdm heigm hVm hhm
  have hIpos : ∀ a, 0 < M.I m a a := fun a => lt_of_lt_of_le (mul_pos hc₁ (hJpos m a)) (hdm a)
  have heig' : ∀ v : Fin q → ℝ, c₂ * (v ⬝ᵥ v) ≤
      quad (diagonal (fun a => 1 / √(M.I m a a)) * M.I m * diagonal (fun a => 1 / √(M.I m a a))) v := by
    intro v
    have := heigm v
    rw [hΓ m] at this
    exact this
  have hEff := effInfo_ge_53i hIpos hc₂ heig' b
  have hJb := Jm_ge_53i Pe hd0 b (Pe.γ_nonneg b) K m (hK1 m)
  have hγb' : Pe.γ b = γ j := hγb
  rw [hγb'] at hJb
  have hn0 : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK1 m
  have hN : 0 < h (m + m₀) ^ (-aN) := rpow_pos_of_pos hhm _
  have hIeff : c₂ * (c₁ * cJ) * (K m : ℝ) ^ (1 - 2 * γ j / d) ≤ 1 / (M.I m)⁻¹ b b := by
    have h1 : c₁ * (cJ * (K m : ℝ) ^ (1 - 2 * γ j / d)) ≤ M.I m b b :=
      le_trans (mul_le_mul_of_nonneg_left hJb hc₁.le) (hdm b)
    calc c₂ * (c₁ * cJ) * (K m : ℝ) ^ (1 - 2 * γ j / d) = c₂ * (c₁ * (cJ * (K m : ℝ) ^ (1 - 2 * γ j / d))) := by
          ring
      _ ≤ c₂ * M.I m b b := mul_le_mul_of_nonneg_left h1 hc₂.le
      _ ≤ _ := hEff
  have hI0 : 0 ≤ 1 / (M.I m)⁻¹ b b := le_trans (by positivity) hIeff
  exact MLEJets.Quad.quad_c_lower hn0 hN hdR (by positivity) hI0 hIeff hVm.1

end MLEJets.StratInfoR53i
