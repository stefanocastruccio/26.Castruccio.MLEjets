import MLEJets.Bridge.CounterDesign_56f
import MLEJets.Density
import MLEJets.NlBoundaryUpper

/-!
# the upper bound of `prop:densitycounter`

Paper: `supp/part2.tex`, `prop:densitycounter`, proof, step *Upper bound*. `Σ = Σ_f + σ²I`.

* `lintegral_min_le_56f`: `∫ min{1, n(1+|ω|)^{-2β}} dω ≤ C N_n^d`, `N_n = n^{1/(2β)}`, explicit `C`.
* **`block_trace_le_56f`**: `m ≤ 2θn` locations in a set `A` with `|A| = θ`: `tr(Σ_fΣ⁻¹) ≤ C_θ + C'θN_n^d`, with
  `C'` explicit in `d, β, C_f, σ²` (`gd-lem:bessel`(a), `eq:tr-noisyk` with `ε = 1`).
* **`design_trace_le_56f`**: for the design, `tr(Σ_fΣ⁻¹) ≤ tr(Σ_{f,11}Σ_{11}⁻¹) + m_n`.
* `info_le_trace_56f`: `I_{n,JJ} ≤ (C_ℓ²/2)tr(Σ_fΣ⁻¹)`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Metric Set Matrix Module
open scoped Topology ENNReal

namespace MLEJets.DensCounterR56f

open GaussianLean GaussianLean.Christoffel MLEJets.NlMass

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The volume constant of `∫ min{1, n(1+|ω|)^{-2β}}`. -/
def volK_56f (d : ℕ) (β : ℝ) : ℝ :=
  nlmassK d (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) β 0 *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)

lemma vB_pos_56f (d : ℕ) : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma volK_nonneg_56f {β : ℝ} (hβ : (d : ℝ) < 2 * β) : 0 ≤ volK_56f d β := by
  have h1 := vB_pos_56f d
  have h2 : 0 < 2 * β + 0 - d := by linarith
  unfold volK_56f nlmassK
  positivity

/-- `∫ min{1, n(1+|ω|)^{-2β}} dω ≤ C(d,β) N_n^d`. -/
lemma lintegral_min_le_56f [Nontrivial E] {β : ℝ} (hβ : (d : ℝ) < 2 * β) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ ω : E, ENNReal.ofReal (min 1 (n * (1 + ‖ω‖) ^ (-(2 * β)))) ≤
      ENNReal.ofReal (volK_56f d β * ((n : ℝ) ^ (2 * β)⁻¹) ^ d) := by
  have hfr : finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 < β := by linarith
  have hvB := vB_pos_56f d
  set vB := volume.real (ball (0 : E) 1) with hvBdef
  set N := (n : ℝ) ^ (2 * β)⁻¹ with hN
  have hN1 : 1 ≤ N := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hN0 : 0 < N := by linarith
  have hnN : (n : ℝ) = N ^ (2 * β) := (Real.rpow_inv_rpow (Nat.cast_nonneg n) (by positivity)).symm
  have hm : Measurable fun ω : E => ENNReal.ofReal (min 1 (n * (1 + ‖ω‖) ^ (-(2 * β)))) := by fun_prop
  have h := (gdhs_d_noise (V := E) _ hm (C := 1) (n := n) (β := β) zero_le_one (fun ω => by rw [one_mul])).2
    (N := N) (γ := 0) (K := (d : ℝ) * vB / (2 * β + 2 * 0 - d)) (K' := 2 ^ (2 * (0 : ℝ)) / vB) hN0 hnN
    (by have : 0 < 2 * β + 2 * 0 - d := by linarith
        positivity) (by positivity) ?_ ?_
  · simp only [mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, lintegral_one, one_mul] at h
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.restrict_apply_univ,
      Measure.addHaar_closedBall _ _ hN0.le, hfr] at h
    have hB : volume (ball (0 : E) 1) = ENNReal.ofReal vB := (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have hK1 : 0 ≤ (d : ℝ) * vB / (2 * β + 0 - d) := by
      have : 0 < 2 * β + 0 - (d : ℝ) := by linarith
      positivity
    refine h.trans (le_of_eq ?_)
    rw [hB, ← ENNReal.ofReal_mul hK1, ← ENNReal.ofReal_mul (by positivity : 0 ≤ N ^ d), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [volK_56f, nlmassK, ← hvBdef, Real.rpow_zero]; ring
  · have := lintegral_tail_rpow_le (volume : Measure E) (s := 2 * β + 2 * 0) (by rw [hfr]; linarith) hN0
    rw [hfr] at this ⊢
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [show (d : ℝ) - (2 * β + 2 * 0) = d - 2 * β - 2 * 0 by ring]; ring
  · exact rpow_le_lintegral_ball (volume : Measure E) (γ := 0) le_rfl hN1

/-- The constant `C'` of the block bound; independent of `θ`. -/
def blockK_56f (d : ℕ) (β Cf σ2 : ℝ) : ℝ := 2 * max (1 / (2 * Real.pi) ^ d) (Cf / σ2) * volK_56f d β

lemma blockK_nonneg_56f {β Cf σ2 : ℝ} (hβ : (d : ℝ) < 2 * β) : 0 ≤ blockK_56f d β Cf σ2 := by
  have := volK_nonneg_56f hβ
  have h1 : 0 ≤ max (1 / (2 * Real.pi) ^ d) (Cf / σ2) := le_max_of_le_left (by positivity)
  unfold blockK_56f; positivity

/-- **Block `1`**: at most `2θn` locations in a set `A` with `|Ā| = θ > 0`: `tr(Σ_fΣ⁻¹) ≤ C_θ + C'θN_n^d`. -/
theorem block_trace_le_56f [Nontrivial E] {A : Set E} (hA : Bornology.IsBounded A) {θ : ℝ} (hθ : 0 < θ)
    (hvol : (volume (closure A)).toReal = θ) {CF M : ℝ} (hCF : 0 ≤ CF) {β Cf σ2 : ℝ} (hσ : 0 < σ2)
    (hβ : (d : ℝ) < 2 * β) {f : E → ℝ} (hpos : ∀ x, 0 < f x) (heven : ∀ ω, f (-ω) = f ω)
    (hfm : Measurable f) (hfi : Integrable f) (hratio : ∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → f ω ≤ (1 + η) * f (ω - ζ))
    (hdecay : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ {n m : ℕ} (y : Fin m → E), 1 ≤ n → (m : ℝ) ≤ 2 * θ * n → (∀ j, y j ∈ A) →
      (specCov volume y f * (specCov volume y f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹).trace ≤
        Cθ + blockK_56f d β Cf σ2 * θ * ((n : ℝ) ^ (2 * β)⁻¹) ^ d := by
  have hfr : finrank ℝ E = d := finrank_euclideanSpace_fin
  obtain ⟨C₀, hC₀, hch⟩ := christDens_le hA CF M hCF
  obtain ⟨ρ, hρ⟩ := christDens_le_far hA (by rw [hvol]; exact hθ) CF M hCF f hpos hfm hratio hslow 1 one_pos
  rw [hvol, hfr] at hρ
  set L := volume.real (closedBall (0 : E) ρ)
  refine ⟨C₀ * L, mul_nonneg hC₀ measureReal_nonneg, fun {n m} y hn hm hyA => ?_⟩
  set mx := max (1 / (2 * Real.pi) ^ d) (Cf / σ2)
  have hmx : 0 ≤ mx := le_max_of_le_left (by positivity)
  have hT : ∀ t ∈ Finset.univ.image y, t ∈ A := fun t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hyA j
  have hkc : ∀ ω, ENNReal.ofReal (gramDensEps volume y f σ2 ω) ≤ christDens f (Finset.univ.image y) ω := fun ω =>
    gramDensEps_le_christDens y hfi (fun ω => (hpos ω).le) heven hσ ω
  have hpt : ∀ ω : E, ENNReal.ofReal (gramDensEps volume y f σ2 ω) ≤
      (closedBall (0 : E) ρ).indicator (fun _ => ENNReal.ofReal C₀) ω +
        ENNReal.ofReal (2 * mx * θ) * ENNReal.ofReal (min 1 (n * (1 + ‖ω‖) ^ (-(2 * β)))) := by
    intro ω
    by_cases hω : ‖ω‖ ≤ ρ
    · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hω)]
      exact ((hkc ω).trans (hch f hpos hfm hratio _ hT ω)).trans le_self_add
    · rw [Set.indicator_of_notMem (fun h => hω (mem_closedBall_zero_iff.1 h)), zero_add,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : gramDensEps volume y f σ2 ω ≤ (1 + 1) * (θ / (2 * Real.pi) ^ d) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((hkc ω).trans (hρ _ hT ω (not_le.1 hω).le))
      have h2 := gramDensEps_le_noise y (fun ω => (hpos ω).le) hfi hσ ω
      have hw : 0 ≤ (n : ℝ) * (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
      rcases le_total 1 ((n : ℝ) * (1 + ‖ω‖) ^ (-(2 * β))) with h | h
      · rw [min_eq_left h, mul_one]
        calc gramDensEps volume y f σ2 ω ≤ (1 + 1) * (θ / (2 * Real.pi) ^ d) := h1
          _ = 2 * (1 / (2 * Real.pi) ^ d) * θ := by ring
          _ ≤ 2 * mx * θ := by gcongr; exact le_max_left _ _
      · rw [min_eq_right h]
        calc gramDensEps volume y f σ2 ω ≤ m * f ω / σ2 := h2
          _ ≤ (2 * θ * n) * (Cf * (1 + ‖ω‖) ^ (-(2 * β))) / σ2 := by
            have := hdecay ω; have := (hpos ω).le; gcongr
          _ = 2 * (Cf / σ2) * θ * (n * (1 + ‖ω‖) ^ (-(2 * β))) := by ring
          _ ≤ 2 * mx * θ * (n * (1 + ‖ω‖) ^ (-(2 * β))) := by gcongr; exact le_max_right _ _
  have hmass := lintegral_gramDensEps (μ := volume) y (fun ω => (hpos ω).le) hfi hfm hσ
  have hpow : 0 ≤ ((n : ℝ) ^ (2 * β)⁻¹) ^ d := by positivity
  have hK := volK_nonneg_56f hβ
  have hmain : ENNReal.ofReal (specCov volume y f *
      (specCov volume y f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹).trace ≤
      ENNReal.ofReal (C₀ * L + blockK_56f d β Cf σ2 * θ * ((n : ℝ) ^ (2 * β)⁻¹) ^ d) := by
    rw [← hmass]
    calc _ ≤ ∫⁻ ω : E, ((closedBall (0 : E) ρ).indicator (fun _ => ENNReal.ofReal C₀) ω +
          ENNReal.ofReal (2 * mx * θ) * ENNReal.ofReal (min 1 (n * (1 + ‖ω‖) ^ (-(2 * β))))) := lintegral_mono hpt
      _ = ENNReal.ofReal C₀ * volume (closedBall (0 : E) ρ) +
          ENNReal.ofReal (2 * mx * θ) * ∫⁻ ω : E, ENNReal.ofReal (min 1 (n * (1 + ‖ω‖) ^ (-(2 * β)))) := by
          rw [lintegral_add_left (measurable_const.indicator measurableSet_closedBall),
            lintegral_indicator measurableSet_closedBall, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal L + ENNReal.ofReal (2 * mx * θ) *
          ENNReal.ofReal (volK_56f d β * ((n : ℝ) ^ (2 * β)⁻¹) ^ d) := by
          gcongr
          · exact (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).ge
          · exact lintegral_min_le_56f hβ hn
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (mul_nonneg hC₀ measureReal_nonneg) (by positivity)]
          congr 1; unfold blockK_56f; ring
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 hmain
  exact add_nonneg (mul_nonneg hC₀ measureReal_nonneg)
    (mul_nonneg (mul_nonneg (blockK_nonneg_56f hβ) hθ.le) hpow)

/-- The covariance of observations taking values in a finite set of `m` points is `EKEᵀ`, `K` the covariance at the
points. -/
lemma specCov_factor_56f {k m : ℕ} (y : Fin k → E) (z : Fin m → E) (idx : Fin k → Fin m) (h : ∀ j, y j = z (idx j))
    (f : E → ℝ) : specCov volume y f = (Matrix.of fun j l => if idx j = l then (1 : ℝ) else 0) * specCov volume z f *
      (Matrix.of fun j l => if idx j = l then (1 : ℝ) else 0)ᵀ := by
  ext i j
  simp [Matrix.mul_apply, specCov, h]

/-- **The two blocks**: for the design of `prop:densitycounter`, `tr(Σ_fΣ⁻¹) ≤ tr(Σ_{f,11}Σ_{11}⁻¹) + m_n`, block `1`
being a design `y` of `n₁` locations in `D₁`. -/
theorem design_trace_le_56f {i0 : Fin d} {θ β : ℝ} {n : ℕ} (hn : 0 < n) {x : Fin n → E}
    (hx : IsCounterDesign_56f i0 θ β n x) {f : E → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f) {σ2 : ℝ}
    (hσ : 0 < σ2) :
    ∃ (m : ℕ) (y : Fin m → E), m = (gridL_56f i0 θ n).ncard ∧ (∀ j, y j ∈ boxL_56f i0 θ) ∧
      (specCov volume x f * (specCov volume x f + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).trace ≤
        (specCov volume y f * (specCov volume y f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹).trace +
          (gridR_56f i0 θ β n).ncard := by
  classical
  let c : Fin n → Fin 2 := fun j => if x j ∈ boxL_56f i0 θ then 0 else 1
  let m : Fin 2 → ℕ := fun i => Fintype.card {j // c j = i}
  let σ : (Σ i, Fin (m i)) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun i => (Fintype.equivFin {j // c j = i}).symm).trans (Equiv.sigmaFiberEquiv c)
  have hσc : ∀ i k, c (σ ⟨i, k⟩) = i := fun i k => ((Fintype.equivFin {j // c j = i}).symm k).2
  have hB := gridR_finite_56f i0 (θ := θ) (β := β) hn
  have : Finite (gridR_56f i0 θ β n) := hB
  let eB : Fin (gridR_56f i0 θ β n).ncard ≃ gridR_56f i0 θ β n :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm
  have hL : ∀ k, x (σ ⟨0, k⟩) ∈ boxL_56f i0 θ := fun k => by
    by_contra h
    have := hσc 0 k
    simp only [c, ite_eq_right h] at this
    exact one_ne_zero this
  have hR : ∀ k, x (σ ⟨1, k⟩) ∈ gridR_56f i0 θ β n := fun k => by
    rcases hx.mem (σ ⟨1, k⟩) with h | h
    · have := hσc 1 k
      simp only [c, ite_eq_left h.1] at this
      exact absurd this zero_ne_one
    · exact h
  refine ⟨m 0, fun k => x (σ ⟨0, k⟩), ?_, hL, ?_⟩
  · rw [← hx.card_boxL, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun j => ?_)
    show (if x j ∈ boxL_56f i0 θ then (0 : Fin 2) else 1) = 0 ↔ x j ∈ boxL_56f i0 θ
    split_ifs with h <;> simp [h]
  · let idx : Fin (m 1) → Fin (gridR_56f i0 θ β n).ncard := fun k => eB.symm ⟨_, hR k⟩
    have hidx : ∀ k, x (σ ⟨1, k⟩) = (eB (idx k) : E) := fun k => by simp [idx]
    have h := Skeleton.P2_densitycounter_trace (specCov_posSemidef (μ := volume) x hf0 hfi) hσ σ
      (Matrix.of fun j l => if idx j = l then (1 : ℝ) else 0)
      (specCov_posSemidef (μ := volume) (fun l => (eB l : E)) hf0 hfi)
      (specCov_factor_56f (fun k => x (σ ⟨1, k⟩)) (fun l => (eB l : E)) idx hidx f)
    exact h

end MLEJets.DensCounterR56f

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set Module GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma score_sq_le_56f (J : Fin q) (ω : E) : P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ P.Cℓ ^ 2 := by
  have h1 := P.Dℓ_le_wP J ω
  have hw : wP (P.γ J) ω ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [P.γ_nonneg J])
  have hw0 : 0 ≤ wP (P.γ J) ω := by unfold wP; positivity
  have hC0 := P.Cℓ_nonneg
  have : |P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)| ≤ P.Cℓ := h1.trans (by nlinarith)
  nlinarith [abs_nonneg (P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)), sq_abs (P.Dℓ P.θ0 P.η0 ω (Pi.single J 1))]

/-- **`I_{n,JJ} ≤ (C_ℓ²/2)tr(Σ_fΣ⁻¹)`** (`gd-lem:bessel`(a),(c), `|s_J| ≤ C_ℓ`), every design in a bounded set. -/
theorem info_le_trace_56f (hσ : 0 < σ0sq) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (n : ℕ) (J : Fin q) :
    P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J) ≤ P.Cℓ ^ 2 / 2 *
      (specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) *
        (specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) +
          σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹).trace := by
  set f0 : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)
  have hfi : Integrable f0 := P.integrable_exp P.θ0 P.η0
  have hfm : Measurable f0 := Real.measurable_exp.comp (P.meas _ _)
  have hI := P2CovData.info_jet_le_integral (P2Atoms.triv (q + 1) r K)
    (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD) n (Fin.castSucc_ne_last J)
  rw [P.noisy_info_eq K x σ0sq hσ (fun _ _ => 1) (fun _ _ => one_pos) (P2Atoms.triv (q + 1) r K) n] at hI
  refine hI.trans ?_
  set k := fun ω => gramDensEps volume (x n) f0 σ0sq ω
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (x n) (fun ω => (Real.exp_pos _).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (x n) hfm σ0sq
  have heq : (fun ω => (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).symbol n
      (Fin.castSucc J) ω ^ 2 * gramDensEps volume (x n) f0 σ0sq ω) =
      fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 * k ω := by
    funext ω; rw [P.noisyNlMassHyp_symbol_one K x σ0sq hσ hD hxD]
  change (∫ ω, (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).symbol n
      (Fin.castSucc J) ω ^ 2 * gramDensEps volume (x n) f0 σ0sq ω) / 2 ≤ _
  rw [heq]
  have hmass := lintegral_gramDensEps (μ := volume) (x n) (fun ω => (Real.exp_pos (P.ℓ P.θ0 P.η0 ω)).le) hfi hfm hσ
  have hki : Integrable k := by
    refine ⟨hkm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hk0)]
    exact hmass.trans_lt ENNReal.ofReal_lt_top
  have htr0 : 0 ≤ (specCov volume (x n) f0 * (specCov volume (x n) f0 +
      σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹).trace := by
    have hS := specCov_posSemidef (μ := volume) (x n) (fun ω => (Real.exp_pos (P.ℓ P.θ0 P.η0 ω)).le) hfi
    exact trace_mul_nonneg_of_posSemidef hS (posDef_add_noise hS hσ).inv.posSemidef
  have hint : ∫ ω, k ω = (specCov volume (x n) f0 * (specCov volume (x n) f0 +
      σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹).trace := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hk0) hkm.aestronglyMeasurable]
    show (∫⁻ ω, ENNReal.ofReal (gramDensEps volume (x n) f0 σ0sq ω)).toReal = _
    rw [hmass, ENNReal.toReal_ofReal htr0]
  have hle : ∫ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 * k ω ≤ ∫ ω, P.Cℓ ^ 2 * k ω :=
    integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω)) (hki.const_mul _)
      (Eventually.of_forall fun ω => mul_le_mul_of_nonneg_right (P.score_sq_le_56f J ω) (hk0 ω))
  rw [integral_const_mul, hint] at hle
  linarith

end MLEJets.Bridge.P1ScoreFamily
