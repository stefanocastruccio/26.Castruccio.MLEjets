import MLEJets.Bridge.ComposePart3Local
import GaussianLean.Traces.GridInfoUpper
import MLEJets.GridTaper.PcLower

/-!
# Part 3 (grids): the upper half of the information input D7 (`P3PcInfoInput`)

`P3PcInfoInput` (D7, `MLEJets.Bridge.ComposePart3Info`) is the conjunction of an upper bound
(`lem:pc-facts`(i)–(ii) with the Christoffel bound) and a lower bound (`lem:pc-lower`). Here it is split:

* `P3PcInfoUpper`, `P3PcInfoLower`: the two halves; `p3PcInfoInput_of_upper_lower`: D7 from them.
* `p3PcInfoUpper_of_grid`: **the upper half proved** (proof of `lem:pc-info`, upper bound) for a grid realization of
  the covariance: `Σₙ = Σ[F_h1_{C_h}]` and `Σ'_{n,a} = Σ[s_aF_h1_{C_h}]` on distinct points `xₙ` (the folded form of
  `lem:trace`), under the hypotheses of `lem:pc-facts` (`P3PcFactsHyp`, `F_h` even and integrable on `C_h`), the
  periodic local-mass inputs at every radius `R < π/h` (`P3ChristDesignR`, the radius-`R` form of
  `P3ChristDesign`), the norming `Δ ≥ 0` and the symbol bound `|s_a| ≤ Km_{γ_a}` (`γ_a ≥ 0`):
  `tr(Σ⁻¹Σ'_vΣ⁻¹Σ'_v) ≤ ∫ s_v²dμ_T ≤ (1+ε)c_D∫_{C_h}s_v² + C₀|B(0,ρ₀)|K²b²` (`trace_specCov_le_split` with
  `christoffel_grid`), `c_D = |D̄|(2π)^{-d}`.

The lower half (`lem:pc-lower` with the choice of `χ, η, δ, R, ρ`) remains a named input.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix Module
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {d q : ℕ}

/-- **Upper half of D7**: `tr(Σ⁻¹Σ'_vΣ⁻¹Σ'_v) ≤ (1+ε)c_DW + Cb²` (`v = Δu`, `b ≥ sup m̄_u`). -/
def P3PcInfoUpper {N : ℕ → ℕ} (h : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (γ : Fin q → ℝ)
    (Δ : ℕ → Fin q → ℝ) (Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ) (cD : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ (u : Fin q → ℝ) (b : ℝ),
    (∀ ω : Fin d → ℝ, ∑ a, |u a| * (Δ n a * mEnv (h n) (γ a) ω) ≤ b) →
      p3TrV Sig dSig n (fun a => Δ n a * u a) ≤
          (1 + ε) * cD * p3SymSq h f g n (fun a => Δ n a * u a) + C * b ^ 2

/-- **Lower half of D7** (`lem:pc-lower` with `s = s_v`, after the choice of `χ, η, δ, R, ρ`). -/
def P3PcInfoLower {N : ℕ → ℕ} (h : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (γ : Fin q → ℝ)
    (Δ : ℕ → Fin q → ℝ) (Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ) (cD : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ (u : Fin q → ℝ) (b : ℝ),
    (∀ ω : Fin d → ℝ, ∑ a, |u a| * (Δ n a * mEnv (h n) (γ a) ω) ≤ b) →
      (1 - ε) * cD * p3SymSq h f g n (fun a => Δ n a * u a) - ε * ∑ a, u a ^ 2 - C * b ^ 2 ≤
        p3TrV Sig dSig n (fun a => Δ n a * u a)

/-- D7 is the conjunction of its two halves. -/
theorem p3PcInfoInput_of_upper_lower {N : ℕ → ℕ} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    {g : Fin q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {Δ : ℕ → Fin q → ℝ}
    {Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ} {dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {cD : ℝ} (hU : P3PcInfoUpper h f g γ Δ Sig dSig cD) (hL : P3PcInfoLower h f g γ Δ Sig dSig cD) :
    P3PcInfoInput h f g γ Δ Sig dSig cD := by
  intro ε hε
  obtain ⟨C₁, h₁⟩ := hU ε hε
  obtain ⟨C₂, h₂⟩ := hL ε hε
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂ u b hb
  have hb2 := sq_nonneg b
  refine ⟨(hn₁ u b hb).trans ?_, le_trans ?_ (hn₂ u b hb)⟩
  · nlinarith [mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hb2]
  · nlinarith [mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hb2]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The periodic local-mass inputs of `christoffel_grid` for the grid design `T_h ⊂ D` at every radius `R < π/h`
(the torus embedding of `B(ω,R)` and the lattice sum bound; `P3ChristDesign` is the radius-`0` case). -/
structure P3ChristDesignR (Fh : ℝ → E → ℝ) (h : ℕ → ℝ) (Tg : ℕ → Finset E) (D : Set E) (rc Cd : ℝ) : Prop where
  bdd : Bornology.IsBounded D
  vol : 0 < (volume (closure D)).toReal
  Cd_nonneg : 0 ≤ Cd
  sub : ∀ n, ∀ t ∈ Tg n, t ∈ D
  mass : ∀ n (R : ℝ), 0 ≤ R → R < π / h n → LocalMass (Fh (h n)) (Tg n) (gridNorm Fh (h n)) R rc Cd

-- `wnorm_indicator_Ch`, `measurableSet_Ch`, `volume_Ch_ne_top`: in the library (`Fourier/ChristoffelGrid`,
-- `Tapers/GridNorms`; round-26 merge).

/-- **Upper half of D7 proved** for a grid realization of the covariance (`lem:pc-facts`(i)–(ii) with
`christoffel_grid`; the upper bound in the proof of `lem:pc-info`). -/
theorem p3PcInfoUpper_of_grid {N : ℕ → ℕ} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    {g : Fin q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {Δ : ℕ → Fin q → ℝ}
    {Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ} {dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (Fh : ℝ → E → ℝ) {CF Mx Cg : ℝ} (hF : P3PcFactsHyp Fh CF Mx Cg) (hFe : ∀ h ω, Fh h (-ω) = Fh h ω)
    (x : ∀ n, Fin (N n) → E) (hx : ∀ n, Function.Injective (x n)) {D : Set E} {rc Cd : ℝ}
    (hdes : P3ChristDesignR Fh h (fun n => Finset.univ.image (x n)) D rc Cd)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    (hFint : ∀ n, IntegrableOn (Fh (h n)) (Ch (h n)))
    (hSig : ∀ n, Sig n 0 = specCov volume (x n) ((Ch (h n) : Set E).indicator (Fh (h n))))
    (hdSig : ∀ n a, dSig n a = specCov volume (x n)
      (fun ω => p3Sym h f g n a (WithLp.ofLp ω) * (Ch (h n) : Set E).indicator (Fh (h n)) ω))
    (hpd : ∀ n, (Sig n 0).PosDef)
    (hΔ : ∀ n a, 0 ≤ Δ n a) (hγ : ∀ a, 0 ≤ γ a)
    (hsm : ∀ n a, Measurable (p3Sym h f g n a))
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |p3Sym h f g n a ω| ≤ K * mEnv (h n) (γ a) ω) :
    P3PcInfoUpper h f g γ Δ Sig dSig ((volume (closure D)).toReal / (2 * π) ^ d) := by
  intro ε hε
  have hFr := christoffel_grid hdes.bdd hdes.vol Fh (r := rc) hF.CF_nonneg hdes.Cd_nonneg hF.pos hF.meas
    hF.ratio hF.grad
  obtain ⟨C₀, hC₀, hnear⟩ := hFr.1
  obtain ⟨ρ₀, h₀, R, hh₀, -, hR, hRh, hfar⟩ := hFr.2 ε hε
  set cD := (volume (closure D)).toReal / (2 * π) ^ d
  have hcD : 0 ≤ cD := by positivity
  set VB := (volume (Metric.ball (0 : E) ρ₀)).toReal
  refine ⟨C₀ * VB * K ^ 2, ?_⟩
  filter_upwards [htend.eventually (ge_mem_nhds hh₀)] with n hn u b hb
  set FC : E → ℝ := (Ch (h n) : Set E).indicator (Fh (h n))
  set v : Fin q → ℝ := fun a => Δ n a * u a
  set sv : E → ℝ := fun ω => ∑ a, v a * p3Sym h f g n a (WithLp.ofLp ω)
  have hFC0 : ∀ ω, 0 ≤ FC ω := fun ω => Set.indicator_nonneg (fun ω _ => (hF.pos _ (hh n) ω).le) ω
  have hFCi : Integrable FC := (integrable_indicator_iff (measurableSet_Ch _)).2 (hFint n)
  have hFCe : ∀ ω, FC (-ω) = FC ω := by
    intro ω
    have hm : (-ω ∈ (Ch (h n) : Set E)) ↔ ω ∈ (Ch (h n) : Set E) := by simp [Ch, abs_neg]
    by_cases hω : ω ∈ (Ch (h n) : Set E)
    · simp only [FC, Set.indicator_of_mem hω, Set.indicator_of_mem (hm.2 hω), hFe]
    · simp only [FC, Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h' => hω (hm.1 h'))]
  -- symbols bounded
  have hmle : ∀ a (ω : Fin d → ℝ), mEnv (h n) (γ a) ω ≤ 1 := fun a ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right Metric.infDist_nonneg) (neg_nonpos.2 (hγ a))
  have hsa : ∀ a ω, |p3Sym h f g n a ω| ≤ K := fun a ω =>
    (hsb n a ω).trans (mul_le_of_le_one_right hK (hmle a ω))
  have hsam : ∀ a, Measurable fun ω : E => p3Sym h f g n a (WithLp.ofLp ω) :=
    fun a => (hsm n a).comp (PiLp.continuous_ofLp 2 _).measurable
  have hsaF : ∀ a (y : E), Integrable fun ω : E => Real.cos (inner ℝ ω y) *
      (p3Sym h f g n a (WithLp.ofLp ω) * FC ω) := by
    intro a y
    have h1 : Integrable fun ω => p3Sym h f g n a (WithLp.ofLp ω) * FC ω :=
      hFCi.bdd_mul (hsam a).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hsa a _)
    exact h1.bdd_mul (by fun_prop) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  -- linearity: `∑ v_a Σ'_a = Σ[s_v F]`
  have hlin : ∑ a, v a • dSig n a = specCov volume (x n) (fun ω => sv ω * FC ω) := by
    ext j k
    simp only [hdSig, Matrix.sum_apply, Matrix.smul_apply, specCov, of_apply, smul_eq_mul, sv]
    rw [Finset.sum_congr rfl fun c _ => (integral_const_mul (v c) _).symm, ← integral_finsetSum _
      fun a _ => (hsaF a _).const_mul _]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [FC, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring)
  -- the bound `|s_v| ≤ Kb`
  have hsvb : ∀ ω, |sv ω| ≤ K * b := by
    intro ω
    calc |sv ω| ≤ ∑ a, |v a * p3Sym h f g n a (WithLp.ofLp ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |u a| * (Δ n a * (K * mEnv (h n) (γ a) (WithLp.ofLp ω))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, show |v a| = |u a| * Δ n a by simp only [v, abs_mul, abs_of_nonneg (hΔ n a)]; ring]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsb n a _) (hΔ n a)) (abs_nonneg _)
      _ = K * ∑ a, |u a| * (Δ n a * mEnv (h n) (γ a) (WithLp.ofLp ω)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ K * b := mul_le_mul_of_nonneg_left (hb _) hK
  have hsvm : Measurable sv := Finset.measurable_sum _ fun a _ => (hsam a).const_mul _
  -- Christoffel bounds for `F·1_{C_h}`
  have hhn1 : h n ≤ 1 := hh1 n
  have hfar' : ∀ ω ∈ (Ch (h n) : Set E), ρ₀ ≤ ‖ω‖ → ∀ a : E → ℂ,
      wnorm FC (trigPoly (Finset.univ.image (x n)) a) ≤ ENNReal.ofReal 1 →
      FC ω * ‖trigPoly (Finset.univ.image (x n)) a ω‖ ^ 2 ≤ ((1 + ε) * cD) * 1 := by
    intro ω hω hρ a ha
    rw [wnorm_indicator_Ch] at ha
    have hRn : R < π / h n := hRh.trans_le (div_le_div_of_nonneg_left pi_pos.le (hh n) hn)
    have := hfar (h n) (hh n) hn _ (hdes.sub n) (hdes.mass n R hR hRn) ω hω hρ a 1 zero_le_one ha
    simp only [FC, Set.indicator_of_mem hω]
    rw [finrank_euclideanSpace_fin] at this
    linarith
  have hnear' : ∀ ω, ∀ a : E → ℂ,
      wnorm FC (trigPoly (Finset.univ.image (x n)) a) ≤ ENNReal.ofReal 1 →
      FC ω * ‖trigPoly (Finset.univ.image (x n)) a ω‖ ^ 2 ≤ C₀ * 1 := by
    intro ω a ha
    rw [wnorm_indicator_Ch] at ha
    by_cases hω : ω ∈ (Ch (h n) : Set E)
    · simp only [FC, Set.indicator_of_mem hω]
      exact hnear (h n) (hh n) hhn1 _ (hdes.sub n) (hdes.mass n 0 le_rfl (by have := hh n; positivity))
        a 1 zero_le_one ha ω
    · simp only [FC, Set.indicator_of_notMem hω, zero_mul]; linarith
  have hSpd : (specCov volume (x n) FC).PosDef := by rw [← hSig]; exact hpd n
  have key := trace_specCov_le_split (measurableSet_Ch _) (volume_Ch_ne_top _) hFCi hFC0
    (fun ω hω => Set.indicator_of_notMem hω _) hSpd hFCe hsvm (Eventually.of_forall hsvb)
    (by positivity) hC₀ hfar' hnear'
  -- identify both sides
  have hT : p3TrV Sig dSig n v = ((specCov volume (x n) FC)⁻¹ * specCov volume (x n) (fun ω => sv ω * FC ω) *
      (specCov volume (x n) FC)⁻¹ * specCov volume (x n) (fun ω => sv ω * FC ω)).trace := by
    unfold p3TrV; rw [hlin, hSig]
  have hW : ∫ ω in (Ch (h n) : Set E), sv ω ^ 2 = p3SymSq h f g n v := by
    rw [MLEJets.PcLower.Ch_eq_preimage (hh n), p3SymSq]
    exact MLEJets.PcLower.setIntegral_ofLp (gridCube (d := d) (h n) 0) (fun y => (∑ a, v a * p3Sym h f g n a y) ^ 2)
  have hB : ∫ ω in (Ch (h n) : Set E) ∩ {ω | ‖ω‖ < ρ₀}, sv ω ^ 2 ≤ VB * (K ^ 2 * b ^ 2) := by
    have hsub : (Ch (h n) : Set E) ∩ {ω | ‖ω‖ < ρ₀} ⊆ Metric.ball 0 ρ₀ := fun ω hω => by
      simpa using hω.2
    have hfin : volume ((Ch (h n) : Set E) ∩ {ω | ‖ω‖ < ρ₀}) < ⊤ :=
      (measure_mono hsub).trans_lt measure_ball_lt_top
    have h1 := norm_setIntegral_le_of_norm_le_const hfin (C := K ^ 2 * b ^ 2) (f := fun ω => sv ω ^ 2)
      (fun ω _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsvb ω) 2)
    have h2 : volume.real ((Ch (h n) : Set E) ∩ {ω | ‖ω‖ < ρ₀}) ≤ VB :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
    have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h1)
    nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg b)]
  have hW' := hW ▸ key
  rw [← hT] at hW'
  calc p3TrV Sig dSig n v ≤ (1 + ε) * cD * p3SymSq h f g n v + C₀ * ∫ ω in (Ch (h n) : Set E) ∩ {ω | ‖ω‖ < ρ₀},
        sv ω ^ 2 := hW'
    _ ≤ (1 + ε) * cD * p3SymSq h f g n v + C₀ * VB * K ^ 2 * b ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hB hC₀]

end MLEJets.Bridge
