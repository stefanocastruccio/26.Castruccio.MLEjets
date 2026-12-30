import MLEJets.LowerTestVecC
import GaussianLean.Traces.WaveCoords

/-!
# `Constr2HypC` from the Construction 2 statements in `L²(f₀)` (whitened coordinates, model vectors)

`constr2HypC_of_L2` derives the coordinate form `Constr2HypC` (complex `u_k ∈ ℂ^{T'}` in the whitened `csBasis`
coordinates, model vectors `ũ_k ∈ ℂ^{T'} ⊕ ℂ^{M'}` with Gram `G̃ = gramT`) from the paper's statements in `L²(f₀)`:
for coefficient vectors `a_k ∈ ℂ^{T'}`, `p_k = ∑_{t∈T'} a_k(t)e^{i⟨t,·⟩}` (the normalized `𝓜(χe^{-i⟨k,·⟩})`),
* `‖p_k‖_{L²(f₀)} = 1`;
* `‖∑_k c_k(p_k − q_k/‖q_k‖)‖_{L²(f₀)}² ≤ ε_U²∑|c_k|²` (`ε_U = ‖U − Ũ‖_op`, `lem:tv-close`);
* `|⟨S_v p_k, p_k⟩ − s_v(k)| ≤ e_k(s_v) + ε'm(k)` (`lem:tv-close`(a)), with `S_v` multiplication by the even part of
  `s_v` (for even `s_v`, `s_v` itself).
The coordinates are `u_k = Wᵀa_k` (`synth_whiten`), orthonormality of the whitened exponentials needs `f₀` even
(`orthonormal_whiten_wave`), the model vectors come from `exists_model_coords` with `Q_k = q_k/‖q_k‖`, and
`⟨Q_k, Q_l⟩ = gramT` is `inner_nrmz_qVec`. The quadratic form of `M_v = l2Mat(s_v)` is `W⁻¹Σ[s_vf₀]W⁻ᵀ`
(`l2Mat_csBasis`), so `u_k^*M_vu_k = a_k^*Σ[s_vf₀]a_k = ∫ s_v^{even} f₀|p_k|²` (`star_whiten_quad`,
`specCov_symmetrize`, `re_star_specCov_quad`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.WeightedL2 GaussianLean.WaveCoords GaussianLean.ModelCoords GaussianLean.L2Compression
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The class of `e^{i⟨x,·⟩}` in `L²(f₀)`. -/
def waveVec (f : E → ℝ) (x : E) : Lp ℂ 2 (wμ volume f) := vec volume f (Christoffel.wave x)

/-- **`Constr2HypC` from the `L²(f₀)` form of Construction 2.** -/
theorem constr2HypC_of_L2 (C : Bridge.P1CovData q N d) (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
    (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (J : Fin q) (s : Fin q → E → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ) (χ : E → ℝ) (L : ℝ) (K ρ ε' εU : ℕ → ℝ)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hχ : IsTaper χ) (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (h : ∀ᶠ n in atTop, ∃ a : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → Fin (k n) → ℂ,
      (∀ i, ‖∑ t, a i t • waveVec C.f0 ((C.sub k e).x n t)‖ = 1) ∧
      (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℂ,
        ‖∑ i, c i • ((∑ t, a i t • waveVec C.f0 ((C.sub k e).x n t)) -
          ModelClose.nrmz ℂ (qVec C.f0 χ (lat L i.1)))‖ ^ 2 ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
      ∀ v : Fin q → ℝ, v J = 1 → ∀ i,
        |(∫ ω, (Bridge.P1CovData.sv DrE n C.η0 v ω + Bridge.P1CovData.sv DrE n C.η0 v (-ω)) / 2 * C.f0 ω *
            ‖∑ t, a i t * Christoffel.wave ((C.sub k e).x n t) ω‖ ^ 2) -
          ∑ b, v b * s b (lcPt d (2 * Real.pi / L) i.1)| ≤
        ekC C.f0 χ (fun ω => ∑ b, v b * s b ω) (lcPt d (2 * Real.pi / L) i.1) +
          ε' n * powM C₀ (fun b => |v b|) γ (lcPt d (2 * Real.pi / L) i.1)) :
    Constr2HypC C k e Wh' DrE J s γ C₀ χ L K ρ ε' εU := by
  have hfi : Integrable C.f0 := C.f0_int
  have hf0 : ∀ ω, 0 ≤ C.f0 ω := fun ω => (C.f0_pos ω).le
  filter_upwards [h] with n ⟨a, ha1, ha2, ha3⟩
  set x' := (C.sub k e).x n
  set W := Wh'.W n
  have hW : IsUnit W.det := Wh'.unit n
  have hWW : W⁻¹ * specCov volume x' C.f0 * W⁻¹ᵀ = 1 := Wh'.inv_eq n
  set φ : Fin (k n) → Lp ℂ 2 (wμ volume C.f0) := fun i => ∑ t, ((W⁻¹ i t : ℝ) : ℂ) • waveVec C.f0 (x' t)
  have hφ : Orthonormal ℂ φ := orthonormal_whiten_wave C.f0_meas hf0 hfi heven x' W⁻¹ hWW
  set u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → Fin (k n) → ℂ :=
    fun i => (Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ a i
  have hsyn : ∀ i, ∑ j, u i j • φ j = ∑ t, a i t • waveVec C.f0 (x' t) := fun i =>
    synth_whiten (fun t => waveVec C.f0 (x' t)) W hW (a i)
  obtain ⟨M', ut, hgram, hclose⟩ :=
    exists_model_coords hφ (fun i : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) =>
      ModelClose.nrmz ℂ (qVec C.f0 χ (lat L i.1)))
  refine ⟨M', u, ut, fun i => ?_, fun i l => ?_, fun c => ?_, fun v hv i => ?_⟩
  · -- unit vectors
    have h1 : ⟪∑ j, u i j • φ j, ∑ j, u i j • φ j⟫_ℂ = star (u i) ⬝ᵥ u i := by
      rw [hφ.inner_sum (u i) (u i) Finset.univ]; simp [dotProduct]
    rw [← h1, hsyn, inner_self_eq_norm_sq_to_K, ha1 i]; simp
  · rw [hgram]; exact inner_nrmz_qVec hf hfi hχ _ _
  · rw [hclose u c]
    simp_rw [hsyn]
    exact ha2 c
  · -- the quadratic form of `M_v`
    have hsvi : Integrable fun ω => Bridge.P1CovData.sv DrE n C.η0 v ω * C.f0 ω := by
      have : (fun ω => Bridge.P1CovData.sv DrE n C.η0 v ω * C.f0 ω) =
          fun ω => ∑ b, v b * (DrE n 0 C.η0 ω (Pi.single b 1) * C.f0 ω) := by
        funext ω; rw [Bridge.P1CovData.sv_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [this]; exact integrable_finsetSum _ fun b _ => (hdri n C.η0 b).const_mul _
    have hsvm : AEStronglyMeasurable (Bridge.P1CovData.sv DrE n C.η0 v) volume := by
      refine (hsvi.aestronglyMeasurable.mul C.f0_meas.inv.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [mul_assoc, mul_inv_cancel₀ (C.f0_pos ω).ne', mul_one]
    have hl2 := l2Mat_csBasis (μ := volume) hf0 C.f0_meas (g := Bridge.P1CovData.sv DrE n C.η0 v) hsvm hsvi
      x' W⁻¹
    have hl2' : l2Mat (csMeas volume) (csBasis C.f0 x' W⁻¹)
        (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1) =
        W⁻¹ * specCov volume x' (fun ω => Bridge.P1CovData.sv DrE n C.η0 v ω * C.f0 ω) * W⁻¹ᵀ := hl2
    have hsym := specCov_symmetrize hsvi x'
    have heh : ∀ ω, (fun ω => (Bridge.P1CovData.sv DrE n C.η0 v ω * C.f0 ω +
        Bridge.P1CovData.sv DrE n C.η0 v (-ω) * C.f0 (-ω)) / 2) (-ω) =
        (fun ω => (Bridge.P1CovData.sv DrE n C.η0 v ω * C.f0 ω +
        Bridge.P1CovData.sv DrE n C.η0 v (-ω) * C.f0 (-ω)) / 2) ω := fun ω => by
      simp only [neg_neg]; ring
    have hsymi : Integrable fun ω => (Bridge.P1CovData.sv DrE n C.η0 v ω * C.f0 ω +
        Bridge.P1CovData.sv DrE n C.η0 v (-ω) * C.f0 (-ω)) / 2 :=
      (hsvi.add (hsvi.comp_neg)).div_const 2
    have hq := re_star_specCov_quad hsymi heh x' (a i)
    rw [← hsym] at hq
    beta_reduce at hq
    have hint : (∫ ω, (Bridge.P1CovData.sv DrE n C.η0 v ω * C.f0 ω +
        Bridge.P1CovData.sv DrE n C.η0 v (-ω) * C.f0 (-ω)) / 2 *
          ‖∑ t, a i t * Christoffel.wave (x' t) ω‖ ^ 2) =
        ∫ ω, (Bridge.P1CovData.sv DrE n C.η0 v ω + Bridge.P1CovData.sv DrE n C.η0 v (-ω)) / 2 * C.f0 ω *
          ‖∑ t, a i t * Christoffel.wave (x' t) ω‖ ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [heven ω]; ring
    have hval : (star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 x' W⁻¹)
        (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1)).map (fun r : ℝ => (r : ℂ)) *ᵥ u i)).re =
        ∫ ω, (Bridge.P1CovData.sv DrE n C.η0 v ω + Bridge.P1CovData.sv DrE n C.η0 v (-ω)) / 2 * C.f0 ω *
          ‖∑ t, a i t * Christoffel.wave (x' t) ω‖ ^ 2 := by
      rw [hl2']
      exact (congrArg Complex.re (star_whiten_quad W _ hW (a i))).trans (hq.trans hint)
    convert ha3 v hv i using 3

end MLEJets.Part1Lower
