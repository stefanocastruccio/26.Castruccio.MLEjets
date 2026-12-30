import MLEJets.Constr2Concrete
import GaussianLean.Tapers.LPRNoise

/-!
# Construction 2 with its noise components (`prop:nlorders`, *The construction*; `lem:tv-noise`)

The noisy test vectors of the proof of `prop:nlorders` are `P_k = (p_k, σa(g_k))`, with `a(g_k)` the LPR coefficient
vector of `g_k = χe^{-i⟨k,·⟩}` on the separated sub-design `T'`. In the whitened `csBasis` coordinates of
`Constr2HypC`, `u_k = Wᵀa_k/‖p_k‖`, so the noise components are `W⁻ᵀu_k = a(g_k)/‖p_k‖`.

* `Constr2HypCN`: `Constr2HypC` with the Rayleigh clause for every `v` (not only `v_J = 1`; the clause is
  homogeneous, and the noisy model needs every `v` of the jet span) and with the `lem:tv-noise` bound
  `‖∑c_kW⁻ᵀu_k‖² ≤ ε_N²∑|c_k|²`; `Constr2HypCN.toC` forgets the extra clauses.
* `constr2HypCN_of_L2`, `constr2HypCN_of_lpr`: as `constr2HypC_of_L2`, `constr2HypC_of_lpr`, with the noise clause
  (`pCoef_noise`: (W4) `bessel` with `κ`, `‖p_k‖² ≥ (9/16)c_qf₀(k)` from `qnorm_ge` and `pVec_norm_sq_ge`).
* **`constr2HypCN_concrete`**: as `constr2HypC_concrete`, on any annulus radius `K'_n ≤ h_n^{-(1-a)}` (the paper's
  `K' = h^{-d/(2β)}` when `a < 1 − d/(2β)`), with `ε_N² = C h^d(1+K')^{2β}` (`κ = C h^d`, `f₀(k) ≥ c(1+K')^{-2β}`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.WeightedL2 GaussianLean.WaveCoords GaussianLean.ModelCoords GaussianLean.L2Compression MLEJets.TvClose
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Construction 2 with noise components**: `Constr2HypC` with the Rayleigh clause for all `v` and the
`lem:tv-noise` bound on the noise coordinates `W⁻ᵀu_k`. -/
def Constr2HypCN (C : Bridge.P1CovData q N d) (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
    (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (K ρ ε' εU εN : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → Fin (k n) → ℂ)
      (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → (Fin (k n) ⊕ Fin M') → ℂ),
    (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
    (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) ∧
    (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℂ,
      (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
        (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
    (∀ v : Fin q → ℝ, ∀ i,
      |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
        ∑ b, v b * s b (lcPt d (2 * Real.pi / L) i.1)| ≤
      ekC C.f0 χ (fun ω => ∑ b, v b * s b ω) (lcPt d (2 * Real.pi / L) i.1) +
        ε' n * powM C₀ (fun b => |v b|) γ (lcPt d (2 * Real.pi / L) i.1)) ∧
    ∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℂ,
      (star (∑ i, c i • (((Wh'.W n)⁻¹ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i)) ⬝ᵥ
        (∑ i, c i • (((Wh'.W n)⁻¹ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i))).re ≤ εN n ^ 2 * ∑ i, ‖c i‖ ^ 2

lemma Constr2HypCN.toC {C : Bridge.P1CovData q N d} {k : ℕ → ℕ} {e : ∀ n, Fin (k n) → Fin (C.K n)}
    {Wh' : (C.sub k e).Whitening} {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ} {C₀ : ℝ}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} {K ρ ε' εU εN : ℕ → ℝ}
    (h : Constr2HypCN C k e Wh' DrE s γ C₀ χ L K ρ ε' εU εN) (J : Fin q) :
    Constr2HypC C k e Wh' DrE J s γ C₀ χ L K ρ ε' εU := by
  filter_upwards [h] with n ⟨M', u, ut, h1, h2, h3, h4, _⟩
  exact ⟨M', u, ut, h1, h2, h3, fun v _ => h4 v⟩

lemma re_star_dot_self {ι : Type*} [Fintype ι] (v : ι → ℂ) : (star v ⬝ᵥ v).re = ∑ t, ‖v t‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']
  norm_cast

lemma whiten_noise_coords {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : IsUnit W.det)
    (a : ι → ℂ) : ((W⁻¹)ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ ((Wᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ a) = a := by
  rw [mulVec_mulVec, show (fun x : ℝ => (x : ℂ)) = ⇑Complex.ofRealHom from rfl, ← Matrix.map_mul,
    ← transpose_mul, Matrix.mul_nonsing_inv W hW, transpose_one, Matrix.map_one _ (map_zero _) (map_one _),
    one_mulVec]

/-- **`Constr2HypCN` from the `L²(f₀)` form of Construction 2 and the noise bound on the coefficients.** -/
theorem constr2HypCN_of_L2 (C : Bridge.P1CovData q N d) (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
    (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (s : Fin q → E → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ) (χ : E → ℝ) (L : ℝ) (K ρ ε' εU εN : ℕ → ℝ)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hχ : IsTaper χ) (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (h : ∀ᶠ n in atTop, ∃ a : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → Fin (k n) → ℂ,
      (∀ i, ‖∑ t, a i t • waveVec C.f0 ((C.sub k e).x n t)‖ = 1) ∧
      (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℂ,
        ‖∑ i, c i • ((∑ t, a i t • waveVec C.f0 ((C.sub k e).x n t)) -
          ModelClose.nrmz ℂ (qVec C.f0 χ (lat L i.1)))‖ ^ 2 ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
      (∀ v : Fin q → ℝ, ∀ i,
        |(∫ ω, (Bridge.P1CovData.sv DrE n C.η0 v ω + Bridge.P1CovData.sv DrE n C.η0 v (-ω)) / 2 * C.f0 ω *
            ‖∑ t, a i t * Christoffel.wave ((C.sub k e).x n t) ω‖ ^ 2) -
          ∑ b, v b * s b (lcPt d (2 * Real.pi / L) i.1)| ≤
        ekC C.f0 χ (fun ω => ∑ b, v b * s b ω) (lcPt d (2 * Real.pi / L) i.1) +
          ε' n * powM C₀ (fun b => |v b|) γ (lcPt d (2 * Real.pi / L) i.1)) ∧
      ∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℂ,
        ∑ t, ‖∑ i, c i * a i t‖ ^ 2 ≤ εN n ^ 2 * ∑ i, ‖c i‖ ^ 2) :
    Constr2HypCN C k e Wh' DrE s γ C₀ χ L K ρ ε' εU εN := by
  have hfi : Integrable C.f0 := C.f0_int
  have hf0 : ∀ ω, 0 ≤ C.f0 ω := fun ω => (C.f0_pos ω).le
  filter_upwards [h] with n ⟨a, ha1, ha2, ha3, ha4⟩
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
  refine ⟨M', u, ut, fun i => ?_, fun i l => ?_, fun c => ?_, fun v i => ?_, fun c => ?_⟩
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
    convert ha3 v i using 3
  · -- the noise coordinates `W⁻ᵀu_k = a_k`
    have hu : ∀ i, ((W⁻¹)ᵀ.map (fun x : ℝ => (x : ℂ))) *ᵥ u i = a i := fun i => whiten_noise_coords W hW (a i)
    simp_rw [hu]
    rw [re_star_dot_self]
    refine le_trans (le_of_eq ?_) (ha4 c)
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl


/-- **`Constr2HypCN` from LPR weights**: as `constr2HypC_of_lpr`, and if moreover `κ C_N ≤ ε_N²f_min` with
`f_min ≤ f₀(k)` on the annulus, the noise clause holds with `ε_N` (`C_N = B²L^d/((9/16)c_q)`). -/
theorem constr2HypCN_of_lpr (C : Bridge.P1CovData q N d) {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {L : ℝ} (hL : 0 < L)
    (a0 : Fin d → ℝ) (hsupp : Function.support χ ⊆ cube a0 L) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (s : Fin q → E → ℝ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hsenv : ∀ b ω, |s b ω| ≤ Ce * wP (γ b) ω) (hsm : ∀ b, Measurable (s b))
    (hseven : ∀ b ω, s b (-ω) = s b ω) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ Cq γG CN : ℝ, 0 ≤ Cq ∧ 0 ≤ γG ∧ 0 ≤ CN ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
      (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
      (K ρ ε εN : ℕ → ℝ),
      (∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) →
      (∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω) →
      (∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ 1 / 4 ∧ ∃ (u : Fin (k n) → E → ℝ) (K₁ : Set E) (h CW κ : ℝ) (m : ℕ),
        IsLPRWeights ((C.sub k e).x n) u K₁ h CW κ m ∧ (∀ x, x ∉ K₁ → χ x = 0) ∧
        (∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (C.f0 ω) *
            ‖lprM ((C.sub k e).x n) u (tvComb χ L (annIdx d (2 * Real.pi / L) (ρ n) (K n))
                (tvCoef C.f0 χ L c)) ω -
              angFT (tvComb χ L (annIdx d (2 * Real.pi / L) (ρ n) (K n)) (tvCoef C.f0 χ L c)) ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (ε n ^ 2 * ∑ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (K n), ‖c i‖ ^ 2)) ∧
        (∀ i : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)),
          (∫⁻ ω, ENNReal.ofReal (C.f0 ω) * ‖lprM ((C.sub k e).x n) u (modul (lat L i.1) (cplx χ)) ω -
              angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
            ENNReal.ofReal ((ε n * (eLpNorm (fun ω => angFT (cplx χ) (ω - lat L i.1)) 2
              (wμ volume C.f0)).toReal) ^ 2)) ∧
          ∀ b, ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ b)) * C.f0 ω) *
              ‖lprM ((C.sub k e).x n) u (modul (lat L i.1) (cplx χ)) ω - angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
            ENNReal.ofReal (ε n ^ 2 * (1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1))) ∧
        ∃ fmin : ℝ, 0 < fmin ∧ (∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (K n), fmin ≤ C.f0 (lat L i)) ∧
          κ * CN ≤ εN n ^ 2 * fmin) →
      Constr2HypCN C k e Wh' DrE s γ C₀ χ L K ρ (fun n => Cq * (Ce / C₀) * ε n)
        (fun n => 2 * (1 + Real.sqrt γG) * ε n) εN := by
  obtain ⟨Cq, hCq, Hq⟩ := quad_pCoef_paper.{0} hf C.f0_int hχ hne (Finset.univ : Finset (Fin q)) γ
    (fun b _ => hγ b)
  obtain ⟨γG, hγG, HG⟩ := TaperGrid.norm_sum_nrmz_qVec_le hf C.f0_int hχ hne hL
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hcq⟩ := qnorm_ge hf hχ.cplx hne'
  refine ⟨Cq, γG, B ^ 2 * L ^ d / (9 / 16 * cq), hCq, hγG, by positivity,
    fun k e Wh' DrE K ρ ε εN hdri hDs hev => ?_⟩
  refine constr2HypCN_of_L2 C k e Wh' DrE s γ C₀ χ L K ρ _ _ εN hf hχ heven hdri ?_
  filter_upwards [hev] with n ⟨hε0, hε, u, K₁, h, CW, κ, m, hW, hK₁, hb, hloc, fmin, hfmin, hfS, hκN⟩
  set S := annIdx d (2 * Real.pi / L) (ρ n) (K n)
  set x' := (C.sub k e).x n
  obtain ⟨h0, h1, h2⟩ := pVec_close_coords hW hf C.f0_int hχ hne hK₁ L S hε0 hε hb hγG (fun c => HG S c)
  refine ⟨fun i => pCoef C.f0 χ x' u (lat L i.1), h1, h2, fun v i => ?_, fun c => ?_⟩
  pick_goal 2
  · -- `lem:tv-noise` for the LPR coefficients
    have hP₀ : 0 < 9 / 16 * cq * fmin := by positivity
    have hlow : ∀ i : ↥S, 9 / 16 * cq * fmin ≤ ‖pVec C.f0 χ x' u (lat L i.1)‖ ^ 2 := fun i => by
      have h1 := pVec_norm_sq_ge hW hf C.f0_int hχ hK₁ L S hε0 hε hb i.1 i.2
      have h2 := Hcq (lat L i.1)
      have h3 := hfS i.1 i.2
      nlinarith
    have hN := pCoef_noise hW a0 hL hχ.smooth.continuous hχ.compact hB hsupp hK₁ C.f0 S hP₀ hlow c
    refine hN.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _))
    have hκ := hW.kappa_nonneg
    rw [div_le_iff₀ hP₀]
    have e : B ^ 2 * L ^ d / (9 / 16 * cq) * (9 / 16 * cq) = B ^ 2 * L ^ d := by field_simp
    calc κ * B ^ 2 * L ^ d = κ * (B ^ 2 * L ^ d / (9 / 16 * cq)) * (9 / 16 * cq) := by rw [mul_assoc κ (B ^ 2 * L ^ d / (9 / 16 * cq)), e]; ring
      _ ≤ εN n ^ 2 * fmin * (9 / 16 * cq) := by gcongr
      _ = _ := by ring
  set g : E → ℝ := fun ω => ∑ b, v b * s b ω
  have hsv : ∀ ω, Bridge.P1CovData.sv DrE n C.η0 v ω = g ω := fun ω => by
    rw [Bridge.P1CovData.sv_eq_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hDs]
  have hge : ∀ ω, (Bridge.P1CovData.sv DrE n C.η0 v ω + Bridge.P1CovData.sv DrE n C.η0 v (-ω)) / 2 = g ω :=
    fun ω => by
      rw [hsv, hsv]
      have : g (-ω) = g ω := Finset.sum_congr rfl fun b _ => by rw [hseven]
      rw [this]; ring
  simp_rw [hge]
  have hlc : lcPt d (2 * Real.pi / L) i.1 = lat L i.1 := rfl
  rw [hlc]
  have hgm : Measurable g := Finset.measurable_sum _ fun b _ => (hsm b).const_mul _
  have hgB : ∀ ω, |g ω| ≤ ∑ b ∈ Finset.univ, (Ce * |v b|) * (1 + ‖ω‖) ^ (-γ b) := fun ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    have := hsenv b ω
    simp only [wP] at this
    nlinarith [abs_nonneg (v b)]
  have hD := Hq x' u (lat L i.1) (fun b => Ce * |v b|) (fun b _ => mul_nonneg hCe (abs_nonneg _)) hε0 hε hgm
    hgB (hloc i).1 (fun b _ => (hloc i).2 b) (h0 i)
  refine hD.trans (le_of_eq ?_)
  congr 1
  simp only [powM, wP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp


set_option maxHeartbeats 1000000 in
/-- **`Constr2HypCN` on the concrete model**, on any annulus radius `K'_n ≤ h_n^{-(1-a)}`, with
`ε_N² = C h^d(1+K')^{2β}`. -/
theorem constr2HypCN_concrete (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₂ : Set E} (hK₂ : tsupport χ ⊆ interior K₂) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * β < 2 * (m : ℝ) + 2 + d)
    (s : Fin q → E → ℝ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hsenv : ∀ b ω, |s b ω| ≤ Ce * wP (γ b) ω) (hsm : ∀ b, Measurable (s b))
    (hseven : ∀ b ω, s b (-ω) = s b ω) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hx : ∀ n, Function.Injective (C.x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (ρ : ℕ → ℝ)
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω) (Kp : ℕ → ℝ)
    (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n) :
    ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
      (Wh' : (C.sub k e).Whitening) (ε' εU : ℕ → ℝ) (CN : ℝ),
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧ 0 ≤ CN ∧
      Constr2HypCN C k e Wh' DrE s γ C₀ χ L Kp ρ ε' εU
        (fun n => Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) :=
    densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
  set CW := lprCW d m
  obtain ⟨C', hC', HC⟩ := gd_lem_close.{0} hχ hne h1 a0 hL hsupp (CW := CW) (m := m) hcf hCf hd hβ hβm
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hq⟩ := qnorm_ge hf hχ.cplx hne'
  set Cε := C' * (1 + 1 / cq) with hCε
  set a := closeExp d m with ha
  set K : ℕ → ℝ := fun n => h n ^ (-(1 - a)) with hK
  set lam : ℕ → ℝ := fun n => Real.log (1 / h n) with hlam
  set ε : ℕ → ℝ := fun n => Real.sqrt (closeEpsSq d Cε β (h n) (K n) (lam n) m) with hε
  have hhW : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩
  obtain ⟨hev1, hlim⟩ := close_eps_tendsto (C := Cε) hd hmd hβ0
  have hKe : ∀ n, K n = h n ^ (-1 + a) := fun n => by simp only [K]; congr 1; ring
  have hlimε : Tendsto ε atTop (𝓝 0) := by
    have := (hlim.comp hhW).sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, ε, hKe, lam, a]
  -- the sub-designs
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_subset_of_compact hχ.compact.isCompact hK₂
  have hsel : ∀ n, ∃ (k : ℕ) (e : Fin k → Fin (C.K n)) (u : Fin k → E → ℝ), Function.Injective e ∧
      (((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) →
        IsLPRWeights (fun i => C.x n (e i)) u (tsupport χ) (h n) CW (lprKappa d m * h n ^ d) m) := by
    intro n
    by_cases hP : ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂)
    · obtain ⟨k, e, u, he, -, hW⟩ := exists_isLPRWeights_sub m (C.x n) (hh n) (tsupport χ) K₂
        (isClosed_tsupport χ).measurableSet hP.1 hP.2
      exact ⟨k, e, u, he, fun _ => hW⟩
    · exact ⟨0, Fin.elim0, fun _ _ => 0, fun i => Fin.elim0 i, fun h' => absurd h' hP⟩
  choose k e u he hW using hsel
  obtain ⟨Cq, γG, CNq, hCq, hγG, hCNq, H⟩ :=
    constr2HypCN_of_lpr C hf heven hχ hne hL a0 hsupp h1 s γ hγ hCe hsenv hsm hseven hC₀
  have hε0 : ∀ n, 0 ≤ ε n := fun n => Real.sqrt_nonneg _
  have hCN : 0 ≤ lprKappa d m * CNq / cf := div_nonneg (mul_nonneg (lprKappa_nonneg d m) hCNq) hcf.le
  refine ⟨k, e, he, (C.sub k e).sqrtWhitening (C.sub_inj hx he), _, _, lprKappa d m * CNq / cf, ?_,
    fun n => mul_nonneg (by positivity) (hε0 n), ?_, hCN, H k e _ DrE Kp ρ ε _ hdri hDs ?_⟩
  · simpa using hlimε.const_mul (Cq * (Ce / C₀))
  · simpa using hlimε.const_mul (2 * (1 + Real.sqrt γG))
  have hP : ∀ᶠ n in atTop, ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
      ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) := by
    have h4 : Tendsto (fun n => 4 * markovConst d m * h n) atTop (𝓝 0) := by
      simpa using hh0.const_mul (4 * markovConst d m)
    filter_upwards [hfill, h4.eventually (ge_mem_nhds hδ)] with n hn1 hn2
    exact ⟨hn1, fun x hx => (Metric.closedBall_subset_closedBall hn2).trans (hball x hx)⟩
  filter_upwards [hP, hhW.eventually hev1, hlimε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hKp, hKp0] with n hPn hn hε4 hKpn hKp0n
  obtain ⟨hK1, hlam2, hlamKh⟩ := hn
  rw [← hKe n] at hK1 hlamKh
  have hK₁ : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨Ha, -, Hb⟩ := HC (fun i => C.x n (e n i)) (u n) (tsupport χ) (h n) (lprKappa d m * h n ^ d)
    (hW n hPn) hK₁ hK1 hlam2 hlamKh C.f0_meas hflo hfup
  -- comparison of the two `ε²`
  have hhn := hh n
  have hKn : 0 < K n := by simp only [K]; exact Real.rpow_pos_of_pos hhn _
  set X := (h n * K n) ^ (2 * m + 2) * lam n ^ (2 * (m : ℝ) + 2 + d) * K n ^ (2 * (d : ℝ)) +
    lam n ^ (-(2 * β)) with hX
  have hlam0 : 0 < lam n := by linarith
  have hX0 : 0 ≤ X := by positivity
  have hE1 : closeEpsSq d C' β (h n) (K n) (lam n) m = C' * X := rfl
  have hE2 : ε n ^ 2 = Cε * X := by
    simp only [ε]
    rw [Real.sq_sqrt (by unfold closeEpsSq; positivity)]
    rfl
  have hC'ε : C' * X ≤ ε n ^ 2 := by
    rw [hE2]
    refine mul_le_mul_of_nonneg_right ?_ hX0
    have : 0 ≤ C' * (1 / cq) := by positivity
    simp only [Cε]; nlinarith
  have hSp : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ Kp n := fun i hi =>
    ((mem_annIdx (by positivity) i).1 hi).2
  have hS : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ K n := fun i hi =>
    (hSp i hi).trans (by rw [hKe n]; convert hKpn using 2; ring)
  have hKp1 : 0 < 1 + Kp n := by linarith
  refine ⟨hε0 n, hε4, u n, tsupport χ, h n, CW, _, m, hW n hPn, hK₁, fun c => ?_, fun i => ⟨?_, fun b => ?_⟩,
    cf * (1 + Kp n) ^ (-(2 * β)), by positivity, fun i hi => ?_, ?_⟩
  · refine (Hb _ hS c).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hE1]
    exact mul_le_mul_of_nonneg_right hC'ε (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hk := hS i.1 i.2
    have H0 := Ha 0 le_rfl (by rw [mul_zero]; positivity) (lat L i.1) hk
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul, angFT_modul] at H0
    refine H0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, taper_qnorm_eq hf C.f0_int hχ, hE1]
    have hq := Hq (lat L i.1)
    have hfk : 0 ≤ C.f0 (lat L i.1) := (hf.pos _).le
    have hq0 : 0 ≤ qnorm C.f0 (angFT (cplx χ)) (lat L i.1) := le_trans (by positivity) hq
    rw [hE2]
    have h2 : C' * X * C.f0 (lat L i.1) ≤ Cε * X * (cq * C.f0 (lat L i.1)) := by
      have e : Cε * X * (cq * C.f0 (lat L i.1)) = C' * X * C.f0 (lat L i.1) * (cq + 1) := by
        simp only [Cε]; field_simp
      rw [e]
      have : 0 ≤ C' * X * C.f0 (lat L i.1) := by positivity
      nlinarith
    refine h2.trans (mul_le_mul_of_nonneg_left hq ?_)
    simp only [Cε]; positivity
  · have hk := hS i.1 i.2
    have Hγ := Ha (γ b) (hγ b) (hγd b) (lat L i.1) hk
    simp only [angFT_modul] at Hγ
    refine Hγ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hE1, mul_assoc (ε n ^ 2)]
    exact mul_le_mul_of_nonneg_right hC'ε (by have := (hf.pos (lat L i.1)).le; positivity)
  · refine le_trans ?_ (hflo _)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hcf.le
    linarith [hSp i hi]
  · have hX : 0 ≤ lprKappa d m * CNq / cf * h n ^ d * (1 + Kp n) ^ (2 * β) := by positivity
    rw [Real.sq_sqrt hX, Real.rpow_neg hKp1.le]
    have h2 : (1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hKp1 _).ne'
    have e : lprKappa d m * CNq / cf * h n ^ d * (1 + Kp n) ^ (2 * β) * (cf * ((1 + Kp n) ^ (2 * β))⁻¹) =
        lprKappa d m * h n ^ d * CNq * ((1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹) := by
      field_simp
    rw [e, h2, mul_one]

end MLEJets.Part1Lower
