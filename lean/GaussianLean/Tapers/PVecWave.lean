import GaussianLean.Traces.WaveCoords

/-!
# `p_k = 𝓜(χe^{-i⟨k,·⟩})` as a combination of exponentials in `L²(f)`

* `vec_sum_const_mul`: `[∑_i a_i F_i] = ∑_i a_i [F_i]` in `L²(g dμ)` for `F_i ∈ L²(g dμ)` (linearity of `vec`).
* `pVec_eq_sum_wave`: `p_k = ∑_j a_j(χe^{-i⟨k,·⟩}) [e^{i⟨t_j,·⟩}]` (`pVec`, `lprCoef`), the bridge from the
  local-polynomial-reproduction test vector to the coefficient form used by `constr2HypC_of_L2`.
-/

open MeasureTheory GaussianLean.WeightedL2
open scoped ComplexConjugate InnerProductSpace

namespace GaussianLean.Taper

/-- `vec` is additive on `L²(g dμ)` functions. -/
theorem vec_add' {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} {F₁ F₂ : α → ℂ}
    (h₁ : MemLp F₁ 2 (wμ μ g)) (h₂ : MemLp F₂ 2 (wμ μ g)) :
    vec μ g (fun x => F₁ x + F₂ x) = vec μ g F₁ + vec μ g F₂ := by
  rw [show (fun x => F₁ x + F₂ x) = F₁ + F₂ from rfl, vec_eq (h₁.add h₂), vec_eq h₁, vec_eq h₂,
    MemLp.toLp_add]

/-- **Perturbation of a quadratic form in `L²(f dμ)`** (the step `⟨g u,u⟩ − ⟨g ũ,ũ⟩ = ⟨gδ,u⟩ + ⟨gũ,δ⟩` of
`lem:tv-generic`, `δ = u − ũ`): `|∫ f G|u|²| ≤ |∫ f G|ũ|²| + ‖Gδ‖‖u‖ + ‖Gũ‖‖δ‖`, norms in `L²(f dμ)`. -/
theorem abs_integral_quad_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (G : α → ℝ) {u ut : α → ℂ}
    (hu : MemLp u 2 (wμ μ f)) (hut : MemLp ut 2 (wμ μ f))
    (hGu : MemLp (fun x => (G x : ℂ) * (u x - ut x)) 2 (wμ μ f))
    (hGut : MemLp (fun x => (G x : ℂ) * ut x) 2 (wμ μ f)) :
    |∫ x, f x * G x * ‖u x‖ ^ 2 ∂μ| ≤ |∫ x, f x * G x * ‖ut x‖ ^ 2 ∂μ| +
      ‖vec μ f (fun x => (G x : ℂ) * (u x - ut x))‖ * ‖vec μ f u‖ +
      ‖vec μ f (fun x => (G x : ℂ) * ut x)‖ * ‖vec μ f (fun x => u x - ut x)‖ := by
  have hd : MemLp (fun x => u x - ut x) 2 (wμ μ f) := hu.sub hut
  have hq : ∀ w : α → ℂ, MemLp w 2 (wμ μ f) → MemLp (fun x => (G x : ℂ) * w x) 2 (wμ μ f) →
      ⟪vec μ f (fun x => (G x : ℂ) * w x), vec μ f w⟫_ℂ = ((∫ x, f x * G x * ‖w x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro w hw hGw
    rw [inner_vec hf hf0 hGw hw, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    rw [mul_assoc, Complex.conj_mul']
    push_cast; ring
  have hGu' : MemLp (fun x => (G x : ℂ) * u x) 2 (wμ μ f) := by
    refine (hGu.add hGut).ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have hsplit1 : vec μ f (fun x => (G x : ℂ) * u x) =
      vec μ f (fun x => (G x : ℂ) * (u x - ut x)) + vec μ f (fun x => (G x : ℂ) * ut x) := by
    rw [← vec_add' hGu hGut]; congr 1; funext x; ring
  have hsplit2 : vec μ f u = vec μ f (fun x => u x - ut x) + vec μ f ut := by
    rw [← vec_add' hd hut]; congr 1; funext x; ring
  have h1 := hq u hu hGu'
  have h2 := hq ut hut hGut
  set a := vec μ f (fun x => (G x : ℂ) * (u x - ut x))
  set b := vec μ f (fun x => (G x : ℂ) * ut x)
  set dd := vec μ f (fun x => u x - ut x)
  have hid : ((∫ x, f x * G x * ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ((∫ x, f x * G x * ‖ut x‖ ^ 2 ∂μ : ℝ) : ℂ) + (⟪a, vec μ f u⟫_ℂ + ⟪b, dd⟫_ℂ) := by
    rw [← h1, ← h2, hsplit1, inner_add_left]
    rw [show ⟪b, vec μ f u⟫_ℂ = ⟪b, dd⟫_ℂ + ⟪b, vec μ f ut⟫_ℂ by rw [hsplit2, inner_add_right]]
    ring
  have := congrArg (fun z : ℂ => ‖z‖) hid
  simp only [Complex.norm_real, Real.norm_eq_abs] at this
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, add_assoc]
  gcongr
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

/-- Linearity of `vec` on finite combinations of `L²(g dμ)` functions. -/
theorem vec_sum_const_mul {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] {g : α → ℝ}
    (F : ι → α → ℂ) (a : ι → ℂ) (hF : ∀ i, MemLp (F i) 2 (wμ μ g)) :
    vec μ g (fun x => ∑ i, a i * F i x) = ∑ i, a i • vec μ g (F i) := by
  have hm : MemLp (fun x => ∑ i, a i * F i x) 2 (wμ μ g) :=
    memLp_finsetSum Finset.univ fun i _ => (hF i).const_mul (a i)
  rw [vec_eq hm]
  refine Lp.ext ?_
  have hall : ∀ᵐ x ∂(wμ μ g), ∀ i, (a i • vec μ g (F i)) x = a i * F i x :=
    ae_all_iff.2 fun i => by
      filter_upwards [Lp.coeFn_smul (a i) (vec μ g (F i)), coeFn_vec (hF i)] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [hm.coeFn_toLp, coeFn_finset_sum Finset.univ fun i => a i • vec μ g (F i), hall]
    with x h1 h2 h3
  rw [h1, h2]
  exact (Finset.sum_congr rfl fun i _ => h3 i).symm

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`p_k` as a combination of exponentials**: `𝓜(χe^{-i⟨k,·⟩}) = ∑_j a_j [e^{i⟨t_j,·⟩}]` in `L²(f)`. -/
theorem pVec_eq_sum_wave {ι : Type*} [Fintype ι] {f : E → ℝ} (hf : Integrable f) (χ : E → ℝ) (t : ι → E)
    (u : ι → E → ℝ) (k : E) :
    pVec f χ t u k = ∑ j, lprCoef u (modul k (cplx χ)) j • vec volume f (Christoffel.wave (t j)) := by
  unfold pVec
  rw [← vec_sum_const_mul _ _ fun j => WaveCoords.memLp_wave hf (t j)]
  rfl

end GaussianLean.Taper
