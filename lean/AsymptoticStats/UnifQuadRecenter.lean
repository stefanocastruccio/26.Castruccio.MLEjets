import AsymptoticStats.UniformLAN

/-!
# Recentring a uniform quadratic approximation

`UnifQuadApproxOn.recenter`: if `Gₙ(u,η) ≈ uᵀZ'ₙ - ½uᵀΓ'ₙu` uniformly on `‖u‖ ≤ T`, `η ∈ H₁` (in outer
probability), `Z'ₙ - Zₙ = o_P(1)` and `Γ'ₙ - Γₙ → 0` entrywise, then the same holds with `(Zₙ, Γₙ)`.

No `sorry`, no `axiom`.
-/

open MeasureTheory Set Filter Function Matrix
open scoped ENNReal Topology

namespace AsymptoticStats

variable {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {N : Type*} {P : ∀ n, Measure (Ω n)}

lemma abs_coord_le_of_norm {u : Fin q → ℝ} {T : ℝ} (hu : ‖u‖ ≤ T) (i : Fin q) : |u i| ≤ T :=
  (by simpa using norm_le_pi_norm u i : |u i| ≤ ‖u‖).trans hu

/-- `|uᵀv| ≤ q T ‖v‖` for `‖u‖ ≤ T` (sup norms). -/
lemma abs_dotProduct_le_of_norm {u v : Fin q → ℝ} {T : ℝ} (hu : ‖u‖ ≤ T) : |u ⬝ᵥ v| ≤ q * T * ‖v‖ := by
  rw [dotProduct]
  calc |∑ i, u i * v i| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin q, T * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le_of_norm hu i) (by simpa using norm_le_pi_norm v i) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_coord_le_of_norm hu i))
    _ = q * T * ‖v‖ := by simp [Finset.sum_const]; ring

/-- `|uᵀMu| ≤ T² ∑ᵢⱼ|Mᵢⱼ|` for `‖u‖ ≤ T`. -/
lemma abs_quad_le_of_norm {u : Fin q → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : ‖u‖ ≤ T) (M : Matrix (Fin q) (Fin q) ℝ) :
    |u ⬝ᵥ M *ᵥ u| ≤ T ^ 2 * ∑ i, ∑ j, |M i j| := by
  have h1 : u ⬝ᵥ M *ᵥ u = ∑ i, ∑ j, u i * M i j * u j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have hi := abs_coord_le_of_norm hu i
  have hj := abs_coord_le_of_norm hu j
  have hm := abs_nonneg (M i j)
  calc |u i| * |M i j| * |u j| ≤ T * |M i j| * T := by gcongr
    _ = T ^ 2 * |M i j| := by ring

/-- **Recentring `UnifQuadApproxOn`** (see the module docstring). -/
theorem UnifQuadApproxOn.recenter {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {Z Z' : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ Γ' : ℕ → Matrix (Fin q) (Fin q) ℝ} {H₁ : Set N} (h : UnifQuadApproxOn P G Z' Γ' H₁)
    (hZ : ConvP P (fun n ω => ‖Z' n ω - Z n ω‖))
    (hΓ : ∀ i j, Tendsto (fun n => Γ' n i j - Γ n i j) atTop (𝓝 0)) : UnifQuadApproxOn P G Z Γ H₁ := by
  intro T ε hε
  set T' := max T 0
  have hT' : 0 ≤ T' := le_max_right _ _
  set K := (q : ℝ) * T' + 1
  have hK : 0 < K := by positivity
  have hS : Tendsto (fun n => ∑ i, ∑ j, |Γ' n i j - Γ n i j|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun j _ => (hΓ i j).abs
    simpa using this
  have hSev : ∀ᶠ n in atTop, T' ^ 2 * ∑ i, ∑ j, |Γ' n i j - Γ n i j| < ε / 2 := by
    have := hS.const_mul (T' ^ 2)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hsum := (h T (ε / 4) (by positivity)).add (hZ (ε / (4 * K)) (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hSev] with n hn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  obtain ⟨u, hu, η, hη, hge⟩ := hω
  have hu' : ‖u‖ ≤ T' := hu.trans (le_max_left _ _)
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hno
  obtain ⟨h1, h2⟩ := hno
  have h1' := h1 u hu η hη
  have h2' : ‖Z' n ω - Z n ω‖ < ε / (4 * K) := by
    have := h2; rwa [abs_of_nonneg (norm_nonneg _)] at this
  have e : quadCrit (Γ n) (Z n ω) u = quadCrit (Γ' n) (Z' n ω) u - u ⬝ᵥ (Z' n ω - Z n ω) +
      (1 / 2) * (u ⬝ᵥ (Γ' n - Γ n) *ᵥ u) := by
    simp only [quadCrit, sub_mulVec, dotProduct_sub]; ring
  have hd := abs_dotProduct_le_of_norm (v := Z' n ω - Z n ω) hu'
  have hq := abs_quad_le_of_norm hT' hu' (Γ' n - Γ n)
  simp only [Matrix.sub_apply] at hq
  have hd' : |u ⬝ᵥ (Z' n ω - Z n ω)| < ε / 4 := by
    calc |u ⬝ᵥ (Z' n ω - Z n ω)| ≤ q * T' * ‖Z' n ω - Z n ω‖ := hd
      _ ≤ K * ‖Z' n ω - Z n ω‖ := by gcongr; linarith
      _ < K * (ε / (4 * K)) := by gcongr
      _ = ε / 4 := by field_simp
  rw [e] at hge
  have := abs_sub_abs_le_abs_sub (G n u η ω - quadCrit (Γ' n) (Z' n ω) u) 0
  have key : |G n u η ω - (quadCrit (Γ' n) (Z' n ω) u - u ⬝ᵥ (Z' n ω - Z n ω) +
      1 / 2 * (u ⬝ᵥ (Γ' n - Γ n) *ᵥ u))| ≤ |G n u η ω - quadCrit (Γ' n) (Z' n ω) u| +
      |u ⬝ᵥ (Z' n ω - Z n ω)| + 1 / 2 * |u ⬝ᵥ (Γ' n - Γ n) *ᵥ u| := by
    have e2 : G n u η ω - (quadCrit (Γ' n) (Z' n ω) u - u ⬝ᵥ (Z' n ω - Z n ω) +
        1 / 2 * (u ⬝ᵥ (Γ' n - Γ n) *ᵥ u)) = (G n u η ω - quadCrit (Γ' n) (Z' n ω) u) +
        u ⬝ᵥ (Z' n ω - Z n ω) - 1 / 2 * (u ⬝ᵥ (Γ' n - Γ n) *ᵥ u) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_add_le (G n u η ω - quadCrit (Γ' n) (Z' n ω) u) (u ⬝ᵥ (Z' n ω - Z n ω))]
  linarith

end AsymptoticStats
