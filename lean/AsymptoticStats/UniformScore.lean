import AsymptoticStats.UniformLAN

/-!
# Uniform score expansion on cubes and the one-step estimator

Vector-valued companion of `AsymptoticStats.UniformLAN` (MLE-jets paper, `thm:lk-main`(b) of `source/tool_lik.tex`,
proof in `sec:lk-proofab`). Vectors live in `Fin q → ℝ` with the sup norm, as in `AsymptoticStats.ArgmaxQuadratic`.

**Uniform score expansion.** A random score `sₙ(u)(ω) ∈ ℝ^q` satisfies `UnifScoreApprox P s Z Γ` if
`sup_{‖u‖≤T} ‖sₙ(u) - (Zₙ - Γₙu)‖ = o_P(1)` for every `T` (event form, outer probability). It follows from bounds on
the mixed partials of each coordinate of the remainder `rₙ(u) = sₙ(u) - Zₙ + Γₙu` (`unifScoreApprox_of_cube`, the
coordinatewise version of `unifQuadApprox_of_cube`), and for `Pₙ = N(0,I)` from the centred-quadratic-form structure of
these mixed partials (`unifScoreApprox_of_cube_gaussian`).

**One-step estimator.** If `ũₙ = O_P(1)`, `Zₙ = O_P(1)`, the score expansion holds, the `Γₙ` are eventually uniformly
coercive (`c (x ⬝ᵥ x) ≤ xᵀΓₙx`) and an information estimate `Îₙ` satisfies `Îₙ - Γₙ = o_P(1)` entrywise, then
`Tₙ = ũₙ + Îₙ⁻¹ sₙ(ũₙ) = Γₙ⁻¹Zₙ + o_P(1)` (`oneStep_expansion`). The proof is the exact identity
`ũ + Î⁻¹s - Γ⁻¹z = Î⁻¹((Î - Γ)(ũ - Γ⁻¹z) + (s - z + Γũ))` (`oneStep_sub_eq`) and the `o_P`/`O_P` calculus on the event
where `Î` is entrywise close to `Γ`, hence coercive and invertible. No symmetry of `Γₙ` or `Îₙ` is needed. Variants:
`oneStep_expansion_of_eq` (an estimator equal to the one-step formula outside events of probability `→ 0`, e.g. the
guarded estimator "`ũ` if `ũ ∉ 𝒰ₙ` or `Î` singular"), with `tendsto_measure_not_mem_of_bddP` and
`tendsto_measure_det_eq_zero` controlling the guards.

## Main results

* `norm_mulVec_le_entrySum`, `abs_dotProduct_mulVec_le`, `coercive_of_entry_close`, `oneStep_sub_eq` (deterministic).
* `ConvP.of_le_off`: domination outside events of probability `→ 0`.
* `UnifScoreApprox`, `UnifScoreApprox.convP_apply` (plugging in an `O_P(1)` point).
* `unifScoreApprox_of_cube`, `lintegral_enorm_half_quadForm_add_le`, `unifScoreApprox_of_cube_gaussian`.
* `tendsto_measure_exists_entry`, `convP_entrySum`.
* `oneStep_expansion`, `oneStep_expansion_of_eq`, `tendsto_measure_not_mem_of_bddP`, `tendsto_measure_det_eq_zero`;
  `convP_apply_of_unif` (a deterministic uniform limit evaluated at an `O_P(1)` point).
* `bddP_gScore`: the whitened Gaussian score is `O_P(1)` under `N(0,I)` when the diagonal of `gInfo` is bounded.
-/

open MeasureTheory Set Filter Function Matrix
open scoped ENNReal Topology

namespace AsymptoticStats

variable {q : ℕ}

/-! ### Deterministic algebra -/

section Algebra

/-- The entrywise `ℓ¹` mass `∑ᵢⱼ |Aᵢⱼ|` of a matrix. -/
noncomputable def entrySum (A : Matrix (Fin q) (Fin q) ℝ) : ℝ := ∑ i, ∑ j, |A i j|

/-- `entrySum` is nonnegative. -/
lemma entrySum_nonneg (A : Matrix (Fin q) (Fin q) ℝ) : 0 ≤ entrySum A := by
  unfold entrySum; positivity

/-- `‖A w‖ ≤ (∑ᵢⱼ |Aᵢⱼ|) ‖w‖` (sup norms). -/
lemma norm_mulVec_le_entrySum (A : Matrix (Fin q) (Fin q) ℝ) (w : Fin q → ℝ) :
    ‖A *ᵥ w‖ ≤ entrySum A * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (entrySum_nonneg A) (norm_nonneg w))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have hw : ∀ j, |w j| ≤ ‖w‖ := fun j => by simpa [Real.norm_eq_abs] using norm_le_pi_norm w j
  calc |(A *ᵥ w) i| = |∑ j, A i j * w j| := by simp [mulVec, dotProduct]
    _ ≤ ∑ j, |A i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * ‖w‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖w‖ := by rw [Finset.sum_mul]
    _ ≤ entrySum A * ‖w‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)

/-- If every entry of `A` is at most `δ ≥ 0` in absolute value, then `|xᵀAx| ≤ δ q (x ⬝ᵥ x)`. -/
lemma abs_dotProduct_mulVec_le {A : Matrix (Fin q) (Fin q) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ δ) (x : Fin q → ℝ) : |x ⬝ᵥ A *ᵥ x| ≤ δ * q * (x ⬝ᵥ x) := by
  have e : x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, x i * A i j * x j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [e]
  calc |∑ i, ∑ j, x i * A i j * x j| ≤ ∑ i, ∑ j, |x i * A i j * x j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, δ * ((x i ^ 2 + x j ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have h2 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        calc |x i| * |A i j| * |x j| = |A i j| * (|x i| * |x j|) := by ring
          _ ≤ δ * ((x i ^ 2 + x j ^ 2) / 2) := mul_le_mul (hA i j) h2 (by positivity) hδ
    _ = δ * q * (x ⬝ᵥ x) := by
        simp only [dotProduct, ← Finset.mul_sum, add_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
        simp only [pow_two]
        ring

/-- **Coercivity is stable under entrywise perturbation**: if `c (x ⬝ᵥ x) ≤ xᵀΓx` and `|Aᵢⱼ - Γᵢⱼ| ≤ δ`, `δ ≥ 0`,
then `(c - δq)(x ⬝ᵥ x) ≤ xᵀAx`. -/
lemma coercive_of_entry_close {Γ A : Matrix (Fin q) (Fin q) ℝ} {c δ : ℝ} (hδ : 0 ≤ δ)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) (hA : ∀ i j, |A i j - Γ i j| ≤ δ) (x : Fin q → ℝ) :
    (c - δ * q) * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have h1 := abs_dotProduct_mulVec_le (A := A - Γ) hδ (fun i j => by simpa using hA i j) x
  have e : x ⬝ᵥ A *ᵥ x = x ⬝ᵥ Γ *ᵥ x + x ⬝ᵥ (A - Γ) *ᵥ x := by
    rw [sub_mulVec, dotProduct_sub]; ring
  rw [e]
  have := neg_abs_le (x ⬝ᵥ (A - Γ) *ᵥ x)
  nlinarith [hcoer x]

/-- **One-step identity**: for invertible `I` and `Γ`,
`u + I⁻¹s - Γ⁻¹z = I⁻¹((I - Γ)(u - Γ⁻¹z) + (s - (z - Γu)))`. -/
lemma oneStep_sub_eq {I Γ : Matrix (Fin q) (Fin q) ℝ} (hI : IsUnit I.det) (hΓ : IsUnit Γ.det)
    (u s z : Fin q → ℝ) :
    u + I⁻¹ *ᵥ s - Γ⁻¹ *ᵥ z = I⁻¹ *ᵥ ((I - Γ) *ᵥ (u - Γ⁻¹ *ᵥ z) + (s - (z - Γ *ᵥ u))) := by
  have h1 : Γ *ᵥ (Γ⁻¹ *ᵥ z) = z := by rw [mulVec_mulVec, mul_nonsing_inv _ hΓ, one_mulVec]
  have h2 : ∀ w, I⁻¹ *ᵥ (I *ᵥ w) = w := fun w => by rw [mulVec_mulVec, nonsing_inv_mul _ hI, one_mulVec]
  have e : (I - Γ) *ᵥ (u - Γ⁻¹ *ᵥ z) + (s - (z - Γ *ᵥ u)) = I *ᵥ (u - Γ⁻¹ *ᵥ z) + s := by
    rw [sub_mulVec, mulVec_sub, mulVec_sub, h1]; abel
  rw [e, mulVec_add, h2]; abel

end Algebra

/-! ### Probability -/

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

/-- **Domination outside small events**: if `Yₙ = o_P(1)`, `Pₙ(Bₙ) → 0` and eventually `|Xₙ| ≤ |Yₙ|` outside `Bₙ`,
then `Xₙ = o_P(1)`. -/
theorem ConvP.of_le_off {X Y : ∀ n, Ω n → ℝ} {B : ∀ n, Set (Ω n)} (hY : ConvP P Y)
    (hB : Tendsto (fun n => P n (B n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ω ∉ B n, |X n ω| ≤ |Y n ω|) : ConvP P X := by
  intro ε hε
  have hs := hB.add (hY ε hε)
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => zero_le) (h.mono fun n hn => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hb : ω ∈ B n
  · exact Or.inl hb
  · exact Or.inr ((show ε ≤ |X n ω| from hω).trans (hn ω hb))

/-- **Uniform score expansion on balls**: `sup_{‖u‖≤T} ‖sₙ(u) - (Zₙ - Γₙu)‖ = o_P(1)` for every `T`, in event form
`Pₙ(∃ u, ‖u‖ ≤ T ∧ ε ≤ ‖sₙ(u) - (Zₙ - Γₙu)‖) → 0` (outer probability, sup norms). -/
def UnifScoreApprox (P : ∀ n, Measure (Ω n)) (s : ∀ n, (Fin q → ℝ) → Ω n → (Fin q → ℝ))
    (Z : ∀ n, Ω n → (Fin q → ℝ)) (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧
    ε ≤ ‖s n u ω - (Z n ω - Γ n *ᵥ u)‖}) atTop (𝓝 0)

/-- **Plugging an `O_P(1)` point into the uniform score expansion**: if `ũₙ = O_P(1)` then
`sₙ(ũₙ) - (Zₙ - Γₙũₙ) = o_P(1)`. -/
theorem UnifScoreApprox.convP_apply {s : ∀ n, (Fin q → ℝ) → Ω n → (Fin q → ℝ)} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : UnifScoreApprox P s Z Γ) {u : ∀ n, Ω n → Fin q → ℝ}
    (hu : BddP P (fun n ω => ‖u n ω‖)) :
    ConvP P (fun n ω => ‖s n (u n ω) ω - (Z n ω - Γ n *ᵥ u n ω)‖) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨T, hT⟩ := hu (δ / 2) hδ2
  have h2 := ENNReal.tendsto_nhds_zero.1 (hs T ε hε) (δ / 2) hδ2
  filter_upwards [hT, h2] with n h1 h2
  calc P n {ω | ε ≤ |‖s n (u n ω) ω - (Z n ω - Γ n *ᵥ u n ω)‖|}
      ≤ P n ({ω | T < |‖u n ω‖|} ∪ {ω | ∃ v : Fin q → ℝ, ‖v‖ ≤ T ∧
          ε ≤ ‖s n v ω - (Z n ω - Γ n *ᵥ v)‖}) := by
        refine measure_mono fun ω hω => ?_
        by_cases hT : T < |‖u n ω‖|
        · exact Or.inl hT
        · refine Or.inr ⟨u n ω, ?_, ?_⟩
          · rw [abs_norm] at hT; exact not_lt.1 hT
          · simpa using (show ε ≤ |‖s n (u n ω) ω - (Z n ω - Γ n *ᵥ u n ω)‖| from hω)
    _ ≤ P n {ω | T < |‖u n ω‖|} + P n {ω | ∃ v : Fin q → ℝ, ‖v‖ ≤ T ∧
          ε ≤ ‖s n v ω - (Z n ω - Γ n *ᵥ v)‖} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
    _ = δ := ENNReal.add_halves δ

/-- A vector of sup norm at least `ε > 0` has a coordinate of absolute value at least `ε`. -/
lemma exists_le_abs_of_le_norm {w : Fin q → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ε ≤ ‖w‖) : ∃ a, ε ≤ |w a| := by
  by_contra hne
  push Not at hne
  exact absurd h (not_le.2 ((pi_norm_lt_iff hε).2 fun a => by simpa [Real.norm_eq_abs] using hne a))

/-! ### Uniform score expansion on cubes -/

section Cube

/-- **Uniform score expansion on cubes** (coordinatewise `unifQuadApprox_of_cube`). For each coordinate `a`, let
`Fₙ,ₐ S ω` be jointly measurable mixed partials (`HasMixedPartials`) of the `a`-th coordinate of the remainder,
`Fₙ,ₐ ∅ ω u = sₙ(u)(ω)ₐ - (Zₙ(ω)ₐ - (Γₙu)ₐ)`. If `∑_S ∫_{[-T,T]^S} E|∂_S rₙ,ₐ(u_S,0)| du_S → 0` for every `a` and `T`,
then `UnifScoreApprox P s Z Γ`. -/
theorem unifScoreApprox_of_cube [∀ n, SFinite (P n)] {s : ∀ n, (Fin q → ℝ) → Ω n → (Fin q → ℝ)}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {F : ∀ n, Fin q → Finset (Fin q) → Ω n → (Fin q → ℝ) → ℝ}
    (hrem : ∀ n a ω u, F n a ∅ ω u = s n u ω a - (Z n ω a - (Γ n *ᵥ u) a))
    (hF : ∀ n a ω, HasMixedPartials fun S => F n a S ω) (hmeas : ∀ n a S, Measurable (uncurry (F n a S)))
    (hlim : ∀ a (T : ℝ), Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖F n a S ω v‖ₑ ∂P n) ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    UnifScoreApprox P s Z Γ := by
  intro T ε hε
  have hsum : Tendsto (fun n => ∑ a, P n {ω | ∃ u ∈ Set.univ.pi fun _ : Fin q => Icc (-T) T,
      ε ≤ |F n a ∅ ω u|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin q))
      fun a _ => tendsto_measure_exists_cube (fun n ω => hF n a ω) (fun n S => hmeas n a S) (hlim a T) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
  obtain ⟨u, hu, hεu⟩ := hω
  obtain ⟨a, ha⟩ := exists_le_abs_of_le_norm hε hεu
  refine Set.mem_iUnion.2 ⟨a, u, mem_cube_of_norm_le hu, ?_⟩
  rw [hrem]
  simpa [Pi.sub_apply] using ha

/-- **First absolute moment of a centred Gaussian quadratic form plus a constant**: under `N(0,I)`, for `M`
symmetric, `E|½(zᵀMz - tr M) + c| ≤ √(2 tr(M²)) + |c|`. -/
lemma lintegral_enorm_half_quadForm_add_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : Mᵀ = M) (c : ℝ) :
    ∫⁻ z, ‖(1 / 2) * (GaussianLean.quadForm M z - M.trace) + c‖ₑ ∂ProbabilityTheory.multivariateGaussian 0 1 ≤
      ENNReal.ofReal (Real.sqrt (2 * (M * M).trace)) + ‖c‖ₑ := by
  have hq := lintegral_enorm_quadForm_sub_le 1 M Matrix.PosSemidef.one hM
  simp only [Matrix.mul_one] at hq
  calc ∫⁻ z, ‖(1 / 2) * (GaussianLean.quadForm M z - M.trace) + c‖ₑ
        ∂ProbabilityTheory.multivariateGaussian 0 1
      ≤ ∫⁻ z, (‖GaussianLean.quadForm M z - M.trace‖ₑ + ‖c‖ₑ)
          ∂ProbabilityTheory.multivariateGaussian 0 1 := by
        refine lintegral_mono fun z => ?_
        refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [eNorm_mul]
        refine mul_le_of_le_one_left' ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (by norm_num [abs_of_pos])
    _ = ∫⁻ z, ‖GaussianLean.quadForm M z - M.trace‖ₑ ∂ProbabilityTheory.multivariateGaussian 0 1 + ‖c‖ₑ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add hq le_rfl

/-- **Gaussian specialization of the uniform score expansion on cubes.** Under `Pₙ = N(0,I)` on `ℝ^{mₙ}`, suppose every
mixed partial of every coordinate of the score remainder is a centred quadratic form plus a deterministic term,
`∂_S rₙ,ₐ(u)(z) = ½(zᵀMₙ,ₐ,S(u)z - tr Mₙ,ₐ,S(u)) + cₙ,ₐ,S(u)` with `Mₙ,ₐ,S(u)` symmetric. If
`∑_S ∫_{[-T,T]^S} (√(2 tr(Mₙ,ₐ,S²)) + |cₙ,ₐ,S|)(u_S,0) du_S → 0` for every `a` and `T`, then `UnifScoreApprox`. -/
theorem unifScoreApprox_of_cube_gaussian {m : ℕ → ℕ}
    {s : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)}
    {Z : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {F : ∀ n, Fin q → Finset (Fin q) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) → ℝ}
    (hrem : ∀ n a ω u, F n a ∅ ω u = s n u ω a - (Z n ω a - (Γ n *ᵥ u) a))
    (hF : ∀ n a ω, HasMixedPartials fun S => F n a S ω) (hmeas : ∀ n a S, Measurable (uncurry (F n a S)))
    {M : ∀ n, Fin q → Finset (Fin q) → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {c : ℕ → Fin q → Finset (Fin q) → (Fin q → ℝ) → ℝ} (hM : ∀ n a S v, (M n a S v)ᵀ = M n a S v)
    (hFeq : ∀ n a S z v, F n a S z v =
      (1 / 2) * (GaussianLean.quadForm (M n a S v) z - (M n a S v).trace) + c n a S v)
    (hlim : ∀ a (T : ℝ), Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ENNReal.ofReal (Real.sqrt (2 * (M n a S v * M n a S v).trace)) + ‖c n a S v‖ₑ)
        ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    UnifScoreApprox (fun _ => ProbabilityTheory.multivariateGaussian 0 1) s Z Γ := by
  refine unifScoreApprox_of_cube hrem hF hmeas fun a T => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim a T) (fun _ => zero_le)
    fun n => Finset.sum_le_sum fun S _ => lmarginal_mono (fun v => ?_) 0
  simp_rw [hFeq n a S _ v]
  exact lintegral_enorm_half_quadForm_add_le _ (hM n a S v) _

end Cube

/-! ### The one-step estimator -/

section OneStep

/-- If the entries of `Aₙ` are `o_P(1)`, then `Pₙ(∃ i j, δ ≤ |Aₙ,ᵢⱼ|) → 0` for every `δ > 0`. -/
theorem tendsto_measure_exists_entry {A : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ}
    (hA : ∀ i j, ConvP P (fun n ω => A n ω i j)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => P n {ω | ∃ i j, δ ≤ |A n ω i j|}) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ i, ∑ j, P n {ω | δ ≤ |A n ω i j|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin q))
      fun i _ => tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun j _ => hA i j δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  calc P n {ω | ∃ i j, δ ≤ |A n ω i j|} = P n (⋃ i, ⋃ j, {ω | δ ≤ |A n ω i j|}) := by
        congr 1; ext ω; simp
    _ ≤ ∑ i, P n (⋃ j, {ω | δ ≤ |A n ω i j|}) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, ∑ j, P n {ω | δ ≤ |A n ω i j|} :=
        Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _

/-- If the entries of `Aₙ` are `o_P(1)`, so is `entrySum Aₙ`. -/
theorem convP_entrySum {A : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ} (hA : ∀ i j, ConvP P (fun n ω => A n ω i j)) :
    ConvP P (fun n ω => entrySum (A n ω)) :=
  ConvP.sum Finset.univ (Z := fun i n ω => ∑ j, |A n ω i j|) fun i _ =>
    ConvP.sum Finset.univ (Z := fun j n ω => |A n ω i j|) fun j _ => (hA i j).abs

/-- **One-step estimator theorem** (`thm:lk-main`(b), one-step part, deterministic + `o_P` algebra). Let `Γₙ` be
eventually uniformly coercive (`c (x ⬝ᵥ x) ≤ xᵀΓₙx`, `c > 0`; e.g. eigenvalues in `[c,C]`), `Zₙ = O_P(1)`, the score
expansion `sₙ(u) = Zₙ - Γₙu + rₙ(u)` with `sup_{‖u‖≤T}‖rₙ(u)‖ = o_P(1)` (`UnifScoreApprox`), a pilot `ũₙ = O_P(1)` and
an information estimate with `Îₙ - Γₙ = o_P(1)` entrywise. Then
`ũₙ + Îₙ⁻¹ sₙ(ũₙ) = Γₙ⁻¹Zₙ + o_P(1)` (sup norm; `⁻¹` is Mathlib's total matrix inverse, and `Îₙ` is invertible with
probability `→ 1`). -/
theorem oneStep_expansion {s : ∀ n, (Fin q → ℝ) → Ω n → (Fin q → ℝ)} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ}
    {ut : ∀ n, Ω n → Fin q → ℝ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hs : UnifScoreApprox P s Z Γ) (hZ : BddP P (fun n ω => ‖Z n ω‖)) (hut : BddP P (fun n ω => ‖ut n ω‖))
    (hI : ∀ i j, ConvP P (fun n ω => Ihat n ω i j - Γ n i j)) :
    ConvP P (fun n ω => ‖ut n ω + (Ihat n ω)⁻¹ *ᵥ s n (ut n ω) ω - (Γ n)⁻¹ *ᵥ Z n ω‖) := by
  set δ : ℝ := c / (2 * (q + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδq : δ * q ≤ c / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hI' : ∀ i j, ConvP P (fun n ω => (Ihat n ω - Γ n) i j) := fun i j => by
    simpa only [Matrix.sub_apply] using hI i j
  -- the dominating `o_P(1)` sequence
  set Y : ∀ n, Ω n → ℝ := fun n ω => q / (c / 2) * (entrySum (Ihat n ω - Γ n) *
    (‖ut n ω‖ + q / c * ‖Z n ω‖) + ‖s n (ut n ω) ω - (Z n ω - Γ n *ᵥ ut n ω)‖) with hYdef
  have hY : ConvP P Y := by
    have hB : BddP P (fun n ω => ‖ut n ω‖ + q / c * ‖Z n ω‖) :=
      hut.add ((BddP.const (P := P) (c := fun _ => (q : ℝ) / c) (q / c)
        fun _ => le_of_eq (abs_of_nonneg (by positivity))).mul hZ)
    exact (((convP_entrySum hI').mul_bddP hB).add (hs.convP_apply hut)).const_mul _
  refine ConvP.of_le_off hY (tendsto_measure_exists_entry hI' hδ) (hcoer.mono fun n hn ω hω => ?_)
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hω
  have hclose : ∀ i j, |Ihat n ω i j - Γ n i j| ≤ δ := fun i j => by
    simpa only [Matrix.sub_apply] using (hω i j).le
  have hcoerI : ∀ x, c / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ihat n ω *ᵥ x := fun x => by
    have h1 := coercive_of_entry_close hδ.le hn hclose x
    have h2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    nlinarith
  have hIu := isUnit_det_of_coercive (half_pos hc) hcoerI
  have hΓu := isUnit_det_of_coercive hc hn
  rw [oneStep_sub_eq hIu hΓu, abs_norm]
  have hYn : 0 ≤ Y n ω := mul_nonneg (by positivity) (add_nonneg (mul_nonneg (entrySum_nonneg _)
    (by positivity)) (norm_nonneg _))
  rw [abs_of_nonneg hYn]
  refine (norm_inv_mulVec_le_of_coercive (half_pos hc) hcoerI _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_mulVec_le_entrySum _ _).trans (mul_le_mul_of_nonneg_left ?_ (entrySum_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_inv_mulVec_le_of_coercive hc hn _))

/-- **One-step estimator, guarded version**: an estimator `Tₙ` equal to the one-step formula `ũₙ + Îₙ⁻¹sₙ(ũₙ)` outside
events of probability `→ 0` also satisfies `Tₙ = Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem oneStep_expansion_of_eq {s : ∀ n, (Fin q → ℝ) → Ω n → (Fin q → ℝ)} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ}
    {ut T : ∀ n, Ω n → Fin q → ℝ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hs : UnifScoreApprox P s Z Γ) (hZ : BddP P (fun n ω => ‖Z n ω‖)) (hut : BddP P (fun n ω => ‖ut n ω‖))
    (hI : ∀ i j, ConvP P (fun n ω => Ihat n ω i j - Γ n i j))
    (hT : Tendsto (fun n => P n {ω | T n ω ≠ ut n ω + (Ihat n ω)⁻¹ *ᵥ s n (ut n ω) ω}) atTop (𝓝 0)) :
    ConvP P (fun n ω => ‖T n ω - (Γ n)⁻¹ *ᵥ Z n ω‖) := by
  refine (oneStep_expansion hc hcoer hs hZ hut hI).of_le_off hT (Eventually.of_forall fun n ω hω => ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hω
  rw [hω]

/-- **The guard `ũₙ ∉ 𝒰ₙ` is negligible**: if `ũₙ = O_P(1)` and every ball is eventually contained in `𝒰ₙ`, then
`Pₙ(ũₙ ∉ 𝒰ₙ) → 0`. -/
theorem tendsto_measure_not_mem_of_bddP {E : Type*} [Norm E] {ut : ∀ n, Ω n → E} {U : ℕ → Set E}
    (hU : ∀ R : ℝ, ∀ᶠ n in atTop, {u | ‖u‖ ≤ R} ⊆ U n) (hut : BddP P (fun n ω => ‖ut n ω‖)) :
    Tendsto (fun n => P n {ω | ut n ω ∉ U n}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨R, hR⟩ := hut δ hδ
  filter_upwards [hR, hU R] with n h1 h2
  refine (measure_mono fun ω hω => ?_).trans h1
  by_contra hle
  exact hω (h2 (show ‖ut n ω‖ ≤ R from (le_abs_self _).trans (not_lt.1 hle)))

/-- **Plugging an `O_P(1)` point into a deterministic uniform limit**: if `sup_{‖u‖≤T} |fₙ(u)| → 0` for every `T` and
`ũₙ = O_P(1)`, then `fₙ(ũₙ) = o_P(1)`. -/
theorem convP_apply_of_unif {E : Type*} [Norm E] {f : ℕ → E → ℝ}
    (hf : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u, ‖u‖ ≤ T → |f n u| ≤ ε) {u : ∀ n, Ω n → E}
    (hu : BddP P (fun n ω => ‖u n ω‖)) : ConvP P (fun n ω => f n (u n ω)) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨T, hT⟩ := hu δ hδ
  filter_upwards [hT, hf T (ε / 2) (half_pos hε)] with n h1 h2
  refine (measure_mono fun ω hω => ?_).trans h1
  by_contra hle
  have h3 := h2 (u n ω) ((le_abs_self _).trans (not_lt.1 hle))
  have h4 : ε ≤ |f n (u n ω)| := hω
  linarith

/-- **The guard "`Îₙ` singular" is negligible**: if `Γₙ` is eventually uniformly coercive and `Îₙ - Γₙ = o_P(1)`
entrywise, then `Pₙ(det Îₙ = 0) → 0`. -/
theorem tendsto_measure_det_eq_zero {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hI : ∀ i j, ConvP P (fun n ω => Ihat n ω i j - Γ n i j)) :
    Tendsto (fun n => P n {ω | (Ihat n ω).det = 0}) atTop (𝓝 0) := by
  set δ : ℝ := c / (2 * (q + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδq : δ * q ≤ c / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hI' : ∀ i j, ConvP P (fun n ω => (Ihat n ω - Γ n) i j) := fun i j => by
    simpa only [Matrix.sub_apply] using hI i j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_measure_exists_entry hI' hδ)
    (Eventually.of_forall fun _ => zero_le) (hcoer.mono fun n hn => measure_mono fun ω hω => ?_)
  by_contra hne
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hne
  have hclose : ∀ i j, |Ihat n ω i j - Γ n i j| ≤ δ := fun i j => by
    simpa only [Matrix.sub_apply] using (hne i j).le
  have hcoerI : ∀ x, c / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ihat n ω *ᵥ x := fun x => by
    have h1 := coercive_of_entry_close hδ.le hn hclose x
    have h2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    nlinarith
  exact (isUnit_det_of_coercive (half_pos hc) hcoerI).ne_zero hω

end OneStep

/-! ### Tightness of the whitened Gaussian score -/

section GaussianScore

open ProbabilityTheory

/-- **Tightness of the whitened Gaussian score**: if `gInfo D n a a ≤ C` for all `a`, eventually, then
`‖gScore D n‖ = O_P(1)` under `N(0,I)` (Chebyshev: `E gScoreₐ² = gInfoₐₐ`). -/
theorem bddP_gScore {m : ℕ → ℕ} (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hD : ∀ n a, (D n a)ᵀ = D n a) {C : ℝ} (hC : ∀ᶠ n in atTop, ∀ a, gInfo D n a a ≤ C) :
    BddP (fun _ => multivariateGaussian 0 1) (fun n z => ‖gScore D n z‖) := by
  refine bddP_norm_iff.2 fun a => ?_
  have hint : ∀ n, Integrable (fun z => gScore D n z a ^ 2) (multivariateGaussian 0 1) := by
    intro n
    have h := MemLp.const_mul ((memLp_quadForm 1 (D n a) PosSemidef.one (hD n a)).sub
      (memLp_const (D n a).trace)) (1 / 2 : ℝ)
    refine h.integrable_sq.congr (ae_of_all _ fun z => ?_)
    simp only [gScore, Pi.sub_apply]
    ring
  refine BddP.of_integral_sq_le
    (fun n => ((continuous_apply a).comp (continuous_gScore D n)).measurable.aemeasurable) hint C ?_
  filter_upwards [hC] with n hn
  simp only [pow_two]
  rw [integral_gScore_mul D hD n a a]
  exact hn a

end GaussianScore

end AsymptoticStats
