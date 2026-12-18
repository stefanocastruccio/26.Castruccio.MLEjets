import MLEJets.GaussianPartC5
import AsymptoticStats.Efficiency

/-!
# Efficiency statements for Gaussian experiments, along subsequences

Gaussian instances of the concrete efficiency statements of `AsymptoticStats.Efficiency`
(`LocalMinimaxConv`, `AttainsBound`), i.e. of the skeleton's `LamAt` / `AttainsAt`, for a whitened
Gaussian experiment `IsGaussianExper X E D`, along a strictly monotone `φ` with `Γ_{φ k}(η₀) → Γ`.

The local experiments along `φ` are (local parameter `h : EuclideanSpace ℝ (Fin q)`, `u = ofLp h`):
* base law `P k = X.P (φ k) 0 X.η₀` (`= N(0, I)`), local alternatives `Q h k = X.P (φ k) (ofLp h) X.η₀`
  (`= N(0, I + E (φ k) (ofLp h))`);
* log-likelihood ratios `Λ h k = X.L (φ k) (ofLp h) X.η₀` (`= gLogLik E (φ k) (ofLp h)`);
* central sequence `Δ k = toLp 2 ∘ X.Z (φ k) X.η₀` (`= toLp 2 ∘ gScore D (φ k)`).

## Choices

* **Positive definiteness of `I + E`.** The results of `AsymptoticStats.Efficiency` need `Q h n ≪ P n` and
  `dQ/dP = exp Λ` for *every* `n`. (H1) only gives `‖E n u‖ → 0`, hence `I + E n u ≻ 0` *eventually*; we assume it
  for all indices of the subsequence as an explicit hypothesis `hpos : ∀ k u, (1 + E (φ k) u).PosDef`. It holds in
  every genuine Gaussian model (`I + E n u` is the whitened covariance `Σ₀^{-1/2} Σ_u Σ₀^{-1/2}`). Restricting to a
  tail of `φ` does not remove it: `LocalMinimaxConv` quantifies over all `h ∈ ℝ^q` at once, and (H1) gives no index
  after which `I + E n u ≻ 0` for *all* `u` (only uniformly on bounded sets).
* **Probability measures.** `LocalMinimaxConv`/`AttainsBound` take instance arguments
  `IsProbabilityMeasure`; we take `[∀ n u, IsProbabilityMeasure (X.P n u X.η₀)]` as an instance argument. It follows
  from the Gaussian structure (`IsGaussianExper.isProbabilityMeasure`; use `haveI := hX.isProbabilityMeasure`).
* (H1)–(H3), `‖D n a‖ → 0` are in the form of `MLEJets.GaussianPartA` (`IsGaussianExper.lanAt`, `scoreCLT`).

## Main results

Translation layer (hypotheses of `localMinimaxConv` / `attainsBound_of_isEfficientExpansion`):
* `IsGaussianExper.isProbabilityMeasure`: the laws at `η₀` are probability measures;
* `IsGaussianExper.absolutelyContinuous` (`hQP`): `X.P n u X.η₀ ≪ X.P n 0 X.η₀` if `I + E n u ≻ 0`;
* `IsGaussianExper.rnDeriv_eq_exp` (`hΛ`): `(dP_u/dP_0).toReal = exp (X.L n u X.η₀)` a.e.;
* `IsGaussianExper.convP_lan_comp` (`hLAN`): LAN along `φ` with the limit `Γ`, in the inner-product form
  `Λ_k(h) - (⟪h, Δ_k⟫ - hᵀΓh/2) = o_P(1)`;
* `IsGaussianExper.tendstoInDistribution_score_comp` (`hΔ`): `Δ_k ⇒ N(0, Γ)` under `P k`.

Efficiency:
* `localMinimaxConv_of_gaussian`: concrete `a_lam` for Gaussian experiments:
  `LocalMinimaxConv (P along φ) (Q along φ) (Δ along φ) Γ`;
* `isEfficientExpansion_of_convP`, `isEfficientExpansion_of_expandsUnder`: the skeleton's `ExpandsUnder X T X.η₀ X.η₀` (with `Γₙ⁻¹` at each `n`, sup
  norm) gives `IsEfficientExpansion` along `φ` (with the limit `Γ⁻¹`, Euclidean norm);
* `attainsBound_of_gaussian_of_convP`, `attainsBound_of_gaussian`: concrete `attains` for Gaussian experiments: an estimator with
  `ExpandsUnder X T X.η₀ X.η₀` attains the bound along `φ`;
* `c5_attains_of_gaussian`: concrete `c5` for Gaussian experiments: with the hypotheses of `likThm_c5_of_gaussian`
  at `ηs`, `HypC X R ηs`, `HypC X R X.η₀`, an expansion under `ηs` transfers to `η₀` and attains the bound along
  every `φ` with `Γ_{φ k} → Γ ≻ 0`.

Skeleton form: `lamAt_of_gaussian` (`LamAt X X.η₀`), `attainsAt_of_gaussian` (`AttainsAt X T X.η₀` from an expansion
`Tₙ = Gₙ⁻¹Zₙ + o_P(1)` with `Gₙ - Γₙ(η₀) → 0`).

Auxiliary: `convP_comp_strictMono`, `norm_toLp_le_sqrt_card_mul`, `tendsto_inv_of_tendsto`.
-/

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace GaussianLean.Skeleton.LK

/-! ### Auxiliary lemmas -/

section Aux

variable {q : ℕ}

/-- `o_P(1)` is preserved by passing to a subsequence. -/
lemma convP_comp_strictMono {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {Y : ∀ n, Ω n → ℝ} (hY : AsymptoticStats.ConvP P Y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    AsymptoticStats.ConvP (fun k => P (φ k)) (fun k => Y (φ k)) :=
  fun ε hε => (hY ε hε).comp hφ.tendsto_atTop

/-- Euclidean norm versus sup norm: `‖toLp 2 x‖ ≤ √q ‖x‖`. -/
lemma norm_toLp_le_sqrt_card_mul (x : Fin q → ℝ) :
    ‖(toLp 2 x : EuclideanSpace ℝ (Fin q))‖ ≤ Real.sqrt q * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(toLp 2 x : EuclideanSpace ℝ (Fin q)) i‖ ^ 2 ≤ ∑ _i : Fin q, ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ = q * ‖x‖ ^ 2 := by simp

/-- Matrix inversion is continuous at an invertible real matrix: `Γₙ → Γ`, `det Γ ≠ 0` ⇒ `Γₙ⁻¹ → Γ⁻¹`. -/
lemma tendsto_inv_of_tendsto {ι : Type*} {l : Filter ι} {Γs : ι → Matrix (Fin q) (Fin q) ℝ}
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto Γs l (𝓝 Γ)) (hdet : Γ.det ≠ 0) :
    Tendsto (fun i => (Γs i)⁻¹) l (𝓝 Γ⁻¹) := by
  have h : ContinuousAt Ring.inverse Γ.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv Γ h).tendsto.comp hΓ

end Aux

/-! ### Translation layer -/

section Translation

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

namespace IsGaussianExper

/-- The laws of a Gaussian experiment at `η₀` are probability measures. -/
lemma isProbabilityMeasure (hX : IsGaussianExper X E D) (n : ℕ) (u : Fin q → ℝ) :
    IsProbabilityMeasure (X.P n u X.η₀) := by
  rw [hX.P_eq]; infer_instance

/-- `hQP`: if `I + E n u ≻ 0`, then `P_{u,η₀} = N(0, I + E n u) ≪ N(0, I) = P_{0,η₀}`. -/
lemma absolutelyContinuous (hX : IsGaussianExper X E D) {n : ℕ} {u : Fin q → ℝ} (hpos : (1 + E n u).PosDef) :
    X.P n u X.η₀ ≪ X.P n 0 X.η₀ := by
  rw [hX.P_eq, hX.P_eq, hX.E_zero, add_zero,
    Density.multivariateGaussian_eq_withDensity_ratio PosDef.one hpos]
  exact withDensity_absolutelyContinuous _ _

/-- `hΛ`: if `I + E n u ≻ 0`, then `(dP_{u,η₀}/dP_{0,η₀}).toReal = exp (X.L n u X.η₀)` `P_{0,η₀}`-a.e.
(`rnDeriv_gLogLik`). -/
lemma rnDeriv_eq_exp (hX : IsGaussianExper X E D) {n : ℕ} {u : Fin q → ℝ} (hpos : (1 + E n u).PosDef) :
    ∀ᵐ z ∂(X.P n 0 X.η₀), ((X.P n u X.η₀).rnDeriv (X.P n 0 X.η₀) z).toReal = Real.exp (X.L n u X.η₀ z) := by
  have h := rnDeriv_gLogLik E n u hpos
  rw [hX.P_eq n 0, hX.E_zero, add_zero, hX.P_eq, hX.L_eq]
  exact h

/-- `hLAN` along a subsequence: under (H1)–(H3), if `φ` is strictly monotone and `Γ_{φ k}(η₀) → Γ`, then for every
local parameter `h`, under `P_{0,η₀}` along `φ`,
`X.L (φ k) (ofLp h) η₀ - (⟪h, toLp 2 (Z_{φ k}(η₀))⟫ - hᵀΓh/2) = o_P(1)`. (From `convP_gLogLik_sub` with the constant
`u = ofLp h`; `⟪h, toLp 2 z⟫ = ofLp h ⬝ᵥ z`, and `hᵀΓ_{φ k}h → hᵀΓh`.) -/
theorem convP_lan_comp (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun k => X.Γ (φ k) X.η₀) atTop (𝓝 Γ))
    (h : EuclideanSpace ℝ (Fin q)) :
    AsymptoticStats.ConvP (fun k => X.P (φ k) 0 X.η₀)
      (fun k z => X.L (φ k) h.ofLp X.η₀ z -
        (⟪h, (toLp 2 (X.Z (φ k) X.η₀ z) : EuclideanSpace ℝ (Fin q))⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)) := by
  have hu : ∃ T, ∀ _ : ℕ, ‖h.ofLp‖ ≤ T := ⟨‖h.ofLp‖, fun _ => le_rfl⟩
  have hL := convP_comp_strictMono
    (convP_gLogLik_sub hX.D_symm hX.E_symm hu (h1 _ hu) (h2 _ hu) hC) hφ
  -- the deterministic correction `(hᵀΓ_{φ k}h - hᵀΓh)/2 → 0`
  have hq : Tendsto (fun k => h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2 - h.ofLp ⬝ᵥ (gInfo D (φ k) *ᵥ h.ofLp) / 2) atTop
      (𝓝 0) := by
    have hΓ' : Tendsto (fun k => gInfo D (φ k)) atTop (𝓝 Γ) := by simpa only [hX.Γ_eq] using hΓ
    have hc : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => h.ofLp ⬝ᵥ (M *ᵥ h.ofLp) / 2 := by fun_prop
    have := (hc.tendsto Γ).comp hΓ'
    simpa using (tendsto_const_nhds (x := h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)).sub this
  have hP : (fun k => X.P (φ k) 0 X.η₀) = fun _ => multivariateGaussian 0 1 := by
    funext k; rw [hX.P_eq, hX.E_zero, add_zero]
  rw [hP]
  have hsum := hL.add (AsymptoticStats.ConvP.of_tendsto (P := fun _ => multivariateGaussian 0 1) hq)
  refine hsum.of_abs_le fun k z => le_of_eq ?_
  congr 1
  rw [hX.L_eq, hX.Z_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct_comm (gScore D (φ k) z)]
  ring

/-- `hΔ` along a subsequence: under (H3) and `‖D n a‖ → 0`, if `φ` is strictly monotone and `Γ_{φ k}(η₀) → Γ`, then
`toLp 2 (Z_{φ k}(η₀)) ⇒ N(0, Γ)` under `P_{0,η₀}` (`tendstoInDistribution_gScore_comp`). -/
theorem tendstoInDistribution_score_comp [∀ n u, IsProbabilityMeasure (X.P n u X.η₀)]
    (hX : IsGaussianExper X E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun k => X.Γ (φ k) X.η₀) atTop (𝓝 Γ)) :
    TendstoInDistribution (fun k (z : EuclideanSpace ℝ (Fin (m (φ k)))) =>
        (toLp 2 (X.Z (φ k) X.η₀ z) : EuclideanSpace ℝ (Fin q))) atTop id
      (fun k => X.P (φ k) 0 X.η₀) (multivariateGaussian 0 Γ) := by
  have hΓ' : Tendsto (fun k => gInfo D (φ k)) atTop (𝓝 Γ) := by simpa only [hX.Γ_eq] using hΓ
  have h := tendstoInDistribution_gScore_comp D hX.D_symm hnorm hC hφ hΓ' (HasLaw.id)
  have hP : (fun k => X.P (φ k) 0 X.η₀) = fun k => multivariateGaussian 0 1 := by
    funext k; rw [hX.P_eq, hX.E_zero, add_zero]
  have hZ : (fun k (z : EuclideanSpace ℝ (Fin (m (φ k)))) =>
      (toLp 2 (X.Z (φ k) X.η₀ z) : EuclideanSpace ℝ (Fin q))) = fun k z => toLp 2 (gScore D (φ k) z) := by
    funext k z; rw [hX.Z_eq]
  convert h

end IsGaussianExper

end Translation

/-! ### Efficiency along subsequences -/

section Efficiency

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Concrete `a_lam` for Gaussian experiments.** Let `X` be a whitened Gaussian experiment satisfying (H1)–(H3) and
`‖D n a‖ → 0`, `φ` strictly monotone with `Γ_{φ k}(η₀) → Γ ≻ 0`, and `I + E (φ k) u ≻ 0` for all `k, u`. Then the
local minimax / convolution theorem holds along `φ` with bound `N(0, Γ⁻¹)`:
`LocalMinimaxConv (P_{0,η₀} along φ) (P_{ofLp h,η₀} along φ) (toLp 2 ∘ Z(η₀) along φ) Γ`. -/
theorem localMinimaxConv_of_gaussian [∀ n u, IsProbabilityMeasure (X.P n u X.η₀)]
    (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hpos : ∀ k u, (1 + E (φ k) u).PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun k => X.Γ (φ k) X.η₀) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef) :
    LocalMinimaxConv (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k))))
      (fun k => X.P (φ k) 0 X.η₀) (fun h k => X.P (φ k) h.ofLp X.η₀)
      (fun k z => toLp 2 (X.Z (φ k) X.η₀ z)) Γ :=
  localMinimaxConv (Λ := fun h k => X.L (φ k) h.ofLp X.η₀) hΓpd
    (fun h k => hX.absolutelyContinuous (hpos k h.ofLp))
    (fun h k => hX.rnDeriv_eq_exp (hpos k h.ofLp))
    (fun h => hX.convP_lan_comp h1 h2 hC hφ hΓ h)
    (hX.tendstoInDistribution_score_comp hC hnorm hφ hΓ)

/-- **Bridge between the two forms of an efficient expansion, general centring matrices.** If
`Tₙ = Gₙ⁻¹Zₙ(η₀) + o_P(1)` under `P_{0,η₀}` (sup norm) for matrices `Gₙ`, `φ` is strictly monotone with `G_{φ k} → Γ`,
`det Γ ≠ 0`, and `‖toLp 2 (Z_{φ k}(η₀))‖ = O_P(1)` along `φ`, then `IsEfficientExpansion` holds along `φ` with the
limit `Γ⁻¹` (Euclidean norm). -/
theorem isEfficientExpansion_of_convP {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ}
    {G : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hT : AsymptoticStats.ConvP (fun n => X.P n 0 X.η₀) (fun n z => ‖T n z - (G n)⁻¹ *ᵥ X.Z n X.η₀ z‖))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun k => G (φ k)) atTop (𝓝 Γ)) (hdet : Γ.det ≠ 0)
    (hZ : BddP (fun k => X.P (φ k) 0 X.η₀)
      (fun k z => ‖(toLp 2 (X.Z (φ k) X.η₀ z) : EuclideanSpace ℝ (Fin q))‖)) :
    IsEfficientExpansion (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k)))) (fun k => X.P (φ k) 0 X.η₀)
      (fun k z => toLp 2 (T (φ k) z)) (fun k z => toLp 2 (X.Z (φ k) X.η₀ z)) Γ := by
  have hinv : Tendsto (fun k => ‖(G (φ k))⁻¹ - Γ⁻¹‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_inv_of_tendsto hΓ hdet)
  have h1 : AsymptoticStats.ConvP (fun k => X.P (φ k) 0 X.η₀)
      (fun k z => ‖T (φ k) z - (G (φ k))⁻¹ *ᵥ X.Z (φ k) X.η₀ z‖) :=
    convP_comp_strictMono hT hφ
  have h2 := (h1.const_mul (Real.sqrt q)).add
    ((AsymptoticStats.ConvP.of_tendsto (P := fun k => X.P (φ k) 0 X.η₀) hinv).mul_bddP hZ)
  refine h2.of_abs_le fun k z => ?_
  · set A := (G (φ k))⁻¹
    set Zk := X.Z (φ k) X.η₀ z
    have e : (toLp 2 (T (φ k) z) : EuclideanSpace ℝ (Fin q)) - toLp 2 (Γ⁻¹ *ᵥ Zk) =
        toLp 2 (T (φ k) z - A *ᵥ Zk) + toLp 2 ((A - Γ⁻¹) *ᵥ Zk) := by
      rw [← WithLp.toLp_sub, ← WithLp.toLp_add, Matrix.sub_mulVec]
      congr 1
      abel
    rw [abs_norm, e]
    refine (norm_add_le _ _).trans (le_trans ?_ (le_abs_self _))
    exact add_le_add (norm_toLp_le_sqrt_card_mul _) (Matrix.l2_opNorm_mulVec _ _)

/-- **Bridge between the two forms of an efficient expansion.** If `Tₙ = Γₙ(η₀)⁻¹Zₙ(η₀) + o_P(1)` under `P_{0,η₀}`
(`ExpandsUnder X T X.η₀ X.η₀`, sup norm, `Γₙ⁻¹` at each `n`), `φ` is strictly monotone with `Γ_{φ k}(η₀) → Γ`,
`det Γ ≠ 0`, and `‖toLp 2 (Z_{φ k}(η₀))‖ = O_P(1)` along `φ`, then
`IsEfficientExpansion` holds along `φ` with the limit `Γ⁻¹` (Euclidean norm). -/
theorem isEfficientExpansion_of_expandsUnder {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ}
    (hT : ExpandsUnder X T X.η₀ X.η₀) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun k => X.Γ (φ k) X.η₀) atTop (𝓝 Γ)) (hdet : Γ.det ≠ 0)
    (hZ : BddP (fun k => X.P (φ k) 0 X.η₀)
      (fun k z => ‖(toLp 2 (X.Z (φ k) X.η₀ z) : EuclideanSpace ℝ (Fin q))‖)) :
    IsEfficientExpansion (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k)))) (fun k => X.P (φ k) 0 X.η₀)
      (fun k z => toLp 2 (T (φ k) z)) (fun k z => toLp 2 (X.Z (φ k) X.η₀ z)) Γ :=
  isEfficientExpansion_of_convP (G := fun n => X.Γ n X.η₀) hT hφ hΓ hdet hZ

/-- **Attainment for Gaussian experiments, general centring matrices.** Under the hypotheses of
`localMinimaxConv_of_gaussian`, every `P_{0,η₀}`-a.e. measurable estimator with `Tₙ = Gₙ⁻¹Zₙ(η₀) + o_P(1)` under
`P_{0,η₀}`, where `G_{φ k} → Γ`, attains the bound along `φ`. -/
theorem attainsBound_of_gaussian_of_convP [∀ n u, IsProbabilityMeasure (X.P n u X.η₀)]
    (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hpos : ∀ k u, (1 + E (φ k) u).PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun k => X.Γ (φ k) X.η₀) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef)
    {G : ℕ → Matrix (Fin q) (Fin q) ℝ} (hG : Tendsto (fun k => G (φ k)) atTop (𝓝 Γ))
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hTm : ∀ n, AEMeasurable (T n) (X.P n 0 X.η₀))
    (hT : AsymptoticStats.ConvP (fun n => X.P n 0 X.η₀) (fun n z => ‖T n z - (G n)⁻¹ *ᵥ X.Z n X.η₀ z‖)) :
    AttainsBound (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k))))
      (fun h k => X.P (φ k) h.ofLp X.η₀) (fun k z => toLp 2 (T (φ k) z)) Γ := by
  have hΔ := hX.tendstoInDistribution_score_comp hC hnorm hφ hΓ
  exact attainsBound_of_isEfficientExpansion (Λ := fun h k => X.L (φ k) h.ofLp X.η₀) hΓpd
    (fun h k => hX.absolutelyContinuous (hpos k h.ofLp))
    (fun h k => hX.rnDeriv_eq_exp (hpos k h.ofLp))
    (fun h => hX.convP_lan_comp h1 h2 hC hφ hΓ h) hΔ
    (fun k => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hTm (φ k)))
    (isEfficientExpansion_of_convP hT hφ hG hΓpd.det_pos.ne'
      (bddP_norm_of_tendstoInDistribution hΔ))

/-- **Concrete `attains` for Gaussian experiments.** Under the hypotheses of `localMinimaxConv_of_gaussian`, every
estimator `Tₙ` (`P_{0,η₀}`-a.e. measurable, values in local coordinates `Fin q → ℝ`) with the expansion
`ExpandsUnder X T X.η₀ X.η₀` (`Tₙ = Γₙ(η₀)⁻¹Zₙ(η₀) + o_P(1)` under `P₀`) attains the bound along `φ`:
`AttainsBound (P_{ofLp h,η₀} along φ) (toLp 2 ∘ T along φ) Γ`, i.e. `Tₙ - h ⇒ N(0, Γ⁻¹)` under every local
alternative. (The `Γₙ⁻¹` of `ExpandsUnder` is replaced by `Γ⁻¹` using `Γ_{φ k} → Γ`, invertibility and
`Zₙ = O_P(1)`, the latter from the score CLT; then `attainsBound_of_isEfficientExpansion`.) -/
theorem attainsBound_of_gaussian [∀ n u, IsProbabilityMeasure (X.P n u X.η₀)]
    (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hpos : ∀ k u, (1 + E (φ k) u).PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun k => X.Γ (φ k) X.η₀) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef)
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hTm : ∀ n, AEMeasurable (T n) (X.P n 0 X.η₀))
    (hT : ExpandsUnder X T X.η₀ X.η₀) :
    AttainsBound (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k))))
      (fun h k => X.P (φ k) h.ofLp X.η₀) (fun k z => toLp 2 (T (φ k) z)) Γ :=
  attainsBound_of_gaussian_of_convP hX h1 h2 hC hnorm hφ hpos hΓ hΓpd hΓ hTm hT

/-- **Concrete `c5` for Gaussian experiments.** Let `X` be a whitened Gaussian experiment (`IsGaussianExper X E D`)
satisfying (H1)–(H3), `‖D n a‖ → 0` and `I + E n u ≻ 0` for all `n, u`, Gaussian at `ηs` (`IsGaussianExperAt X ηs Ws
Es Ds`) with the contiguity and score conditions of `likThm_c5_of_gaussian` there. If `HypC X R ηs` and
`HypC X R X.η₀` hold and `Tₙ` (`P₀`-a.e. measurable) satisfies `ExpandsUnder X T ηs ηs`, then
`ExpandsUnder X T X.η₀ X.η₀` (by `likThm_c5_of_gaussian` with `η = η₀`, `W = 1`) and `Tₙ` attains the bound along
every strictly monotone `φ` with `Γ_{φ k}(η₀) → Γ ≻ 0` (`attainsBound_of_gaussian`). -/
theorem c5_attains_of_gaussian [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
    [∀ n u, IsProbabilityMeasure (X.P n u X.η₀)] (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (hpos : ∀ n u, (1 + E n u).PosDef)
    {ηs : N} {Ws : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Es : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Ds : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hYs : IsGaussianExperAt X ηs Ws Es Ds)
    (hnorms : ∀ᶠ n in atTop, ‖Ws n * (Ws n)ᵀ - 1‖ ≤ 1 / 2) {Cs : ℝ}
    (htrFs : ∀ᶠ n in atTop, ((Ws n * (Ws n)ᵀ - 1) * (Ws n * (Ws n)ᵀ - 1)).trace ≤ Cs)
    (htrMs : ∀ a, Tendsto (fun n => ((((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹ - D n a) *
      (((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshifts : ∀ a, Tendsto (fun n => (Ds n a).trace - (((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹).trace) atTop (𝓝 0))
    (R : Rep q N d) (hHs : HypC X R ηs) (hH₀ : HypC X R X.η₀)
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hTm : ∀ n, AEMeasurable (T n) (X.P n 0 X.η₀))
    (hT : ExpandsUnder X T ηs ηs) :
    ExpandsUnder X T X.η₀ X.η₀ ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
        Tendsto (fun k => X.Γ (φ k) X.η₀) atTop (𝓝 Γ) → Γ.PosDef →
        AttainsBound (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k))))
          (fun h k => X.P (φ k) h.ofLp X.η₀) (fun k z => toLp 2 (T (φ k) z)) Γ := by
  have h0 : ExpandsUnder X T X.η₀ X.η₀ :=
    likThm_c5_of_gaussian hX hYs hnorms htrFs htrMs hshifts hX.isGaussianExperAt
      (C' := 0) (Eventually.of_forall fun n => by simp) (Eventually.of_forall fun n => by simp)
      (fun a => by simp) (fun a => by simp) R hHs hH₀ T hT
  exact ⟨h0, fun φ Γ hφ hΓ hΓpd =>
    attainsBound_of_gaussian hX h1 h2 hC hnorm hφ (fun k u => hpos (φ k) u) hΓ hΓpd hTm h0⟩

/-- **`LamAt` for Gaussian experiments** (the skeleton's `LikThm.a_lam`, concrete): under (H1)–(H3), `‖D n a‖ → 0`
and `I + E n u ≻ 0` for all `n, u`, `LamAt X X.η₀` (`localMinimaxConv_of_gaussian` along every subsequence). -/
theorem lamAt_of_gaussian (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (hpos : ∀ n u, (1 + E n u).PosDef) :
    LamAt X X.η₀ := fun _ φ _ hφ hΓ hΓpd =>
  localMinimaxConv_of_gaussian hX h1 h2 hC hnorm hφ (fun k u => hpos (φ k) u) hΓ hΓpd

/-- **`AttainsAt` for Gaussian experiments** (the skeleton's attainment half of `LikThm.c5`, concrete): under the
hypotheses of `lamAt_of_gaussian`, if `Tₙ = Gₙ⁻¹Zₙ(η₀) + o_P(1)` under `P_{0,η₀}` with `Gₙ - Γₙ(η₀) → 0`
(entrywise), then `AttainsAt X T X.η₀`. (With `Gₙ = Γₙ(η₀)` this is `ExpandsUnder X T X.η₀ X.η₀`.) -/
theorem attainsAt_of_gaussian (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (hpos : ∀ n u, (1 + E n u).PosDef)
    {G : ℕ → Matrix (Fin q) (Fin q) ℝ} (hG : ∀ i j, Tendsto (fun n => G n i j - X.Γ n X.η₀ i j) atTop (𝓝 0))
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ}
    (hT : AsymptoticStats.ConvP (fun n => X.P n 0 X.η₀) (fun n z => ‖T n z - (G n)⁻¹ *ᵥ X.Z n X.η₀ z‖)) :
    AttainsAt X T X.η₀ := by
  intro _ hTm φ Γ hφ hΓ hΓpd
  have hd : Tendsto (fun k => G (φ k) - X.Γ (φ k) X.η₀) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    exact (hG i j).comp hφ.tendsto_atTop
  have hG' : Tendsto (fun k => G (φ k)) atTop (𝓝 Γ) := by
    simpa using hd.add hΓ
  exact attainsBound_of_gaussian_of_convP hX h1 h2 hC hnorm hφ (fun k u => hpos (φ k) u) hΓ hΓpd hG' hTm hT

end Efficiency

end GaussianLean.Skeleton.LK

