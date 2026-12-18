import MLEJets.GaussianPartC

/-!
# Field `c5` of the likelihood theorem for Gaussian experiments

Transfer of efficient expansions `Tₙ = Γₙ(η₀)⁻¹Zₙ(η) + o_P(1)` between two base points, and its Gaussian instance,
i.e. the first conjunct of the field `LikThm.c5` of the skeleton `MLEJets.Skeleton.Tools`.

## Matrix lemmas (sup norm on `Fin q → ℝ`)

* `norm_sq_le_dotProduct_self`: `‖x‖² ≤ x ⬝ᵥ x`;
* `dotProduct_le_card_mul_norm_mul_norm`: `x ⬝ᵥ y ≤ q ‖x‖ ‖y‖`;
* `exists_inv_mulVec_bound_of_eigBdd`: `EigBdd Γ → ∃ K, ∀ᶠ n, ∀ v, ‖Γₙ⁻¹ *ᵥ v‖ ≤ K ‖v‖` (with `K = q / c`; the
  quadratic-form lower bound alone gives invertibility, no symmetry needed).

## Generic results (no Gaussianity)

* `expandsUnder_transfer`: `ExpandsUnder X T ηs ηs → ExpandsUnder X T η η` if `P_{ϑ₀,η} ◁ P_{ϑ₀,ηs}`,
  `‖Zₙ(ηs) - Zₙ(η)‖ = o_P(1)` under `P_{ϑ₀,η}` and `‖Γₙ(η₀)⁻¹ v‖ ≤ K‖v‖` eventually;
* `convP_score_sub_of_contig`: `‖Zₙ(ηs) - Zₙ(η)‖ = o_P(1)` under `P_{ϑ₀,η}` from the `c4` conclusions at `ηs` and `η`
  and `P_{ϑ₀,η} ◁ P_{ϑ₀,ηs}` (triangle inequality through `Zₙ(η₀)`);
* `expandsUnder_transfer_of_c4`: the combination, with the bound on `Γₙ(η₀)⁻¹` derived from `EigBdd`.

## The field `c5` for Gaussian experiments

* `likThm_c5_of_gaussian`: for a whitened Gaussian experiment, Gaussian at `ηs` and at `η` with the conditions of
  `likThm_c2_of_gaussianAt` and `IsGaussianExperAt.mutContig` at both points,
  `HypC X R ηs → HypC X R η → ∀ T, ExpandsUnder X T ηs ηs → ExpandsUnder X T η η`.
  The bound on `Γₙ(η₀)⁻¹` comes from (F4) inside `HypC` (`EigBdd`). The second conjunct of `LikThm.c5`,
  `AttainsAt X T η`, is proved in `MLEJets.GaussianEfficiency` (`c5_attains_of_gaussian`, `attainsAt_of_gaussian`).
-/

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean

namespace GaussianLean.Skeleton.LK

open AsymptoticStats

/-! ### Matrix bounds in the sup norm -/

section MatrixBounds

variable {q : ℕ}

/-- `‖x‖² ≤ x ⬝ᵥ x` for the sup norm on `Fin q → ℝ`. -/
lemma norm_sq_le_dotProduct_self (x : Fin q → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have hs : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  calc ‖x‖ ^ 2 ≤ Real.sqrt (x ⬝ᵥ x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = x ⬝ᵥ x := Real.sq_sqrt hs

/-- `x ⬝ᵥ y ≤ q ‖x‖ ‖y‖` for the sup norm on `Fin q → ℝ`. -/
lemma dotProduct_le_card_mul_norm_mul_norm (x y : Fin q → ℝ) : x ⬝ᵥ y ≤ q * (‖x‖ * ‖y‖) := by
  calc x ⬝ᵥ y = ∑ i, x i * y i := rfl
    _ ≤ ∑ _i : Fin q, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ => by
        calc x i * y i ≤ |x i| * |y i| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ ‖x‖ * ‖y‖ := mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
    _ = q * (‖x‖ * ‖y‖) := by simp

/-- **Bound on the inverse information** from the eigenvalue condition: if `c (x ⬝ᵥ x) ≤ xᵀΓₙx` eventually (`EigBdd`),
then `Γₙ` is invertible and `‖Γₙ⁻¹ *ᵥ v‖ ≤ (q/c) ‖v‖` eventually (sup norms). -/
theorem exists_inv_mulVec_bound_of_eigBdd {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (h : EigBdd Γ) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, ‖(Γ n)⁻¹ *ᵥ v‖ ≤ K * ‖v‖ := by
  obtain ⟨c, C, hc, hev⟩ := h
  refine ⟨q / c, hev.mono fun n hn => ?_⟩
  have hK : 0 ≤ (q : ℝ) / c := div_nonneg (Nat.cast_nonneg q) hc.le
  -- lower bound `‖x‖ ≤ (q/c) ‖Γ x‖`
  have key : ∀ x : Fin q → ℝ, ‖x‖ ≤ q / c * ‖Γ n *ᵥ x‖ := by
    intro x
    have h1 : c * ‖x‖ ^ 2 ≤ q * (‖x‖ * ‖Γ n *ᵥ x‖) :=
      calc c * ‖x‖ ^ 2 ≤ c * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left (norm_sq_le_dotProduct_self x) hc.le
        _ ≤ quad (Γ n) x := (hn x).1
        _ ≤ q * (‖x‖ * ‖Γ n *ᵥ x‖) := dotProduct_le_card_mul_norm_mul_norm _ _
    rcases (norm_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hK (norm_nonneg _)
    · have h2 : c * ‖x‖ ≤ q * ‖Γ n *ᵥ x‖ := by
        have : ‖x‖ * (c * ‖x‖) ≤ ‖x‖ * (q * ‖Γ n *ᵥ x‖) := by nlinarith
        exact le_of_mul_le_mul_left this hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
  have hinj : Function.Injective (Γ n).mulVec := by
    intro x y hxy
    have : ‖x - y‖ ≤ 0 := by
      have := key (x - y)
      rwa [Matrix.mulVec_sub, hxy, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hdet : IsUnit (Γ n).det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  intro v
  have hv : Γ n *ᵥ ((Γ n)⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have := key ((Γ n)⁻¹ *ᵥ v)
  rwa [hv] at this

end MatrixBounds

/-! ### Generic transfer of expansions -/

section Transfer

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}

/-- **Transfer of an efficient expansion between base points** (no Gaussianity): if
`Tₙ = Γₙ(η₀)⁻¹Zₙ(ηs) + o_P(1)` under `P_{ϑ₀,ηs}`, `P_{ϑ₀,η} ◁ P_{ϑ₀,ηs}`, `‖Zₙ(ηs) - Zₙ(η)‖ = o_P(1)` under
`P_{ϑ₀,η}` and `‖Γₙ(η₀)⁻¹ *ᵥ v‖ ≤ K‖v‖` eventually, then `Tₙ = Γₙ(η₀)⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`. -/
theorem expandsUnder_transfer {X : Exper Ω q N} {T : ∀ n, Ω n → Fin q → ℝ} {ηs η : N}
    (hc : Contig (Pb X ηs) (Pb X η)) (hZ : ConvP (Pb X η) (fun n ω => ‖X.Z n ηs ω - X.Z n η ω‖)) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, ‖(X.Γ n X.η₀)⁻¹ *ᵥ v‖ ≤ K * ‖v‖)
    (hT : ExpandsUnder X T ηs ηs) : ExpandsUnder X T η η := by
  have h1 : ConvP (Pb X η) (fun n ω => ‖T n ω - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n ηs ω‖) :=
    AsymptoticStats.ConvP.of_contig hT hc
  have h2 := AsymptoticStats.ConvP.add h1 (AsymptoticStats.ConvP.const_mul hZ K)
  refine AsymptoticStats.ConvP.of_abs_le_ae h2 (hK.mono fun n hn => ae_of_all _ fun ω => ?_)
  have e : T n ω - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n η ω =
      (T n ω - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n ηs ω) + (X.Γ n X.η₀)⁻¹ *ᵥ (X.Z n ηs ω - X.Z n η ω) := by
    rw [Matrix.mulVec_sub]; abel
  rw [abs_norm, e]
  refine le_trans (norm_add_le _ _) (le_trans ?_ (le_abs_self _))
  exact add_le_add le_rfl (hn _)

/-- **Agreement of the scores at two nuisance values**: from the `c4` conclusions
`‖Zₙ(ηs) - Zₙ(η₀)‖ = o_P(1)` under `P_{ϑ₀,ηs}` and `‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `P_{ϑ₀,η}`, and
`P_{ϑ₀,η} ◁ P_{ϑ₀,ηs}`, get `‖Zₙ(ηs) - Zₙ(η)‖ = o_P(1)` under `P_{ϑ₀,η}`. -/
theorem convP_score_sub_of_contig {X : Exper Ω q N} {ηs η : N}
    (hs : ConvP (Pb X ηs) (fun n ω => ‖X.Z n ηs ω - X.Z n X.η₀ ω‖))
    (h : ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖)) (hc : Contig (Pb X ηs) (Pb X η)) :
    ConvP (Pb X η) (fun n ω => ‖X.Z n ηs ω - X.Z n η ω‖) := by
  have h2 := AsymptoticStats.ConvP.add (AsymptoticStats.ConvP.of_contig hs hc) h
  refine AsymptoticStats.ConvP.of_abs_le h2 fun n ω => ?_
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  calc ‖X.Z n ηs ω - X.Z n η ω‖ ≤ ‖X.Z n ηs ω - X.Z n X.η₀ ω‖ + ‖X.Z n X.η₀ ω - X.Z n η ω‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖X.Z n ηs ω - X.Z n X.η₀ ω‖ + ‖X.Z n η ω - X.Z n X.η₀ ω‖ := by rw [norm_sub_rev (X.Z n X.η₀ ω)]

/-- **Transfer from the `c4`-type conclusions**: if `‖Zₙ(ηs) - Zₙ(η₀)‖ = o_P(1)` under `P_{ϑ₀,ηs}`,
`‖Zₙ(η) - Zₙ(η₀)‖ = o_P(1)` under `P_{ϑ₀,η}`, `P₀ ◁ P_{ϑ₀,ηs}` and `P_{ϑ₀,η} ◁ P₀`
(`Contig (Pb X ηs) (Pb X X.η₀)`, `Contig (Pb X X.η₀) (Pb X η)`, combined by `Contig.trans`), and `EigBdd (Γₙ(η₀))`, then
`ExpandsUnder X T ηs ηs → ExpandsUnder X T η η`. -/
theorem expandsUnder_transfer_of_c4 {X : Exper Ω q N} {ηs η : N}
    (hs : ConvP (Pb X ηs) (fun n ω => ‖X.Z n ηs ω - X.Z n X.η₀ ω‖))
    (h : ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖))
    (hcs : Contig (Pb X ηs) (Pb X X.η₀)) (hc : Contig (Pb X X.η₀) (Pb X η))
    (hΓ : EigBdd (fun n => X.Γ n X.η₀)) (T : ∀ n, Ω n → Fin q → ℝ) :
    ExpandsUnder X T ηs ηs → ExpandsUnder X T η η := by
  have hc' : Contig (Pb X ηs) (Pb X η) := AsymptoticStats.Contig.trans hcs hc
  obtain ⟨K, hK⟩ := exists_inv_mulVec_bound_of_eigBdd hΓ
  exact expandsUnder_transfer hc' (convP_score_sub_of_contig hs h hc') hK

end Transfer

/-! ### The field `c5` for Gaussian experiments -/

section Gaussian

open scoped Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`LikThm.c5` for Gaussian experiments (first conjunct)**: let `X` be whitened Gaussian at `η₀`
(`IsGaussianExper X E D`) and Gaussian at `ηs` and at `η` (`IsGaussianExperAt X ηs Ws Es Ds`,
`IsGaussianExperAt X η W E' D'`), each satisfying
* the contiguity condition of `IsGaussianExperAt.mutContig` on `Fₙ = WₙWₙᵀ - 1` (`‖Fₙ‖ ≤ ½`, `tr(Fₙ²) ≤ C`
  eventually);
* the score condition of `likThm_c2_of_gaussianAt` on `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ` (`tr(Mₙₐ²) → 0`,
  `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0`).

Then for any representation `R`, `HypC X R ηs → HypC X R η → ∀ T, ExpandsUnder X T ηs ηs → ExpandsUnder X T η η`.
The bound on `Γₙ(η₀)⁻¹` is derived from the eigenvalue condition (F4) contained in `HypC X R ηs`; otherwise the
premises are unused. The LAN conditions (H1)–(H3) of `likThm_c4_of_gaussian` are not needed. The second conjunct of
`LikThm.c5`, `AttainsAt X T η`, is proved in `MLEJets.GaussianEfficiency`. -/
theorem likThm_c5_of_gaussian {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : IsGaussianExper X E D)
    {ηs : N} {Ws : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Es : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Ds : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hYs : IsGaussianExperAt X ηs Ws Es Ds)
    (hnorms : ∀ᶠ n in atTop, ‖Ws n * (Ws n)ᵀ - 1‖ ≤ 1 / 2) {Cs : ℝ}
    (htrFs : ∀ᶠ n in atTop, ((Ws n * (Ws n)ᵀ - 1) * (Ws n * (Ws n)ᵀ - 1)).trace ≤ Cs)
    (htrMs : ∀ a, Tendsto (fun n => ((((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹ - D n a) *
      (((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshifts : ∀ a, Tendsto (fun n => (Ds n a).trace - (((Ws n)⁻¹)ᵀ * Ds n a * (Ws n)⁻¹).trace) atTop (𝓝 0))
    {η : N} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hY : IsGaussianExperAt X η W E' D')
    (hnorm : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2) {C' : ℝ}
    (htrF : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    (R : Rep q N d) :
    HypC X R ηs → HypC X R η → ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
      ExpandsUnder X T ηs ηs → ExpandsUnder X T η η := by
  intro hHs hH T
  have hΓ : EigBdd (fun n => X.Γ n X.η₀) := hHs.1.2.2.1.1
  have hcs := hYs.mutContig hX.pb_eq hnorms htrFs
  have hc := hY.mutContig hX.pb_eq hnorm htrF
  have hZs := likThm_c2_of_gaussianAt hX hYs htrMs hshifts R hHs
  have hZ := likThm_c2_of_gaussianAt hX hY htrM hshift R hH
  exact expandsUnder_transfer_of_c4 (AsymptoticStats.ConvP.of_contig hZs hcs.1)
    (AsymptoticStats.ConvP.of_contig hZ hc.1) hcs.2 hc.1 hΓ T

end Gaussian

end GaussianLean.Skeleton.LK
