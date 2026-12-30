import MLEJets.DeriveTailHSChaos
import GaussianLean.Covering.CubeCentres
import MLEJets.DeriveSupReg

/-!
# `LkTailHS` from the paper's hypotheses (Step 2 of the proof of (d))

The named hypothesis `LkTailHS` (`MLEJets.DeriveScoreTail`, in the affine hull of `H`) of the `_paper` theorems is
derived from the paper's finite hypotheses and the link fields, with no condition on `H` beyond (P): the nuisance is
reparametrized by the affine hull of `H` (`exists_affParam`, `ψ(p) = Lp + η₀`, `p ∈ ℝ^{r_H}`, `r_H = 0` allowed), and
the analysis is done for the reparametrized data `C.comp ψ 0` and representation `finComp F ψ 0` on `H' = ψ⁻¹(H)`
(convex, compact, nonempty interior in `ℝ^{r_H}`):

* the cube cover: centres `ctrOf (Uₙ) j` of the unit lattice cubes `k + [0,1]^q` meeting `Uₙ`
  (`MLEJets.DeriveTailHSLattice`); their cylinders lie in `Uₙ⁺ × H' ⊆ 𝒰ₙ × H'` by (P);
* the `C¹` of the chaos matrix on `𝒰ₙ × H'` (`matC1On_chaosMat` for the reparametrized data, from the joint `C¹` of
  the symbols, `F.HC1on`, read from (E) by `AllMatches.reg` and transferred by `hC1on_finComp`);
* the growth bounds `tr N² ≤ C(1+‖u‖)²`, `tr (∂ᵢN)² ≤ C` on `𝒰ₙ × H'` (paper: `‖E‖_HS ≤ C(1+|u|)`,
  `‖∂E‖_HS ≤ C` from (F3) and `lem:lk-bounds`(ii)–(iii), and `‖(I+E)⁻¹‖ ≤ c₁⁻¹` from (F1)):
  `sum_r_sq_mu_le` (`‖r_{u,η}‖²_μ ≤ C(1+‖u‖²)`: (E) integrated from `0` at `η₀`, (N) integrated in `η`, (F4), (F5)),
  `abs_der_le` (the `p`-derivative of `r(u, ψ p)` is `(∂_η r) ∘ L`, unique within `H'`, so (N) gives
  `|∂_p r| ≤ |C|‖L‖w'`; (E) `|∂_{u_a}r| ≤ M_a`);
* the lattice tail `∑_{‖cⱼ‖ ≥ T}‖cⱼ‖^{-s} → 0` for `s = q + r_H + 2 > q` (`exists_tail_cubeCtr_le`).

## Main results

* `abs_r_le_of_seg`, `sum_r_sq_mu_le`, `abs_rDerT_le`, `sum_rDerT_sq_mu_le`: the symbol bounds.
* `lkTailHS_of_paperHyps`: **`LkTailHS X R C` from `IsCovExper X C`, `PaperHyp0 C F V`, `RepMatches X R C F` and
  `AllMatches X R C F`** (no interior condition on `H`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton.LK
open AsymptoticStats (dirMat MatC1On)
open MLEJets.HSAnalysis AsymptoticStats
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-! ### Symbol bounds -/

section Symbols

variable (F : FinRep q N m)

/-- **(E) integrated from `0`** (`lem:lk-bounds`(iii), jet part): if (E) holds at `(tu, η₀)`, `t ∈ [0,1]`, then
`|r_{u,η₀}| ≤ ‖u‖ ∑ₐ Mₐ` (`r_{0,η₀} = 0`). -/
theorem abs_r_le_of_seg (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, F.Ept n (t • u) F.η₀)
    (j : Fin (F.K n)) : |F.r n u F.η₀ j| ≤ ‖u‖ * ∑ a, F.M n a j := by
  set ψ : ℝ → ℝ := fun t => F.r n (t • u) F.η₀ j
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • u) u t := fun t => by
    simpa using (hasDerivAt_id t).smul_const u
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (F.Dr n (t • u) F.η₀ j u) (Icc 0 1) t := fun t ht => by
    have h := (hE t ht j).1.comp_hasDerivAt t (hl t)
    exact (h : HasDerivAt ψ _ t).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖F.Dr n (t • u) F.η₀ j u‖ ≤ ‖u‖ * ∑ a, F.M n a j := by
    intro t ht
    have hB := (hE t (Ico_subset_Icc_self ht) j).2.2.1
    rw [Real.norm_eq_abs, clm_apply_eq_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm u b) (hB b) (abs_nonneg _) (norm_nonneg _)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.2 zero_le_one)
  have h0 : ψ 0 = 0 := by simp [ψ, F.r_zero]
  simpa [ψ, h0, Real.norm_eq_abs] using this

/-- `(∑ₐ Mₐ)² μ` summed over frequencies is at most `q ∑ₐ ∑ⱼ Mₐ² μ`. -/
lemma sum_sq_sumM_le {n : ℕ} (hμ : ∀ j, 0 ≤ F.μ n j) :
    ∑ j, (∑ a, F.M n a j) ^ 2 * F.μ n j ≤ q * ∑ a, ∑ j, F.M n a j ^ 2 * F.μ n j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [← Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun a => F.M n a j)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (hμ j)

/-- `∑ g² μ ≤ 2∑ a² μ + 2∑ b² μ` when `|g| ≤ a + b`, `μ ≥ 0`. -/
lemma sum_sq_mu_le_of_abs_le {K : ℕ} {μ g a b : Fin K → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hg : ∀ j, |g j| ≤ a j + b j) :
    ∑ j, g j ^ 2 * μ j ≤ 2 * ∑ j, a j ^ 2 * μ j + 2 * ∑ j, b j ^ 2 * μ j := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : g j ^ 2 ≤ (a j + b j) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg j) 2
  have h2 : (a j + b j) ^ 2 ≤ 2 * a j ^ 2 + 2 * b j ^ 2 := by nlinarith [sq_nonneg (a j - b j)]
  nlinarith [hμ j]

/-- `∑ⱼ (x ∑ₐ Mₐ)² μ ≤ q(qC_M) x²` when `∑ⱼ Mₐ² μ ≤ C_M` for every `a`. -/
lemma sum_sq_mul_sumM_le {n : ℕ} (hμ : ∀ j, 0 ≤ F.μ n j) {CM : ℝ} (hM : ∀ a, ∑ j, F.M n a j ^ 2 * F.μ n j ≤ CM)
    (x : ℝ) : ∑ j, (x * ∑ a, F.M n a j) ^ 2 * F.μ n j ≤ (q * (q * CM)) * x ^ 2 := by
  have e : ∑ j, (x * ∑ a, F.M n a j) ^ 2 * F.μ n j = x ^ 2 * ∑ j, (∑ a, F.M n a j) ^ 2 * F.μ n j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, mul_comm]
  refine mul_le_mul_of_nonneg_right ((sum_sq_sumM_le F hμ).trans ?_) (sq_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
  calc ∑ a, ∑ j, F.M n a j ^ 2 * F.μ n j ≤ ∑ _a : Fin q, CM := Finset.sum_le_sum fun a _ => hM a
    _ = q * CM := by simp

/-- **`‖r_{u,η}‖²_μ ≤ 2C_d + 2q²C_M‖u‖²`** (`lem:lk-bounds`(iii)): from `|r_{u,η} - r_{u,η₀}| ≤ Kw'` with
`‖Kw'‖²_μ ≤ C_d` ((N), (F5)), (E) on `[0,u] × {η₀}` and `∑ⱼ Mₐ² μ ≤ C_M` ((F4)). -/
theorem sum_r_sq_mu_le {n : ℕ} {u : Fin q → ℝ} {η : N} (hμ : ∀ j, 0 ≤ F.μ n j)
    {w : ℝ → ℝ} {K Cd CM : ℝ}
    (hsub : ∀ j, |F.r n u η j - F.r n u F.η₀ j| ≤ K * w (F.ρ n j))
    (henv : ∀ g : Fin (F.K n) → ℝ, (∀ j, |g j| ≤ K * w (F.ρ n j)) → ∑ j, g j ^ 2 * F.μ n j ≤ Cd)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, F.Ept n (t • u) F.η₀) (hM : ∀ a, ∑ j, F.M n a j ^ 2 * F.μ n j ≤ CM) :
    ∑ j, F.r n u η j ^ 2 * F.μ n j ≤ 2 * Cd + 2 * (q * (q * CM)) * ‖u‖ ^ 2 := by
  have hb := sum_sq_mu_le_of_abs_le (g := F.r n u η) (a := fun j => |F.r n u η j - F.r n u F.η₀ j|)
    (b := fun j => ‖u‖ * ∑ a, F.M n a j) hμ
    (fun j => by
      have := abs_r_le_of_seg F n u hE j
      calc |F.r n u η j| ≤ |F.r n u η j - F.r n u F.η₀ j| + |F.r n u F.η₀ j| := by simpa using abs_add_le (F.r n u η j - F.r n u F.η₀ j) (F.r n u F.η₀ j)
        _ ≤ _ := by gcongr)
  have h1 : ∑ j, |F.r n u η j - F.r n u F.η₀ j| ^ 2 * F.μ n j ≤ Cd := by
    have := henv (fun j => F.r n u η j - F.r n u F.η₀ j) hsub
    simpa [sq_abs] using this
  have h2 := sum_sq_mul_sumM_le F hμ hM ‖u‖
  linarith

/-- **Partial derivatives of the symbols** ((E) and (N), with uniqueness of derivatives within the convex sets
`𝒰ₙ`, `H` with nonempty interior): if `Dj` is the derivative of `(u,η) ↦ r_{u,η}(j)` within `𝒰ₙ × H` at `(u,η)`,
(E) holds at `(u,η)` and `L` is the derivative of `η ↦ r_{u,η}(j)` within `H`, then
`|Dj v| ≤ ‖v₁‖ ∑ₐ Mₐ + ‖L‖ ‖v₂‖`. -/
theorem abs_der_le {𝒰 : Set (Fin q → ℝ)} {H : Set N} (hU : Convex ℝ 𝒰) (hUi : (interior 𝒰).Nonempty)
    (hH : Convex ℝ H) (hHi : (interior H).Nonempty) {n : ℕ} {u : Fin q → ℝ} {η : N} (hu : u ∈ 𝒰) (hη : η ∈ H)
    {j : Fin (F.K n)} {Dj : ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (hD : HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j) Dj (𝒰 ×ˢ H) (u, η))
    (hE : F.Ept n u η) {L : N →L[ℝ] ℝ} (hL : HasFDerivWithinAt (fun e => F.r n u e j) L H η)
    (v : (Fin q → ℝ) × N) : |Dj v| ≤ ‖v.1‖ * ∑ a, F.M n a j + ‖L‖ * ‖v.2‖ := by
  have hi1 : HasFDerivWithinAt (fun x : Fin q → ℝ => (x, η))
      ((ContinuousLinearMap.id ℝ (Fin q → ℝ)).prod (0 : (Fin q → ℝ) →L[ℝ] N)) 𝒰 u :=
    ((hasFDerivAt_id u).prodMk (hasFDerivAt_const η u)).hasFDerivWithinAt
  have hi2 : HasFDerivWithinAt (fun e : N => (u, e))
      ((0 : N →L[ℝ] (Fin q → ℝ)).prod (ContinuousLinearMap.id ℝ N)) H η :=
    ((hasFDerivAt_const u η).prodMk (hasFDerivAt_id η)).hasFDerivWithinAt
  have hc1 := hD.comp u hi1 (fun x hx => (⟨hx, hη⟩ : (x, η) ∈ 𝒰 ×ˢ H))
  have hc2 := hD.comp η hi2 (fun e he => (⟨hu, he⟩ : (u, e) ∈ 𝒰 ×ˢ H))
  have e1 := (uniqueDiffOn_convex hU hUi u hu).eq hc1 (hE j).1.hasFDerivWithinAt
  have e2 := (uniqueDiffOn_convex hH hHi η hη).eq hc2 hL
  have hDv : Dj v = Dj (v.1, 0) + Dj (0, v.2) := by rw [← map_add]; congr 1; simp
  have d1 : Dj (v.1, 0) = F.Dr n u η j v.1 := by
    have := DFunLike.congr_fun e1 v.1
    simpa using this
  have d2 : Dj (0, v.2) = L v.2 := by
    have := DFunLike.congr_fun e2 v.2
    simpa using this
  rw [hDv, d1, d2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [clm_apply_eq_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm v.1 b) ((hE j).2.2.1 b) (abs_nonneg _) (norm_nonneg _)
  · rw [← Real.norm_eq_abs]; exact L.le_opNorm v.2

end Symbols

/-! ### Assembly -/

section Assembly

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- A basis of `(Fin q → ℝ) × N` indexed by `Fin (q + dim N)`. -/
noncomputable def basisT (q : ℕ) (N : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] :
    Module.Basis (Fin (q + Module.finrank ℝ N)) ℝ ((Fin q → ℝ) × N) :=
  Module.finBasisOfFinrankEq ℝ _ (by rw [Module.finrank_prod, Module.finrank_fin_fun])

/-- The cylinders of the cube cover lie in `𝒰 × H` when `𝒰` contains the unit ball and the cube hull of `U`. -/
lemma cyl_ctrOf_subset {U 𝒰 : Set (Fin q → ℝ)} (hb : Metric.closedBall 0 1 ⊆ 𝒰) (hh : cubeHull U ⊆ 𝒰) (H : Set N)
    (j : ℕ) : cyl (GaussianLean.TailLattice.ctrOf U j) H ⊆ 𝒰 ×ˢ H := by
  refine prod_mono ?_ subset_rfl
  intro x hx
  rcases GaussianLean.TailLattice.ctrOf_cases U j with h | ⟨k, hk, y, hy, hyk⟩
  · rw [h] at hx
    refine hb (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_))
    have := hx i (mem_univ i)
    simp only [Pi.zero_apply] at this
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  · rw [hk] at hx
    refine hh ⟨k, fun i => ?_, y, hy, hyk⟩
    have := hx i (mem_univ i)
    simp only [GaussianLean.TailLattice.cubeCtr] at this
    constructor <;> linarith [this.1, this.2]

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {d : ℕ} {R : Rep q N d}

/-- **`LkTailHS` from the paper's hypotheses** (Step 2 of the proof of (d)), in the affine hull of `H`: the
covariance experiment (`IsCovExper`), the whitened representation at the truth (`PaperHyp0`), the links `RepMatches`
((F3), (F4)) and `AllMatches` ((F1) on `𝒰ₙ × H`; (F5), (E), (N) through `AllMatches.reg`). No interior condition on
`H` (the point case `r_H = 0` included). Choices: the affine parametrization `ψ(p) = L p + η₀` of `exists_affParam`
((P)), `H₁' = ψ⁻¹(H₁)`, `Hc = H' = ψ⁻¹(H)` (convex, compact, nonempty interior in `ℝ^r`), `s = q + r + 2`, the
centres `ctrOf Uₙ` of the lattice cubes meeting `Uₙ`, the derivative field `chaosDerT` of the reparametrized data
(`C.comp ψ 0`, `finComp F ψ 0`). The `p`-derivative of `r(u, ψ p)` is `(∂_η r) ∘ L` (chain rule within `H'`, unique
since `H'` has nonempty interior), so (N) gives `|∂_p r| ≤ |C|‖L‖ w'`. -/
theorem lkTailHS_of_paperHyps (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F)
    (hA : AllMatches X R C F) : LkTailHS X R C := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, hF3, hF4, hF5, hE, hN1, hN2, -, -⟩ := hAll
  obtain ⟨h𝒰c, h𝒰b, -, hhull, hHk, hHc, hη₀H, -, hH₁, -, -⟩ := hP
  obtain ⟨lam, w, C₀, d', Lη, h5', hW', hN1', hE', hC1', -, -⟩ := hA.reg 𝒰 H hF5 hE hN1 hN2
  have hηF : F.η₀ = C.η₀ := h0.η₀_eq
  have h0H : F.η₀ ∈ H := by rw [hηF, ← hX.η₀_eq]; exact hη₀H
  have hC0 : C.η₀ ∈ H := hηF ▸ h0H
  obtain ⟨r, L, hL⟩ := exists_affParam hHc hHk hC0
  have hψ : L 0 + C.η₀ = F.η₀ := by simp [hηF]
  set H' : Set (EuclideanSpace ℝ (Fin r)) := {p | L p + C.η₀ ∈ H} with hH'
  set F' := DeriveSup.finComp F (fun p => L p + C.η₀) 0 hψ with hF'
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  have hW : F'.WhitensCov C'.Sig V := DeriveSup.finComp_whitens h0.whitens (fun p => L p + C.η₀) hψ
  have hηF' : F'.η₀ = C'.η₀ := rfl
  have hC1F' : F'.HC1on 𝒰 H' := DeriveSup.hC1on_finComp L C.η₀ hψ (fun p hp => hp) hC1'.hC1on
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hHk.isBounded
  have hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  obtain ⟨K, -, hK⟩ := F.abs_r_sub_le_of_HN1on (fun x => (hW'.1 x).1) hHc h0H hD hN1'
  obtain ⟨Cd, hCd⟩ := F.sum_sq_mu_le_of_env h5' hW' K
  obtain ⟨Cw, hCw⟩ := F.sum_sq_mu_le_of_env h5' hW' 1
  obtain ⟨hM0all, ⟨CM, hCM⟩, -⟩ := hM.hf4 hF4
  obtain ⟨Cn, hCn⟩ := hN1'
  set Cn' : ℝ := |Cn| * ‖L‖ with hCn'
  have hCn'0 : 0 ≤ Cn' := by positivity
  set bE := stdBasis q r
  set B := ∑ i, ‖bE i‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  set s : ℝ := ((q + r : ℕ) : ℝ) + 2 with hs
  have hsN : (0 : ℝ) ≤ ((q + r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (q : ℝ) < s := by
    have : (q : ℝ) ≤ ((q + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right q _
    linarith
  set Q : ℝ := q * (q * |CM|) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Cg : ℝ := c₁⁻¹ ^ 2 * (2 * |Cd| + 2 * Q) + c₁⁻¹ ^ 4 * (2 * Q * B ^ 2 + 2 * B ^ 2 * (Cn' ^ 2 * |Cw|))
    with hCg
  have hc2 : 0 ≤ c₁⁻¹ ^ 2 := by positivity
  have hc4 : 0 ≤ c₁⁻¹ ^ 4 := by positivity
  have hA1 : 0 ≤ c₁⁻¹ ^ 2 * (2 * |Cd| + 2 * Q) := by positivity
  have hA2 : 0 ≤ c₁⁻¹ ^ 4 * (2 * Q * B ^ 2 + 2 * B ^ 2 * (Cn' ^ 2 * |Cw|)) := by positivity
  refine ⟨r, L, {p | L p + C.η₀ ∈ H₁}, H', s, fun n j => GaussianLean.TailLattice.ctrOf (U n) j, chaosDerT C' F' V 𝒰 H', Cg,
    ?_, fun p hp => hH₁ hp, hL.convex, hL.compact, hL.interior_nonempty, by linarith, by linarith,
    Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu, ?_, ?_, ?_⟩
  · intro η hη
    obtain ⟨p, hp⟩ := hL.onto η (hH₁ hη)
    exact ⟨p, by simpa [hp] using hη, hp⟩
  · filter_upwards [matC1On_chaosMat hW hηF' hC1F', h𝒰b 1, hhull] with n hn hb hh j
    exact hn.mono (cyl_ctrOf_subset hb hh H' j)
  · filter_upwards [hF1, hF3, hK, hCd, hCw, hCM, hCn, hE', hC1F', h𝒰b 1, hhull] with n hF1n hF3n hKn hCdn hCwn
      hCMn hCnn hEn hC1n hb hh j x hx
    have hx' := cyl_ctrOf_subset hb hh H' j hx
    have hx2 : L x.2 + C.η₀ ∈ H := hx'.2
    have hBes := hM.bessel n hF3n
    have hμ : ∀ j, 0 ≤ F.μ n j := F.μ_nonneg_of_F3 hBes
    have hsp : ∀ i, c₁ ≤ 1 + (symMat_isHermitian (F'.Φ n) (F'.r n x.1 x.2)).eigenvalues i := fun i =>
      (hA.f1 c₁ C₁ n x.1 _ (hF1n x.1 hx'.1 _ hx2) i).1
    have h0𝒰 : (0 : Fin q → ℝ) ∈ 𝒰 n := hb (Metric.mem_closedBall_self zero_le_one)
    constructor
    · have h1 := trace_chaosMat_sq_le (V := V) hW hηF' hc₁ hsp fun g => (hBes g).1
      have h2 := sum_r_sq_mu_le F hμ (hKn x.1 hx'.1 _ hx2) (hCdn) (fun t ht =>
        hEn (t • x.1) ((h𝒰c n).smul_mem_of_zero_mem h0𝒰 hx'.1 ht) F.η₀ h0H) hCMn
      have h3 : 2 * Cd + 2 * (q * (q * CM)) * ‖x.1‖ ^ 2 ≤ (2 * |Cd| + 2 * Q) * (1 + ‖x.1‖) ^ 2 := by
        have e1 : Cd ≤ |Cd| := le_abs_self _
        have e2 : q * (q * CM) ≤ Q := by
          rw [hQ]; gcongr; exact le_abs_self _
        nlinarith [abs_nonneg Cd, sq_nonneg ‖x.1‖, norm_nonneg x.1]
      calc (C'.chaosMat n x.1 x.2 * C'.chaosMat n x.1 x.2).trace
          ≤ c₁⁻¹ ^ 2 * ∑ j, F'.r n x.1 x.2 j ^ 2 * F'.μ n j := h1
        _ ≤ c₁⁻¹ ^ 2 * ((2 * |Cd| + 2 * Q) * (1 + ‖x.1‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) hc2
        _ ≤ Cg * (1 + ‖x.1‖) ^ 2 := by
            rw [← mul_assoc, hCg]; nlinarith [sq_nonneg (1 + ‖x.1‖)]
    · intro i
      set v := bE i
      have hv : ‖v‖ ≤ B := Finset.single_le_sum (f := fun i => ‖bE i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
      have h1 := trace_dirMat_chaosDerT_sq_le (V := V) (𝒰 := 𝒰) (H := H') hW hηF' x v hc₁ hsp
        fun g => (hBes g).1
      have hUi : (interior (𝒰 n)).Nonempty := ⟨0, mem_interior.2 ⟨Metric.ball 0 1,
        Metric.ball_subset_closedBall.trans hb, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩⟩
      have hder : ∀ j, |rDerT F' 𝒰 H' n j x v| ≤ ‖v‖ * ∑ a, F.M n a j + ‖v‖ * (Cn' * w (F.ρ n j)) := by
        intro j
        obtain ⟨Lf, hLf⟩ := hCnn x.1 hx'.1 j
        have hcomp : HasFDerivWithinAt (fun e => F'.r n x.1 e j) ((Lf (L x.2 + C.η₀)).comp L) H' x.2 :=
          HasFDerivWithinAt.comp (g := fun e => F.r n x.1 e j) (f := fun p => L p + C.η₀) x.2 (hLf _ hx2).1
            (L.hasFDerivAt.add_const C.η₀).hasFDerivWithinAt (fun p hp => hp)
        have hb' := abs_der_le F' (h𝒰c n) hUi hL.convex hL.interior_nonempty hx'.1 hx'.2
          ((rDerT_spec (hC1n j)).1 x hx') (hEn x.1 hx'.1 _ hx2) hcomp v
        have hw0 : 0 ≤ w (F.ρ n j) := (hW'.1 _).1
        have hM0 : 0 ≤ ∑ a, F.M n a j := Finset.sum_nonneg fun a _ => hM0all n a j
        have hLn : ‖(Lf (L x.2 + C.η₀)).comp L‖ ≤ Cn' * w (F.ρ n j) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have := (hLf _ hx2).2.trans (mul_le_mul_of_nonneg_right (le_abs_self Cn) hw0)
          calc ‖Lf (L x.2 + C.η₀)‖ * ‖L‖ ≤ |Cn| * w (F.ρ n j) * ‖L‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg _)
            _ = Cn' * w (F.ρ n j) := by rw [hCn']; ring
        refine hb'.trans (add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le v) hM0) ?_)
        rw [mul_comm ‖v‖]
        exact mul_le_mul hLn (norm_snd_le v) (norm_nonneg _) (by positivity)
      have hs1 := sum_sq_mu_le_of_abs_le (g := fun j => rDerT F' 𝒰 H' n j x v) hμ hder
      have hs2 := sum_sq_mul_sumM_le F hμ hCMn ‖v‖
      have hs3 : ∑ j, (‖v‖ * (Cn' * w (F.ρ n j))) ^ 2 * F.μ n j ≤ ‖v‖ ^ 2 * (Cn' ^ 2 * Cw) := by
        have := hCwn (fun j => w (F.ρ n j)) fun j => by
          rw [abs_of_nonneg (hW'.1 _).1, one_mul]
        have e : ∑ j, (‖v‖ * (Cn' * w (F.ρ n j))) ^ 2 * F.μ n j =
            ‖v‖ ^ 2 * Cn' ^ 2 * ∑ j, w (F.ρ n j) ^ 2 * F.μ n j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [e, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg _)) (sq_nonneg _)
      have hvB : ‖v‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      have hQ' : q * (q * CM) ≤ Q := by rw [hQ]; gcongr; exact le_abs_self _
      have hCw' : Cn' ^ 2 * Cw ≤ Cn' ^ 2 * |Cw| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      have h4 : ∑ j, rDerT F' 𝒰 H' n j x v ^ 2 * F.μ n j ≤ 2 * Q * B ^ 2 + 2 * B ^ 2 * (Cn' ^ 2 * |Cw|) := by
        have e5 : q * (q * CM) * ‖v‖ ^ 2 ≤ Q * B ^ 2 := by
          calc q * (q * CM) * ‖v‖ ^ 2 ≤ Q * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hQ' (sq_nonneg _)
            _ ≤ Q * B ^ 2 := mul_le_mul_of_nonneg_left hvB hQ0
        have e6 : ‖v‖ ^ 2 * (Cn' ^ 2 * Cw) ≤ B ^ 2 * (Cn' ^ 2 * |Cw|) :=
          (mul_le_mul_of_nonneg_left hCw' (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hvB (by positivity))
        refine hs1.trans ((add_le_add (mul_le_mul_of_nonneg_left (hs2.trans e5) zero_le_two)
          (mul_le_mul_of_nonneg_left (hs3.trans e6) zero_le_two)).trans (le_of_eq ?_))
        ring
      calc _ ≤ c₁⁻¹ ^ 4 * ∑ j, rDerT F' 𝒰 H' n j x v ^ 2 * F'.μ n j := h1
        _ ≤ c₁⁻¹ ^ 4 * (2 * Q * B ^ 2 + 2 * B ^ 2 * (Cn' ^ 2 * |Cw|)) := mul_le_mul_of_nonneg_left h4 hc4
        _ ≤ Cg := by rw [hCg]; linarith
  · intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n => (GaussianLean.TailLattice.tsum_ctrOf_le (U n) (by linarith)).trans hT⟩

end Assembly

end MLEJets.Bridge
