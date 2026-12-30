import MLEJets.LowerUniform
import MLEJets.KLIntPaper
import GaussianLean.Elementary.DiagonalEventually
import GaussianLean.Tapers.TauRLimit

/-!
# `gd-thm:lower` Step 1: `SubHSLowerHyp` from `lem:tv-sum`(d) and Construction 2 data on `T'`

* `lem_tv_sum_d_paper_unif`: `lem:tv-sum`(d) (`lem_tv_sum_d_paper`) with the constants `C_b`, `C_c` chosen before the
  finite index types `α`, `β`. This is needed because the test-vector space changes with `n`.
* `trace_blockOne_sq`, `rayleigh_blockOne`, `testVec_blockOne`: the compression `M = l2Mat(…)` of the sub-design
  in the finite-rank form of `lem:tv-sum`. With `α = Fin k ⊕ Fin M'` (the `Fin k` block is the span of `T'` in
  `csBasis` coordinates, the `Fin M'` block holds the model vectors), `β = Fin 0`, `Π = 1`, `g_p = M ⊕ 0`, `r = 1`,
  `w = 0` (`ε_W = 0`): `tr{Π(g_p⊕0)Π(g_p⊕0)} = tr(M²) = ∑ M_{il}²`, and `u ↦ (u, 0)` keeps the Rayleigh quotients.
* `Constr2Hyp`: the Construction 2 data on `T'` (`gd-lem:lpr`, `gd-lem:close`, `lem:tv-close`(a)), kept as a named
  input. For each large `n` it asks for unit vectors `u_k ∈ span T'`, indexed by `𝒦 = Λ ∩ {ρ ≤ |k| ≤ K}`, model
  vectors `ũ_k` with Gram matrix `Re G̃_{kl}` (the normalized taper Gram matrix), `‖∑c_k(u_k − ũ_k)‖ ≤ ε_U|c|`, and
  `|u_kᵀM_vu_k − s_v(k)| ≤ e_k(s_v) + ε'm(k)` (`d_k ≤ ε'm(k)`).
* **`subHSLowerHyp_of_constr2`**: `Constr2Hyp` with `ε_U → 0`, `DensityRatio f₀`, `SlowVar f₀`
  (`ass:tr-density`(ii)), a taper `χ` (`|χ| ≤ B`, support in a cube of side `L`), the power envelope system of
  `s_v` and `X_j ≤ ∫χ²/{2(2π)^dB²}` give `SubHSLowerHyp`. The constants are `C_c`, `C_d = C_b` of
  `lem:tv-sum`, `r = √d·2π/L` and `τ = τ_R(𝓕χ)`. The constant `κ_Uϖ⁻¹ ≥ 2X_j(1 − o(1))` comes from
  `kappaU_cell_asymp`, with a diagonal choice `η'_n → 0` (`exists_seq_tendsto_zero_of_forall_eventually`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression
open scoped Classical

/-- **`lem:tv-sum`(d), constants first**: as `lem_tv_sum_d_paper`, with `C_b`, `C_c` independent of the finite index
types `α`, `β`. -/
theorem lem_tv_sum_d_paper_unif {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ →
      2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ), Pi * Pi = Pi → Piᵀ = Pi →
      ∀ (gp : Matrix α α ℝ), gpᵀ = gp → ∀ (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ)
        (u ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → α → ℝ) (w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → β → ℝ)
        (εW εU γt : ℝ),
      (∀ k, 0 < r k) → (∀ k, r k ≤ 1) → (∀ k, u k ⬝ᵥ u k = 1) →
      (∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1) →
      (∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ,
        (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤ εW ^ 2 * ∑ k, c k ^ 2) →
      0 ≤ εW → 0 ≤ εU → 0 ≤ γt →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ,
        (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ,
        (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2) →
      ∀ (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      (∀ k, |u k ⬝ᵥ (gp *ᵥ u k) - (c + g' (lcPt d (2 * Real.pi / L) k))| ≤
        ekC f χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) k) + dk (lcPt d (2 * Real.pi / L) k)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      kappaU εW εU γt * ((2 * Real.pi / L) ^ d)⁻¹ *
          ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        (Pi * Matrix.fromBlocks gp 0 0 0 * Pi * Matrix.fromBlocks gp 0 0 0).trace := by
  obtain ⟨Cb, hCb, hb⟩ := lem_tv_sum_b hf hχ hne ha Cs
  obtain ⟨Cc, hCc, hc⟩ := lem_tv_sum_c (d := d) Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun {α β} _ _ _ _ ρ Kb R hR hRρ hrρ hρ1 Pi hP hPt gp hgp r u ut w εW εU γt hr0 hr1 hu
    hU hV hW hεW hεU hγt hGt hUt c ε' g' m o dk hgm hmm hom henv hdk hσ η hη0 hη1 => ?_⟩
  have hb' := hb L ρ Kb R hL hR hRρ hrρ hρ1 c g' m o hmm hom henv
    (fun n => if h : n ∈ annIdx d (2 * Real.pi / L) ρ Kb then u ⟨n, h⟩ ⬝ᵥ (gp *ᵥ u ⟨n, h⟩) else 0) dk ε'
    (fun n hn => by rw [dite_eq_left hn]; exact hσ ⟨n, hn⟩) hdk
  have hc' := hc ρ Kb hrρ hρ1 c g' m o hgm hmm hom henv
  refine tv_sum_d Pi hP hPt gp hgp r u ut w εW εU γt hr0 hr1 hu hU hV hW hεW hεU hγt hGt hUt
    (fun k => c + g' (lcPt d (2 * Real.pi / L) k)) η hη0 hη1 _ _ _ _ (by positivity) ?_ ?_
  · rw [EdiagC]
    refine le_trans (le_of_eq ?_) hb'
    congr 1
    rw [← Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left k.2]
  · rw [ElatC, latN]
    refine le_trans hc' (le_of_eq ?_)
    congr 1
    exact (Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb)
      fun n => (c + g' (lcPt d (2 * Real.pi / L) n)) ^ 2).symm

section Blocks

variable {ι γ β : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]

/-- `tr{1(g_p⊕0)1(g_p⊕0)} = tr(M²)` for `g_p = M ⊕ 0` on `ι ⊕ γ`. -/
lemma trace_blockOne_sq (M : Matrix ι ι ℝ) :
    ((1 : Matrix ((ι ⊕ γ) ⊕ β) ((ι ⊕ γ) ⊕ β) ℝ) * fromBlocks (fromBlocks M 0 0 0 : Matrix (ι ⊕ γ) (ι ⊕ γ) ℝ) 0 0 0 *
      1 * fromBlocks (fromBlocks M 0 0 0 : Matrix (ι ⊕ γ) (ι ⊕ γ) ℝ) 0 0 0).trace = (M * M).trace := by
  simp [fromBlocks_multiply, trace_fromBlocks]

/-- `tr(M²) = ∑_{il} M_{il}²` for a symmetric `M`. -/
lemma trace_mul_self_eq_sum_sq (M : Matrix ι ι ℝ) (hM : Mᵀ = M) : (M * M).trace = ∑ i, ∑ l, M i l ^ 2 := by
  simp only [trace, diag, mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have : M l i = M i l := by rw [← transpose_apply M i l, hM]
  simp only [this]; ring

/-- `(u, 0)ᵀ(M ⊕ 0)(u, 0) = uᵀMu`. -/
lemma rayleigh_blockOne (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    (Sum.elim u 0 : ι ⊕ γ → ℝ) ⬝ᵥ ((fromBlocks M 0 0 0 : Matrix (ι ⊕ γ) (ι ⊕ γ) ℝ) *ᵥ Sum.elim u 0) =
      u ⬝ᵥ (M *ᵥ u) := by
  rw [fromBlocks_mulVec]
  simp [Function.comp_def]

lemma dot_blockOne (u : ι → ℝ) : (Sum.elim u 0 : ι ⊕ γ → ℝ) ⬝ᵥ Sum.elim u 0 = u ⬝ᵥ u := by
  simp

/-- `testVec 1 (u, 0) 0` has norm `‖u‖`. -/
lemma testVec_blockOne (u : ι ⊕ γ → ℝ) :
    testVec 1 u (0 : β → ℝ) ⬝ᵥ testVec 1 u (0 : β → ℝ) = u ⬝ᵥ u := by
  simp [testVec]

end Blocks

/-- **`ass:tr-density`(ii) from `gd-ass:boundary`**: the `slow` field of `BoundaryDensityAss` gives `SlowVar f`. -/
theorem BoundaryDensityAss.slowVar {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hD : BoundaryDensityAss d f β) : SlowVar f := by
  intro R η hη
  obtain ⟨c, C', hc, hb⟩ := hD.bounds
  obtain ⟨ρ₀, hρ₀⟩ := hD.slow (max R 1) (by positivity) η hη
  refine ⟨ρ₀, fun ω ζ hω hζ => ?_⟩
  have hpos : 0 < f (ω + ζ) := lt_of_lt_of_le (by positivity) (hb (ω + ζ)).1
  have := hρ₀ ω ζ hω (hζ.trans (le_max_left _ _))
  rwa [div_le_iff₀ hpos] at this

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Construction 2 on the sub-design `T'`** (`gd-thm:lower` "Test vectors": `gd-lem:lpr`, `gd-lem:close`,
`lem:tv-close`(a)), in the `csBasis` coordinates of `T' = C.sub k e` (whitening `Wh'`): eventually in `n` there are
unit vectors `u_k ∈ ℝ^{T'}` (`u_k = p_k/‖p_k‖`, `p_k = 𝓜(χe^{-ik·})`), indexed by `𝒦 = (2π/L)ℤ^d ∩ {ρ ≤ |k| ≤ K}`,
and model vectors `ũ_k` in `ℝ^{T'} ⊕ ℝ^{M'}` whose Gram matrix is `Re G̃_{kl}` (normalized taper Gram matrix of
`f₀`), with `‖∑c_k((u_k,0) − ũ_k)‖² ≤ ε_U²|c|²`, and, for every `v` with `v_J = 1`,
`|u_kᵀM_vu_k − s_v(k)| ≤ e_k(s_v) + ε'm(k)` (`d_k ≤ ε'm(k)`, `m = C₀∑|v_a|w_{γ_a}`), where `M_v = Π'S_vΠ'` is the
compression of `s_v = ∂r(·)v`. -/
def Constr2Hyp (C : Bridge.P1CovData q N d) (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
    (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (J : Fin q) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (K ρ ε' εU : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → Fin (k n) → ℝ)
      (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → (Fin (k n) ⊕ Fin M') → ℝ),
    (∀ i, u i ⬝ᵥ u i = 1) ∧
    (∀ i l, ut i ⬝ᵥ ut l = (TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)).re) ∧
    (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℝ,
      (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℝ) - ut i)) ⬝ᵥ
        (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℝ) - ut i)) ≤ εU n ^ 2 * ∑ i, c i ^ 2) ∧
    ∀ v : Fin q → ℝ, v J = 1 → ∀ i,
      |u i ⬝ᵥ (l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1) *ᵥ u i) -
        ∑ b, v b * s b (lcPt d (2 * Real.pi / L) i.1)| ≤
      ekC C.f0 χ (fun ω => ∑ b, v b * s b ω) (lcPt d (2 * Real.pi / L) i.1) +
        ε' n * powM C₀ (fun b => |v b|) γ (lcPt d (2 * Real.pi / L) i.1)

/-- **`SubHSLowerHyp` from Construction 2 on `T'`** (`gd-thm:lower`, "Trace bound", `pa-eq:trace`): under
`DensityRatio f₀` and `SlowVar f₀` (`ass:tr-density`(i),(ii)), for a taper `χ` (`|χ| ≤ B`, support in a cube of side
`L`), there are constants `C_b, C_c ≥ 0` (`lem:tv-sum`(b),(c)) such that, for `R ≥ 0`, `η ∈ (0,1]`,
`0 ≤ X_j ≤ ∫χ²/{2(2π)^dB²}`, `ρ → ∞`, `ε_U → 0`, the power envelope system `(m, o)` of `s_v` (`v_J = 1`) on `𝒦`
and the Construction 2 data `Constr2Hyp`, the test-vector bound `SubHSLowerHyp` holds with `C_c`, `C_d = C_b`,
`r = √d·2π/L`, `τ = τ_R(𝓕χ, a_τ)` and `a' = 0`. Proof: `lem_tv_sum_d_paper_unif` on
`α = ℝ^{T'} ⊕ ℝ^{M'}`, `β = ∅`, `Π = 1`, `g_p = M_v ⊕ 0` (`ε_W = 0`); `kappaU_cell_asymp` for
`κ_Uϖ⁻¹ ≥ 2X_j(1 − Cε_U − C√η')`; `η'_n → 0` by a diagonal choice. -/
theorem subHSLowerHyp_of_constr2 (C : Bridge.P1CovData q N d)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (J : Fin q) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ)
    (hsm : ∀ b, Measurable (s b))
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (c0 : Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (Wh' : (C.sub k e).Whitening)
      (R η Xj : ℝ) (K ρ ε' εU : ℕ → ℝ), 0 ≤ R → 0 < η → η ≤ 1 → 0 ≤ Xj →
      Xj ≤ (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2) / 2 →
      Tendsto ρ atTop atTop → (∀ n, 0 ≤ εU n) → Tendsto εU atTop (𝓝 0) →
      (∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 → EnvSys (latK d (2 * Real.pi / L) (ρ n) (K n))
        (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs) →
      Constr2Hyp C k e Wh' DrE J s γ C₀ χ L K ρ ε' εU →
      SubHSLowerHyp C k e Wh' DrE J s γ Cc Cb C₀ (√d * (2 * Real.pi / L)) R (tauR (angFT (cplx χ)) aτ R) 0 Xj η
        K ρ ε' := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := lem_tv_sum_d_paper_unif hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun k e Wh' R η Xj K ρ ε' εU hR hη0 hη1 hXj0 hXj hρ hεU0 hεU henv hC2 => ?_⟩
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set c₁ : ℝ := 2 + 2 / Real.sqrt γ₀
  set c₂ : ℝ := 2 / Real.sqrt γ₀
  set X2 : ℝ := (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2)
  have hkey : ∀ η' > 0, ∀ᶠ n in atTop, c₁ * εU n + c₂ * Real.sqrt η' ≤ 1 → ∀ v : Fin q → ℝ, v J = 1 →
      Xj * (1 - (c₁ * εU n + c₂ * Real.sqrt η')) *
        ((1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
            (∑ b, v b * s b ω) ^ 2) -
          ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ)
            (powO C₀ (fun b => |v b|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ)
            (powO C₀ (fun b => |v b|) γ)) ≤
        (1 / 2) * ∑ i, ∑ l, l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1) i l ^ 2 := by
    intro η' hη'
    obtain ⟨ρ₀, hρ₀⟩ := kappaU_cell_asymp hf hii hχ hne c0 hL hsupp hB η' hη'
    filter_upwards [hC2, henv, hρ.eventually_ge_atTop (max (max ρ₀ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1))]
      with n hn hen hρn hθ v hv
    obtain ⟨M', u, ut, hu1, hgram, hclose, hray⟩ := hn
    have h1 := (le_max_left _ _).trans hρn
    have h2 := (le_max_right _ _).trans hρn
    obtain ⟨hGt, hκ⟩ := hρ₀ (ρ n) (K n) ((le_max_left _ _).trans h1) ut hgram
    have hκ' := hκ 0 (εU n) le_rfl (hεU0 n)
    set M : Matrix (Fin (k n)) (Fin (k n)) ℝ := l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
      (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1) with hMdef
    have hMt : Mᵀ = M := l2Mat_transpose _ _
    have h := hT (α := Fin (k n) ⊕ Fin M') (β := Fin 0) (ρ n) (K n) R hR ((le_max_right _ _).trans h1)
      ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) 1 (by simp) (by simp)
      (fromBlocks M 0 0 0) (by rw [fromBlocks_transpose]; simp [hMt]) (fun _ => 1)
      (fun i => Sum.elim (u i) 0) ut (fun _ => 0) 0 (εU n) (γ₀ + η') (fun _ => one_pos) (fun _ => le_rfl)
      (fun i => by rw [dot_blockOne]; exact hu1 i) (fun i => by rw [testVec_blockOne, dot_blockOne]; exact hu1 i)
      (fun i => by simp) (fun c => by simp) le_rfl (hεU0 n) (add_nonneg hγ₀0 hη'.le) hGt hclose 0 (ε' n)
      (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)
      (fun ω => ε' n * powM C₀ (fun b => |v b|) γ ω)
      (Finset.measurable_sum _ fun b _ => (hsm b).const_mul _) (continuous_powM _ _ _).measurable
      (continuous_powO _ _ _).measurable (hen v hv) (fun _ _ => le_rfl)
      (fun i => by
        rw [rayleigh_blockOne]
        simp only [zero_add]
        exact hray v hv i) η hη0 hη1
    rw [trace_blockOne_sq, trace_mul_self_eq_sum_sq M hMt] at h
    simp only [zero_add] at h
    set Br := (1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
            (∑ b, v b * s b ω) ^ 2) -
          ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ)
            (powO C₀ (fun b => |v b|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ)
            (powO C₀ (fun b => |v b|) γ) with hBr
    set S := ∑ i, ∑ l, M i l ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
    set κ := kappaU 0 (εU n) (γ₀ + η') * ((2 * Real.pi / L) ^ d)⁻¹
    have hκS : κ * Br ≤ S := h
    show Xj * (1 - (c₁ * εU n + c₂ * Real.sqrt η')) * Br ≤ 1 / 2 * S
    have hXκ : X2 * (1 - (c₁ * εU n + c₂ * Real.sqrt η')) ≤ κ := by
      refine le_trans (le_of_eq ?_) (hκ'.trans (le_of_eq ?_))
      · simp only [X2, c₁, c₂]; ring
      · simp only [κ]; ring
    have hθ0 : 0 ≤ 1 - (c₁ * εU n + c₂ * Real.sqrt η') := by linarith
    set θ := c₁ * εU n + c₂ * Real.sqrt η'
    rcases le_or_gt 0 Br with hB0 | hB0
    · have e1 : Xj * (1 - θ) ≤ X2 / 2 * (1 - θ) := mul_le_mul_of_nonneg_right hXj hθ0
      have e2 : X2 / 2 * (1 - θ) ≤ κ / 2 := by linarith
      have e3 : Xj * (1 - θ) * Br ≤ κ / 2 * Br := mul_le_mul_of_nonneg_right (e1.trans e2) hB0
      linarith
    · have : Xj * (1 - θ) * Br ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hXj0 hθ0) hB0.le
      linarith
  obtain ⟨eη, heη0, heη, hev⟩ := exists_seq_tendsto_zero_of_forall_eventually _ hkey
  have hoT : Tendsto (fun n => c₁ * εU n + c₂ * Real.sqrt (eη n)) atTop (𝓝 0) := by
    have := (hεU.const_mul c₁).add ((heη.sqrt).const_mul c₂)
    simpa using this
  refine ⟨fun n => c₁ * εU n + c₂ * Real.sqrt (eη n), hoT, ?_⟩
  filter_upwards [hev, hoT.eventually (ge_mem_nhds one_pos)] with n hn h1 v hv
  have := hn h1 v hv
  refine le_trans (le_of_eq ?_) this
  ring

/-- **`gd-thm:lower` for the concrete information, with Step 1 reduced to Construction 2** (`Constr2Hyp`):
`gd_thm_lower_P1_design'` with `SubHSLowerHyp` derived by `subHSLowerHyp_of_constr2`. Inputs: `ass:boundary` (score
part, `BoundaryScoreAss`, `A > 0`), `DensityRatio f₀` and `SlowVar f₀` (`ass:tr-density`(i),(ii)), `ass:design`
(`AssDesign`, `h = h_n(K₂) > 0`), tapers `χ_j` (`|χ_j| ≤ B_j`, support in a cube of side `L_j`) with
`X_j ≤ ∫χ_j²/{2(2π)^dB_j²}`, `X_j → X∞`, `a_m → 0`, and, for each `(m, j, η, R)`, a sub-design `T'` with
`ρ → ∞`, `log ρ = o(log n)`, `ε' → 0`, `ε_U → 0`, the power envelope system of `s_v` on `𝒦` and `Constr2Hyp`.
The constants of `lem:tv-sum` and `τ_R = τ_R(𝓕χ_j)` depend on `j` (paper's order of limits, `gd_thm_lower_gen'`). -/
theorem gd_thm_lower_P1_constr2 (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) (hsm : ∀ b, Measurable (s b))
    (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0)
    {D K₂ : Set (EuclideanSpace ℝ (Fin d))} (hdes : AssDesign D C.x) (hK₂ : IsCompact K₂)
    (hK₂D : K₂ ⊆ interior D) (hh : ∀ n, 0 < fillDist K₂ (C.x n)) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j)
    (χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ∀ j, IsTaper (χ j)) (hne : ∀ j, ∃ x, χ j x ≠ 0)
    (c0 : ℕ → Fin d → ℝ) (Lc : ℕ → ℝ) (hL : ∀ j, 0 < Lc j)
    (hsupp : ∀ j, Function.support (χ j) ⊆ cube (c0 j) (Lc j)) (Bχ : ℕ → ℝ) (hBχ : ∀ j x, |χ j x| ≤ Bχ j)
    (hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / ((2 * Real.pi) ^ d * Bχ j ^ 2) / 2)
    {aτ : ℝ} (haτ : Mf + (d : ℝ) / 2 ≤ aτ) (C₀ Cs : ℝ)
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (ρ ε' εU : ℕ → ℝ) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening),
      (∀ n, 1 ≤ ρ n) ∧ Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
        EnvSys (latK d (2 * Real.pi / Lc j) (ρ n) (fillDist K₂ (C.x n) ^ (-(1 - a m))))
          (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs) ∧
      Constr2Hyp C k e Wh' DrE J s γ C₀ (χ j) (Lc j) (fun n => fillDist K₂ (C.x n) ^ (-(1 - a m))) ρ ε' εU) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  choose Cb Cc hCb hCc hsub using fun j => subHSLowerHyp_of_constr2 C DrE J s γ C₀ hsm hf hii (hχ j) (hne j)
    (c0 j) (hL j) (hsupp j) (hBχ j) haτ Cs
  refine gd_thm_lower_P1_design' (Cc := fun _ j => Cc j) (Cd := fun _ j => Cb j) (C₀ := fun _ _ => C₀)
    (τ := fun _ j R => tauR (angFT (cplx (χ j))) aτ R) hd J hB hA (fun _ j => hCc j) (fun _ j => hCb j) C hx hpos
    hdrm hdri hdes hK₂ hK₂D hh hXinf ha ha1 hX hX0 (fun _ j => tauR_taper_tendsto (hχ j) aτ) ?_
  intro m j η hη hη1 R hR
  obtain ⟨ρ, ε', εU, k, e, he, Wh', hρ1, hρ, hρlog, hε', hεU0, hεU, henv, hC2⟩ := hin m j η hη hη1 R hR
  exact ⟨√d * (2 * Real.pi / Lc j), ρ, ε', k, e, he, Wh', by have := hL j; positivity, hρ1, hρ, hρlog, hε',
    hsub j k e Wh' R η (X j) _ ρ ε' εU (by linarith) hη hη1 (hX0 j) (hXχ j) hρ hεU0 hεU henv hC2⟩

end MLEJets.Part1Lower
