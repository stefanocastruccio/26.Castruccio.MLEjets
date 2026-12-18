import Mathlib
import MLEJets.QuadLimit
import MLEJets.QuadCoupArith
import MLEJets.QuadProp

/-!
# `prop:quad`(a) assembled, and `cor:quad`

Paper: `part1.tex`, Proposition `prop:quad`(a); `main_part1.tex`, Corollary `cor:quad`.

**Named hypotheses** (each in the paper's form, so that they can later be discharged by Lean proofs):
* `hThm3` — Theorem 3 of Castruccio (2026) for the continuous-path estimator:
  `D_N^{1/2}(μ̂_N - μ) ⇒ Z`, `Z ~ N(0, μ₀² κ_χ G⁻¹)`;
* `hcoup` — Lemma `lem:quadcoup`, as an implication: conditions (i) and (ii) for every coordinate imply
  `D_N^{1/2}(μ̂^T_N - μ̂_N) → 0` in probability;
* the bounds of Lemma `lem:quadleak` on `e_k²` and `η_N` (design (I) or (II)), `quad-eq:DN` in the form
  `D_{N,ii} ≥ c N^{d-2γ_i}`, `D_{N,ii} → ∞`, `D_{N,jj}/D_{N,00} → 0` (`j ≥ 1`), and the lattice bound (proved:
  `lattice_hsum`);
* for `cor:quad`(a), the information asymptotics `I^eff_n(τ) ∼ n/2`, `I^eff_n(θ₁) ∼ κ₁ log n` (from `thm:gdlan`(a) via
  `eff_info_equiv`, and `thm:designs`) and the equivalents of `quad-eq:DN`.

* `prop_quad_a_of_conditions`: conditions (i), (ii) ⇒ the limit `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ N(0, κ_χ G⁻¹)`.
* **`prop_quad_a_iid`**, **`prop_quad_a_strat`**: the limit on designs (I) and (II), with `a` below the threshold; the
  conditions are discharged by `quadcoup_conditions_iid`/`_strat`.
* **`cor_quad_a`**: the assembled Corollary `cor:quad`(a): the limit, `I^eff(τ) V_τ ∼ C n/N^d` and
  `I^eff(θ₁) V₁ → 1/(a eff χ)`.
* **`cor_quad_b`**: Corollary `cor:quad`(b) (the rates for coordinates of order `γ_j < d/2`).
-/

open MeasureTheory Filter Topology ProbabilityTheory Matrix Asymptotics Real
open GaussianLean

namespace MLEJets.Quad

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **`prop:quad`(a) from conditions (i), (ii).** Theorem 3 of Castruccio (2026) (`hThm3`), Lemma `lem:quadcoup`
(`hcoup`) and the conditions (`hcond`) give `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ μ₀⁻¹Z ~ N(0, κ_χ G⁻¹)`. -/
theorem prop_quad_a_of_conditions [l.IsCountablyGenerated] {q : ℕ} {κ : Type*}
    {μT μhat : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1))} {μ : EuclideanSpace ℝ (Fin (q + 1))}
    (hμ0 : 0 < μ 0) {D : ι → Fin (q + 1) → ℝ} (hD : ∀ j, Tendsto (fun i => D i j) l atTop)
    (hratio : ∀ j, j ≠ 0 → Tendsto (fun i => D i j / D i 0) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin (q + 1))} {κχ : ℝ} {Ginv : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hS : ((μ 0 ^ 2 * κχ) • Ginv).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * κχ) • Ginv)) P')
    (hThm3 : TendstoInDistribution (fun i ω => sqrtDiag (D i) (μhat i ω - μ)) l Z P P')
    (hm : ∀ i, AEMeasurable (μT i) (P i))
    {β : ℝ} {γ : Fin (q + 1) → ℝ} (S : ι → Finset κ) (nk : κ → ℝ) (e2 : ι → κ → ℝ) (η : ι → ℝ)
    (hcoup : (∀ j, Tendsto (fun i => D i j ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S i, nk k ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (D i j)⁻¹ * ∑ k ∈ S i, nk k ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      TendstoInProb P l (fun i ω => sqrtDiag (D i) (μT i ω - μhat i ω)) 0)
    (hcond : ∀ j, Tendsto (fun i => D i j ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S i, nk k ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (D i j)⁻¹ * ∑ k ∈ S i, nk k ^ (2 * β - 2 * γ j)) l (𝓝 0)) :
    TendstoInDistribution (fun i ω => sqrtDiag (D i) (vartheta (μT i ω) - vartheta μ)) l
      (fun ω => (μ 0)⁻¹ • Z ω) P P' ∧
    HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (κχ • Ginv)) P' :=
  ⟨quad_a_limit hμ0 hD hratio (quad_a_slutsky hThm3 (hcoup hcond) hm) hm,
    quad_a_law hμ0.ne' hS hZ⟩

/-- **`prop:quad`(a), design (I)** (independent points, `1/n = h^d`, `N = h^{-a}`, `0 < a < a_iid`). -/
theorem prop_quad_a_iid [l.IsCountablyGenerated] {q : ℕ} {κ : Type*}
    {μT μhat : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1))} {μ : EuclideanSpace ℝ (Fin (q + 1))}
    (hμ0 : 0 < μ 0) {D : ι → Fin (q + 1) → ℝ} (hD : ∀ j, Tendsto (fun i => D i j) l atTop)
    (hratio : ∀ j, j ≠ 0 → Tendsto (fun i => D i j / D i 0) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin (q + 1))} {κχ : ℝ} {Ginv : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hS : ((μ 0 ^ 2 * κχ) • Ginv).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * κχ) • Ginv)) P')
    (hThm3 : TendstoInDistribution (fun i ω => sqrtDiag (D i) (μhat i ω - μ)) l Z P P')
    (hm : ∀ i, AEMeasurable (μT i) (P i))
    {β d a : ℝ} {γ : Fin (q + 1) → ℝ} (hd : 0 < d) (hβ : d < 2 * β) (hγ : ∀ j, 0 ≤ γ j ∧ γ j ≤ d / 2)
    (ha0 : 0 < a) (ha : a < aIid β d) {h N : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) (hN : ∀ i, N i = h i ^ (-a))
    (S : ι → Finset κ) (nk : κ → ℝ) (hnk : ∀ i, ∀ k ∈ S i, 0 ≤ nk k)
    (hsum : ∀ r : ℝ, 0 ≤ r → ∃ C, ∀ᶠ i in l, ∑ k ∈ S i, nk k ^ r ≤ C * N i ^ (r + d))
    (hDlow : ∀ j, ∃ c > 0, ∀ᶠ i in l, c * N i ^ (d - 2 * γ j) ≤ D i j)
    (e2 : ι → κ → ℝ) (he0 : ∀ i, ∀ k ∈ S i, 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ S i, e2 i k ≤ C * h i ^ d)
    (η : ι → ℝ) (hη0 : ∀ i, 0 ≤ η i) (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ d)
    (hcoup : (∀ j, Tendsto (fun i => D i j ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S i, nk k ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (D i j)⁻¹ * ∑ k ∈ S i, nk k ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      TendstoInProb P l (fun i ω => sqrtDiag (D i) (μT i ω - μhat i ω)) 0) :
    TendstoInDistribution (fun i ω => sqrtDiag (D i) (vartheta (μT i ω) - vartheta μ)) l
      (fun ω => (μ 0)⁻¹ • Z ω) P P' ∧
    HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (κχ • Ginv)) P' :=
  prop_quad_a_of_conditions hμ0 hD hratio hS hZ hThm3 hm S nk e2 η hcoup fun j =>
    quadcoup_conditions_iid (γ := γ j) (D := fun i => D i j) hd hβ (hγ j).1 (hγ j).2 ha0 ha hh hN S nk hnk hsum
      (hDlow j) e2 he0 he hη0 hη

/-- **`prop:quad`(a), design (II)** (stratified points, `N = h^{-a}`, `0 < a < a_strat`). -/
theorem prop_quad_a_strat [l.IsCountablyGenerated] {q : ℕ} {κ : Type*}
    {μT μhat : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1))} {μ : EuclideanSpace ℝ (Fin (q + 1))}
    (hμ0 : 0 < μ 0) {D : ι → Fin (q + 1) → ℝ} (hD : ∀ j, Tendsto (fun i => D i j) l atTop)
    (hratio : ∀ j, j ≠ 0 → Tendsto (fun i => D i j / D i 0) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin (q + 1))} {κχ : ℝ} {Ginv : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hS : ((μ 0 ^ 2 * κχ) • Ginv).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * κχ) • Ginv)) P')
    (hThm3 : TendstoInDistribution (fun i ω => sqrtDiag (D i) (μhat i ω - μ)) l Z P P')
    (hm : ∀ i, AEMeasurable (μT i) (P i))
    {β d a : ℝ} {γ : Fin (q + 1) → ℝ} (hd : 0 < d) (hβ : d < 2 * β) (hγ : ∀ j, 0 ≤ γ j ∧ γ j ≤ d / 2)
    (ha0 : 0 < a) (ha : a < aStrat β d) {h N δ : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hN : ∀ i, N i = h i ^ (-a))
    (S : ι → Finset κ) (nk : κ → ℝ) (hnk : ∀ i, ∀ k ∈ S i, 0 ≤ nk k) (hSN : ∀ i, ∀ k ∈ S i, nk k ≤ N i)
    (hsum : ∀ r : ℝ, 0 ≤ r → ∃ C, ∀ᶠ i in l, ∑ k ∈ S i, nk k ^ r ≤ C * N i ^ (r + d))
    (hDlow : ∀ j, ∃ c > 0, ∀ᶠ i in l, c * N i ^ (d - 2 * γ j) ≤ D i j)
    (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ : ∃ C, ∀ᶠ i in l, δ i ≤ C * h i ^ sQ β d *
      (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0))
    (e2 : ι → κ → ℝ) (he0 : ∀ i, ∀ k ∈ S i, 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ S i, e2 i k ≤ C * h i ^ d * (min 1 (h i ^ 2 * nk k ^ 2) + h i ^ 2 + δ i))
    (η : ι → ℝ) (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ d * (h i ^ 2 * N i ^ 2 + h i ^ 2 + δ i))
    (hcoup : (∀ j, Tendsto (fun i => D i j ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S i, nk k ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (D i j)⁻¹ * ∑ k ∈ S i, nk k ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      TendstoInProb P l (fun i ω => sqrtDiag (D i) (μT i ω - μhat i ω)) 0) :
    TendstoInDistribution (fun i ω => sqrtDiag (D i) (vartheta (μT i ω) - vartheta μ)) l
      (fun ω => (μ 0)⁻¹ • Z ω) P P' ∧
    HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (κχ • Ginv)) P' :=
  prop_quad_a_of_conditions hμ0 hD hratio hS hZ hThm3 hm S nk e2 η hcoup fun j =>
    quadcoup_conditions_strat (γ := γ j) (D := fun i => D i j) hd hβ (hγ j).1 (hγ j).2 ha0 ha hh hN S nk hnk
      hSN hsum (hDlow j) hδ0 hδ e2 he0 he hη0 hη

/-- **`cor:quad`(a)** (assembled; no nuisance coordinates, the jet is `τ` and one boundary coefficient `θ₁`).
Given the limit of `prop:quad`(a) (`hlimit`, from `prop_quad_a_iid` or `prop_quad_a_strat`), the equivalents
`D_{N,00} ∼ ½ d|B₁| (L/2π)^d N^d/d`, `D_{N,11} ∼ ½‖ẽ₁‖²(L/2π)^d log N` (`quad-eq:DN`), and the information asymptotics
`I^eff_n(τ) ∼ n/2`, `I^eff_n(θ₁) ∼ κ₁ log n` (`thm:gdlan`(a), `eff_info_equiv`), and `log(1/h)/log n → 1/d`:
the limit holds, `I^eff_n(τ)V_τ ∼ (2π)^d/(|D| eff χ |B₁|) · n/N^d`, and `I^eff_n(θ₁)V₁ → 1/(a eff χ)`. -/
theorem cor_quad_a {q : ℕ} {W : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1))} {Y : Ω' → EuclideanSpace ℝ (Fin (q + 1))}
    {law : Measure (EuclideanSpace ℝ (Fin (q + 1)))}
    (hlimit : TendstoInDistribution W l Y P P' ∧ HasLaw Y law P')
    {D0 D1 V0 V1 N n h Ieffτ Ieffθ : ι → ℝ} {d a L Dvol eff B1 e1 : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hB1 : 0 < B1) (he1 : 0 < e1) (hL : 0 < L) (hDvol : 0 < Dvol) (heff : 0 < eff)
    (hh : ∀ᶠ i in l, 0 < h i ∧ h i < 1) (hNh : ∀ i, N i = h i ^ (-a))
    (hD0 : D0 ~[l] fun i => 1 / 2 * (d * B1) * (L / (2 * π)) ^ d * N i ^ (d - 2 * 0) / (d - 2 * 0))
    (hD1 : D1 ~[l] fun i => 1 / 2 * e1 * (L / (2 * π)) ^ d * Real.log (N i))
    (hV0 : ∀ i, V0 i = L ^ d / (Dvol * eff) * 1 / D0 i) (hV1 : ∀ i, V1 i = L ^ d / (Dvol * eff) * 1 / D1 i)
    (hIτ : Ieffτ ~[l] fun i => n i / 2)
    (hIθ : Ieffθ ~[l] fun i => Dvol * e1 / (2 * d * (2 * π) ^ d) * Real.log (n i))
    (hlog : Tendsto (fun i => Real.log (1 / h i) / Real.log (n i)) l (𝓝 (1 / d)))
    (hnpos : ∀ᶠ i in l, 0 < Real.log (n i)) :
    (TendstoInDistribution W l Y P P' ∧ HasLaw Y law P') ∧
    (fun i => Ieffτ i * V0 i) ~[l] (fun i => (2 * π) ^ d / (Dvol * eff * B1) * (n i / N i ^ d)) ∧
    Tendsto (fun i => Ieffθ i * V1 i) l (𝓝 (1 / (a * eff))) := by
  have hNpos : ∀ᶠ i in l, 0 < N i := hh.mono fun i hi => by rw [hNh]; exact rpow_pos_of_pos hi.1 _
  refine ⟨hlimit, quad_b_tau hIτ (quad_V0 hd hB1 hL hDvol heff hNpos hD0 hV0), ?_⟩
  refine quad_b_theta hd hDvol heff he1 ha hIθ (quad_V_boundary ha he1 hL hDvol heff hh hNh hD1 hV1) hlog ?_
  filter_upwards [hnpos, hh] with i hi ⟨h0, h1⟩
  exact ⟨hi, Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)⟩

/-- `vᵀIv ≥ c∑v_a²J_a` at `v = e_j` gives `I_{jj} ≥ c J_j`. -/
lemma diag_ge_of_low {q : ℕ} {I : Matrix (Fin q) (Fin q) ℝ} {J : Fin q → ℝ} {c : ℝ}
    (hlow : ∀ v, c * ∑ a, v a ^ 2 * J a ≤ GaussianLean.Skeleton.LK.quad I v) (j : Fin q) : c * J j ≤ I j j := by
  have h2 := hlow (Pi.single j 1)
  have hs : ∑ b, (Pi.single j (1 : ℝ) : Fin q → ℝ) b ^ 2 * J b = J j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h3 : GaussianLean.Skeleton.LK.quad I (Pi.single j 1) = I j j := by
    simp [GaussianLean.Skeleton.LK.quad, Matrix.mulVec_single, single_dotProduct]
  rwa [hs, h3] at h2

/-- **`cor:quad`(b)** (assembled; coordinate of order `γ_j < d/2`). With `V_j ∼ K N^{-(d-2γ_j)}` (from
`prop:quad`(a), `quad_V_lt`): (1) every design: `(I_n)_{jj} ≤ C n^{1-2γ_j/d}` (`gd-cor:rates`(b)) gives
`(I_n)_{jj}V_j ≤ C' (n/N^d)^{1-2γ_j/d}` eventually; (2) design (II): the lower bound of `prop:quorders`
(`vᵀI_nv ≥ c∑v_a²J_a`, `I_{aa} ≤ C J_a`, `J_j ≥ c' n^{1-2γ_j/d}`) gives `I^eff_n(ϑ_j)V_j ≥ c'' (n/N^d)^{1-2γ_j/d}`
eventually. -/
theorem cor_quad_b {q : ℕ} {V N n : ι → ℝ} {I : ι → Matrix (Fin q) (Fin q) ℝ} {J : ι → Fin q → ℝ}
    {d γ K C₁ c C cJ : ℝ} (j : Fin q) (hd : 0 < d) (hK : 0 < K) (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hC : 0 < C)
    (hcJ : 0 < cJ) (hpos : ∀ᶠ i in l, 0 < n i ∧ 0 < N i)
    (hV : V ~[l] fun i => K * N i ^ (-(d - 2 * γ)))
    (hIup : ∀ᶠ i in l, I i j j ≤ C₁ * n i ^ (1 - 2 * γ / d))
    (hJ : ∀ i a, 0 < J i a)
    (hlow : ∀ i v, c * ∑ a, v a ^ 2 * J i a ≤ GaussianLean.Skeleton.LK.quad (I i) v)
    (hdiag : ∀ i a, I i a a ≤ C * J i a)
    (hJj : ∀ᶠ i in l, cJ * n i ^ (1 - 2 * γ / d) ≤ J i j) :
    (∀ᶠ i in l, I i j j * V i ≤ C₁ * (2 * K) * (n i / N i ^ d) ^ (1 - 2 * γ / d)) ∧
    (∀ᶠ i in l, c / C * (c * cJ) * (K / 2) * (n i / N i ^ d) ^ (1 - 2 * γ / d) ≤
      1 / (I i)⁻¹ j j * V i) := by
  have hf : ∀ᶠ i in l, 0 < N i ^ (-(d - 2 * γ)) := hpos.mono fun i hi => rpow_pos_of_pos hi.2 _
  have hb := bounds_of_isEquivalent hK hf hV
  constructor
  · filter_upwards [hpos, hb, hIup, hf] with i ⟨hn, hN⟩ ⟨hVl, hVu⟩ hIi hfi
    have hV0 : 0 ≤ V i := le_trans (by positivity) hVl
    exact quad_c_upper hn hN hd hV0 hC₁ hIi hVu
  · filter_upwards [hpos, hb, hJj, hf] with i ⟨hn, hN⟩ ⟨hVl, hVu⟩ hJi hfi
    have hdiagj : c * J i j ≤ I i j j := diag_ge_of_low (hlow i) j
    have heff := (eff_info_ge hc hC (hJ i) (hlow i) (hdiag i) j).2
    have hnp : 0 < n i ^ (1 - 2 * γ / d) := rpow_pos_of_pos hn _
    have hI1 : c / C * (c * cJ) * n i ^ (1 - 2 * γ / d) ≤ 1 / (I i)⁻¹ j j := by
      refine le_trans ?_ heff
      have : c * cJ * n i ^ (1 - 2 * γ / d) ≤ I i j j := by nlinarith
      calc c / C * (c * cJ) * n i ^ (1 - 2 * γ / d) = c / C * (c * cJ * n i ^ (1 - 2 * γ / d)) := by ring
        _ ≤ c / C * I i j j := mul_le_mul_of_nonneg_left this (div_pos hc hC).le
    have hI0 : 0 ≤ 1 / (I i)⁻¹ j j := le_trans (by positivity) hI1
    exact quad_c_lower hn hN hd (by positivity) hI0 hI1 hVl

end MLEJets.Quad
