import MLEJets.KLIdent
import MLEJets.Skeleton.Part2
import MLEJets.Bridge.IdentifyP2
import GaussianLean.GaussianMeasures.KLMap
import GaussianLean.Elementary.ScalarOrders

/-!
# `prop:nlkl` (Kullback–Leibler divergence with measurement error), conditional form

Paper: `supp/part2.tex`, Proposition `prop:nlkl` and its proof. The proof applies `prop:kl-ID`(a),(c) with
`R_p = r_ϑ ⊕ r_n`, `μ = μ^ε_T`, `Pₙ` the parameter set and `Qₙ = Q_{Nₙ}(ϑ)`. Lean assembles it from the library:

* **(ID1) by (c)**: `kl_ID_c` (`MLEJets.KLIdent`, from `cor_kl_int`) applied to the test vectors of the proof of
  `prop:nlorders` (input `P2NlKLTestVec`: the hypotheses of `prop:kl-ID`(c) with `κ_Uϖ⁻¹ ≥ c`, `ε_W ≤ C`, the bound on
  `E_lat + 8(1+C_W²)²E_diag`, the lower bound `∫_{|ω|≤K'} r² ≥ c₁Q - C₁` of `ass:nlglobal`, and `ϖ#𝒦' ≤ N'ₙ`), then
  lowered to the constant `κ₀` by `id1_floor`;
* **(a) with noise**: `kl_ID_a_matrix` (noise inequality of `lem:kl-main`(c) proved, `kl_main_noise_blocks`), with
  (ID2) `∫r²dμ ≤ C(Q+1)` (`lem:gdhs`(d)) and `μ(ℝ^d) = o(n)` (`lem:nlmass`), `N' = o(n)`;
* **the orders** (`thm:part2`(a)(i), `prop:nlorders`, `prop:nlnoise`): `Δ_{aa}^{-2} ≍ ∫_{|ω|≤Nₙ}m_a²`,
  `Δ_{εε}^{-2} ≍ n`, `|r_n| ≍ |σ_ε² - σ_{ε,0}²|` give `Q + n r_n² ≥ c|u|²` (`nlkl_orders`);
* **the divergences**: `kl_ID_klDiv` (`lem:kl-main`(a), `klDiv_multivariateGaussian_comparable`) with the spectrum of
  `I + E_p` in `[c₀,C₀]` (input `P2NlKLSpec`), transported to the laws of the data by `GaussianLean.klDiv_map_ofLp`.

Main results: `P2_prop_nlkl` (both divergences `≥ c|u|² - C`, i.e. (K) = `ass:identeps` on `U`),
`P2_prop_nlkl_covAt` (the same for a model identified by `P2IsCovAt`), and `P2_hypNlKL_of` (the skeleton's named
hypothesis `HypNlKL` discharged from these inputs).

Remaining named inputs (paper statements, not formalized here): `P2NlKLTestVec` (Constructions 2/4 of
`prop:nlorders`, `lem:tv-close`(a), `lem:tv-sum`(b),(c) as `TvSumBC`, `ass:nlglobal` at `K'`), `P2NlKLSpec` (trace
representation of `sec:lk-setting` at the parameter, spectrum of `1+R_p` in `[c₀,C₀]` by `ass:nlglobal`), the (ID2)
bounds (`lem:gdhs`(d), `lem:nlmass`) and the orders (`prop:nlorders`, `thm:part2`(a)(i), `prop:nlnoise`).
-/

namespace GaussianLean.R1

open Matrix Filter Topology MeasureTheory ProbabilityTheory GaussianLean.Skeleton

set_option linter.unusedSectionVars false

-- `id1_floor`, `nlkl_orders`: in the library (`GaussianLean.Elementary.ScalarOrders`, round 17b).

/-! ## Named inputs of the proof -/

section Inputs

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Named input: the hypotheses of `prop:kl-ID`(c) in the proof of `prop:nlkl`** ("(ID1) by (c)"). At one parameter
value (`Π` the projection onto `V`, `r_ϑ = c_τ + g_ϑ` with field part `g_p = gp`, `c_p = cp`,
`Q = Q_{Nₙ}(ϑ)`): the test vectors of the proof of `prop:nlorders` with `M = 1` (structure of `lem:tv-generic`,
`‖G̃‖_op ≤ γ̃`, `γ̃ ≥ 1`, `ε_W ≤ C_W`), `lem:tv-sum`(b),(c) (`TvSumBC`, band integral `Iint = ∫_{ρ≤|ω|≤K'} r_ϑ²`), the
bound `E_lat + 8(1+C_W²)²E_diag ≤ ½c₁Q + C₁` (power envelopes, `lem:tv-close`(a), the cross and boundary terms of
`c_τ`), `½κ_Uϖ⁻¹ ≥ κ₀`, `Iint ≥ c₁Q - C₁` (`ass:nlglobal` at `K' ≥ cNₙ`, the low band `o(Q)`), and
`C_W'·ϖ#𝒦' ≤ C₂N'` (`ϖ#𝒦' ≤ CNₙ^d`). Not formalized (Fourier construction, `sec:tv-taper`). -/
def P2NlKLTestVec (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (gp : Matrix α α ℝ) (cp Q N' κ₀ c₁ C₁ C₂ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (r : K → ℝ) (u ut : K → α → ℝ) (w : K → β → ℝ) (εW εU γt : ℝ) (gval : K → ℝ)
    (ϖ Iint Elat Ediag CW : ℝ),
    (∀ k, 0 < r k) ∧ (∀ k, r k ≤ 1) ∧ (∀ k, u k ⬝ᵥ u k = 1) ∧
    (∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1) ∧
    (∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k)) ∧
    (∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2) ∧
    0 ≤ εW ∧ 0 ≤ εU ∧ 1 ≤ γt ∧
    (∀ c : K → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2) ∧
    (∀ c : K → ℝ, (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2) ∧
    0 < ϖ ∧ TvSumBC ϖ (fun k => u k ⬝ᵥ (gp *ᵥ u k)) gval (fun k => cp + gval k) Iint Elat Ediag ∧
    εW ≤ CW ∧ Elat + 8 * (1 + CW ^ 2) ^ 2 * Ediag ≤ c₁ * Q / 2 + C₁ ∧
    κ₀ ≤ 1 / 2 * kappaU εW εU γt * ϖ⁻¹ ∧ c₁ * Q - C₁ ≤ Iint ∧
    (4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 / ϖ) * (ϖ * Fintype.card K) ≤ C₂ * N'

/-- **(ID1) from the named input** (`kl_ID_c`, then `id1_floor`): with `B = c₁Q - C₁` and the constant `κ₀`,
`κ₀(B - ½c₁Q - C₁) - C₂N'r_n² ≤ tr(E_p²)`. -/
theorem id1_of_testVec (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : Pi * Pi = Pi) (hPt : Piᵀ = Pi)
    (gp : Matrix α α ℝ) (hgp : gpᵀ = gp) {cp Q N' κ₀ c₁ C₁ C₂ : ℝ} (hκ₀ : 0 ≤ κ₀) (hC₂ : 0 ≤ C₂) (hN' : 0 ≤ N') (rn : ℝ)
    (h : P2NlKLTestVec Pi gp cp Q N' κ₀ c₁ C₁ C₂) :
    κ₀ * (c₁ * Q - C₁ - c₁ * Q / 2 - C₁) - C₂ * N' * rn ^ 2 ≤
      (Pi * symbolR gp cp rn * Pi * (Pi * symbolR gp cp rn * Pi)).trace := by
  obtain ⟨K, _, r, u, ut, w, εW, εU, γt, gval, ϖ, Iint, Elat, Ediag, CW, hr0, hr1, hu, hU, hV, hW, hεW, hεU, hγt,
    hGt, hUt, hϖ, hTv, hCW, hE, hκ, hI, hC⟩ := h
  have hc := kl_ID_c Pi hP hPt gp hgp cp rn r u ut w εW εU γt hr0 hr1 hu hU hV hW hεW hεU hγt hGt hUt gval ϖ Iint
    Elat Ediag hϖ hTv hCW hE
  have hT : 0 ≤ (Pi * symbolR gp cp rn * Pi * (Pi * symbolR gp cp rn * Pi)).trace :=
    trace_compress_sq_nonneg Pi _ hPt (symbolR_transpose gp hgp cp rn)
  have hrr : (4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 / ϖ) * (ϖ * Fintype.card K) * rn ^ 2 ≤ C₂ * N' * rn ^ 2 :=
    mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  refine id1_floor hT hκ hκ₀ (X := Iint - c₁ * Q / 2 - C₁) (by linarith) (by positivity) ?_
  linarith

end Inputs

/-- **Named input: the spectrum of `I + E_p` and the trace representation** (`sec:lk-setting`, `lem:kl-main`(a)): an
invertible `B` with `BΣ₀Bᵀ = I`, `BΣ_pBᵀ = diag λ`, `λᵢ ∈ [c₀,C₀]` (because `1 + R_p ∈ [c₀,C₀]` by `ass:nlglobal`), and
`∑(λᵢ-1)² = T`, `T = tr(E_p²)` the trace of the representation. -/
def P2NlKLSpec {N : ℕ} (S₀ S₁ : Matrix (Fin N) (Fin N) ℝ) (c₀ C₀ T : ℝ) : Prop :=
  ∃ (B : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ), IsUnit B ∧ B * S₀ * Bᵀ = 1 ∧ B * S₁ * Bᵀ = diagonal lam ∧
    (∀ i, c₀ ≤ lam i ∧ lam i ≤ C₀) ∧ ∑ i, (lam i - 1) ^ 2 = T

/-! ## `prop:nlkl` -/

variable {q r : ℕ}

/-- **`prop:nlkl`** (class 2, relative to the named inputs listed in the module doc). For a Part 2 model whose law at
`(ϑ₀ + Δₙu, η₀)` is `N(0, Σₙ(u))` (`hPn`, `Σₙ(u)` positive definite), with the representation `Πₙ`,
`R_u = (c_τ + g_u) ⊕ r_n(u)` (`n = tr Πₙ`, `μ(ℝ^d) = tr(Πₙ(1⊕0)Πₙ)`, `∫r²dμ = tr(Πₙ(r²⊕0)Πₙ)`), the hypotheses of
`prop:kl-ID`(c) (`P2NlKLTestVec`), (ID2), the spectrum bounds (`P2NlKLSpec`) and the orders of `Δₙ`: there are `c, C`
with both Kullback–Leibler divergences between the laws of the noisy data at `ϑ₀ + Δₙu` and at `ϑ₀` at least
`c|u|² - C` for large `n`, uniformly on `Uₙ`. Hence Assumption `ass:identeps` (`P2IdentEps`) holds. -/
theorem P2_prop_nlkl (M : P2Model q r) (U : ℕ → Set (P2Vec q))
    (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (hpd : ∀ n u, (Sig n u).PosDef)
    (hPn : ∀ n u, M.Pn n u M.η0 = (multivariateGaussian 0 (Sig n u)).map WithLp.ofLp)
    (a b : ℕ → ℕ) (Pi : ∀ k, Matrix (Fin (a k) ⊕ Fin (b k)) (Fin (a k) ⊕ Fin (b k)) ℝ)
    (hPi : ∀ k, Pi k * Pi k = Pi k) (hPit : ∀ k, (Pi k)ᵀ = Pi k) (hn : ∀ k, 0 < (Pi k).trace)
    (gp : ∀ k, P2Vec q → Matrix (Fin (a k)) (Fin (a k)) ℝ) (hgp : ∀ k u, (gp k u)ᵀ = gp k u)
    (cp rn : ℕ → P2Vec q → ℝ)
    -- spectrum of `I + E_p` and trace representation
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hspec : ∀ᶠ k in atTop, ∀ u ∈ U k, P2NlKLSpec (Sig k 0) (Sig k u) c₀ C₀
      ((Pi k * symbolR (β := Fin (b k)) (gp k u) (cp k u) (rn k u) * Pi k) *
        (Pi k * symbolR (β := Fin (b k)) (gp k u) (cp k u) (rn k u) * Pi k)).trace)
    -- (ID1) by (c)
    (Q : ℕ → P2Vec q → ℝ) (N' : ℕ → ℝ) {κ₀ c₁ C₁ C₂ C₃ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 < C₃) (hN'0 : ∀ k, 0 ≤ N' k)
    (htv : ∀ᶠ k in atTop, ∀ u ∈ U k,
      P2NlKLTestVec (Pi k) (gp k u) (cp k u) (Q k u) (N' k) κ₀ c₁ C₁ C₂)
    -- (ID2): `lem:gdhs`(d), `lem:nlmass`, `ϖ#𝒦' = o(n)`
    (hI : ∀ᶠ k in atTop, ∀ u ∈ U k,
      (Pi k * fromBlocks ((cp k u • 1 + gp k u) * (cp k u • 1 + gp k u)) 0 0 0 * Pi k).trace ≤ C₃ * (Q k u + 1))
    (hNo : Tendsto (fun k => (Pi k * fromBlocks 1 0 0 0 * Pi k).trace / (Pi k).trace) atTop (𝓝 0))
    (hN'o : Tendsto (fun k => N' k / (Pi k).trace) atTop (𝓝 0))
    -- the orders (`thm:part2`(a)(i), `prop:nlorders`, `prop:nlnoise`)
    (e : Fin q) (menv : ℕ → Fin q → ℝ) {cΔ cr : ℝ} (hcΔ : 0 < cΔ) (hcr : 0 < cr)
    (hQ : ∀ k u, Q k u = ∑ a ∈ Finset.univ.erase e, (M.Δ k a * u a) ^ 2 * menv k a)
    (hΔa : ∀ᶠ k in atTop, ∀ a, a ≠ e → cΔ ≤ M.Δ k a ^ 2 * menv k a)
    (hΔe : ∀ᶠ k in atTop, cΔ ≤ M.Δ k e ^ 2 * (Pi k).trace)
    (hrn : ∀ᶠ k in atTop, ∀ u ∈ U k, cr * |M.Δ k e * u e| ≤ |rn k u|) :
    P2IdentEps M U := by
  -- Step 1: `prop:kl-ID`(a) with noise, matrix form
  have hQ0 : ∀ᶠ k in atTop, ∀ u, 0 ≤ Q k u := by
    filter_upwards [hΔa] with k hk u
    rw [hQ]
    refine Finset.sum_nonneg fun a ha => ?_
    have := hk a (Finset.ne_of_mem_erase ha)
    rw [mul_pow, mul_comm (M.Δ k a ^ 2), mul_assoc]
    exact mul_nonneg (sq_nonneg _) (hcΔ.le.trans this)
  obtain ⟨c, hc, C, hA⟩ := kl_ID_a_matrix (P := U) Pi hPi hPit hn (fun k u => cp k u • 1 + gp k u)
    (fun k u => by simp [transpose_add, hgp]) rn (Q := Q) (B := fun k u => c₁ * Q k u - C₁)
    (κ := fun _ _ => κ₀) (N' := N') hκ₀ hc₁ hC₂ hC₃ hN'0 hNo hN'o (by
      filter_upwards [hQ0, htv, hI] with k hQk htvk hIk u hu
      exact ⟨hQk u, le_rfl, le_rfl,
        id1_of_testVec (Pi k) (hPi k) (hPit k) (gp k u) (hgp k u) hκ₀.le hC₂ (hN'0 k) (rn k u) (htvk u hu), hIk u hu⟩)
  -- Step 2: the divergences, with the orders
  set m := (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2)
  have hm : 0 < m := by
    have : 0 < (Real.sqrt C₀ + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  set co := min cΔ (cr ^ 2 * cΔ)
  refine ⟨m * c * co, m * C, by positivity, ?_⟩
  filter_upwards [hA, hspec, hΔa, hΔe, hrn] with k hAk hsk hΔak hΔek hrnk u hu
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ := hsk u hu
  have hT : c * (Q k u + (Pi k).trace * rn k u ^ 2) - C ≤ ∑ i, (lam i - 1) ^ 2 := by
    rw [hsum]; have := hAk u hu; simp only [symbolR]; linarith
  obtain ⟨h1, h2⟩ := kl_ID_klDiv (Sig k 0) (Sig k u) B (hpd k 0) (hpd k u) hB lam hc₀ hlam hB0 hB1 hT
  have hord := nlkl_orders e u (M.Δ k) (menv k) hcr hcΔ hΔak hΔek (hrnk u hu)
  rw [← hQ] at hord
  have hY : m * c * co * ‖u‖ ^ 2 - m * C ≤ m * c * (Q k u + (Pi k).trace * rn k u ^ 2) - m * C := by
    have : m * c * (co * ‖u‖ ^ 2) ≤ m * c * (Q k u + (Pi k).trace * rn k u ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [hPn k u, hPn k 0, klDiv_map_ofLp, klDiv_map_ofLp]
  exact ⟨ENNReal.ofReal_le_of_le_toReal (hY.trans h1), ENNReal.ofReal_le_of_le_toReal (hY.trans h2)⟩

/-- **`prop:nlkl` for a model identified by `P2IsCovAt`** (the paper's Gaussian model at `η₀`). -/
theorem P2_prop_nlkl_covAt (M : P2Model q r) (U : ℕ → Set (P2Vec q))
    {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hcov : MLEJets.Bridge.P2IsCovAt M Sig dSig)
    (a b : ℕ → ℕ) (Pi : ∀ k, Matrix (Fin (a k) ⊕ Fin (b k)) (Fin (a k) ⊕ Fin (b k)) ℝ)
    (hPi : ∀ k, Pi k * Pi k = Pi k) (hPit : ∀ k, (Pi k)ᵀ = Pi k) (hn : ∀ k, 0 < (Pi k).trace)
    (gp : ∀ k, P2Vec q → Matrix (Fin (a k)) (Fin (a k)) ℝ) (hgp : ∀ k u, (gp k u)ᵀ = gp k u)
    (cp rn : ℕ → P2Vec q → ℝ) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hspec : ∀ᶠ k in atTop, ∀ u ∈ U k, P2NlKLSpec (Sig k 0) (Sig k u) c₀ C₀
      ((Pi k * symbolR (β := Fin (b k)) (gp k u) (cp k u) (rn k u) * Pi k) *
        (Pi k * symbolR (β := Fin (b k)) (gp k u) (cp k u) (rn k u) * Pi k)).trace)
    (Q : ℕ → P2Vec q → ℝ) (N' : ℕ → ℝ) {κ₀ c₁ C₁ C₂ C₃ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 < C₃) (hN'0 : ∀ k, 0 ≤ N' k)
    (htv : ∀ᶠ k in atTop, ∀ u ∈ U k,
      P2NlKLTestVec (Pi k) (gp k u) (cp k u) (Q k u) (N' k) κ₀ c₁ C₁ C₂)
    (hI : ∀ᶠ k in atTop, ∀ u ∈ U k,
      (Pi k * fromBlocks ((cp k u • 1 + gp k u) * (cp k u • 1 + gp k u)) 0 0 0 * Pi k).trace ≤ C₃ * (Q k u + 1))
    (hNo : Tendsto (fun k => (Pi k * fromBlocks 1 0 0 0 * Pi k).trace / (Pi k).trace) atTop (𝓝 0))
    (hN'o : Tendsto (fun k => N' k / (Pi k).trace) atTop (𝓝 0))
    (e : Fin q) (menv : ℕ → Fin q → ℝ) {cΔ cr : ℝ} (hcΔ : 0 < cΔ) (hcr : 0 < cr)
    (hQ : ∀ k u, Q k u = ∑ a ∈ Finset.univ.erase e, (M.Δ k a * u a) ^ 2 * menv k a)
    (hΔa : ∀ᶠ k in atTop, ∀ a, a ≠ e → cΔ ≤ M.Δ k a ^ 2 * menv k a)
    (hΔe : ∀ᶠ k in atTop, cΔ ≤ M.Δ k e ^ 2 * (Pi k).trace)
    (hrn : ∀ᶠ k in atTop, ∀ u ∈ U k, cr * |M.Δ k e * u e| ≤ |rn k u|) :
    P2IdentEps M U :=
  P2_prop_nlkl M U Sig hcov.Sig_pd hcov.Pn_eq a b Pi hPi hPit hn gp hgp cp rn hc₀ hspec Q N' hκ₀ hc₁ hC₂ hC₃ hN'0
    htv hI hNo hN'o e menv hcΔ hcr hQ hΔa hΔe hrn

/-- **The skeleton's named hypothesis `HypNlKL` discharged** (`prop:nlkl`): if, under `AssStd`, `nondeg`, the design
hypothesis and `ass:nlglobal`, the inputs of `P2_prop_nlkl` are available (`hin`, any proof of `P2IdentEps M U`
assembled from them, e.g. `P2_prop_nlkl`), then `HypNlKL U` holds. -/
theorem P2_hypNlKL_of {M : P2Model q r} (D : P2Design M) (U : ℕ → Set (P2Vec q))
    (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (hin : D.AssStd → D.nondeg → (D.fill ∨ D.locreg) → D.nlglobal →
      (∀ n u, (Sig n u).PosDef) ∧ (∀ n u, M.Pn n u M.η0 = (multivariateGaussian 0 (Sig n u)).map WithLp.ofLp) ∧
      ∃ (a b : ℕ → ℕ) (Pi : ∀ k, Matrix (Fin (a k) ⊕ Fin (b k)) (Fin (a k) ⊕ Fin (b k)) ℝ)
        (gp : ∀ k, P2Vec q → Matrix (Fin (a k)) (Fin (a k)) ℝ) (cp rn Q : ℕ → P2Vec q → ℝ) (N' : ℕ → ℝ)
        (e : Fin q) (menv : ℕ → Fin q → ℝ) (c₀ C₀ κ₀ c₁ C₁ C₂ C₃ cΔ cr : ℝ),
        (∀ k, Pi k * Pi k = Pi k) ∧ (∀ k, (Pi k)ᵀ = Pi k) ∧ (∀ k, 0 < (Pi k).trace) ∧
        (∀ k u, (gp k u)ᵀ = gp k u) ∧ 0 < c₀ ∧
        (∀ᶠ k in atTop, ∀ u ∈ U k, P2NlKLSpec (Sig k 0) (Sig k u) c₀ C₀
          ((Pi k * symbolR (β := Fin (b k)) (gp k u) (cp k u) (rn k u) * Pi k) *
            (Pi k * symbolR (β := Fin (b k)) (gp k u) (cp k u) (rn k u) * Pi k)).trace) ∧
        0 < κ₀ ∧ 0 < c₁ ∧ 0 ≤ C₂ ∧ 0 < C₃ ∧ (∀ k, 0 ≤ N' k) ∧
        (∀ᶠ k in atTop, ∀ u ∈ U k,
          P2NlKLTestVec (Pi k) (gp k u) (cp k u) (Q k u) (N' k) κ₀ c₁ C₁ C₂) ∧
        (∀ᶠ k in atTop, ∀ u ∈ U k, (Pi k * fromBlocks ((cp k u • 1 + gp k u) * (cp k u • 1 + gp k u)) 0 0 0 *
          Pi k).trace ≤ C₃ * (Q k u + 1)) ∧
        Tendsto (fun k => (Pi k * fromBlocks 1 0 0 0 * Pi k).trace / (Pi k).trace) atTop (𝓝 0) ∧
        Tendsto (fun k => N' k / (Pi k).trace) atTop (𝓝 0) ∧
        0 < cΔ ∧ 0 < cr ∧
        (∀ k u, Q k u = ∑ a ∈ Finset.univ.erase e, (M.Δ k a * u a) ^ 2 * menv k a) ∧
        (∀ᶠ k in atTop, ∀ a, a ≠ e → cΔ ≤ M.Δ k a ^ 2 * menv k a) ∧
        (∀ᶠ k in atTop, cΔ ≤ M.Δ k e ^ 2 * (Pi k).trace) ∧
        (∀ᶠ k in atTop, ∀ u ∈ U k, cr * |M.Δ k e * u e| ≤ |rn k u|)) :
    D.HypNlKL U := by
  intro hS hnd hdes hg
  obtain ⟨hpd, hPn, a, b, Pi, gp, cp, rn, Q, N', e, menv, c₀, C₀, κ₀, c₁, C₁, C₂, C₃, cΔ, cr, hPi, hPit, hn, hgp,
    hc₀, hspec, hκ₀, hc₁, hC₂, hC₃, hN'0, htv, hI, hNo, hN'o, hcΔ, hcr, hQ, hΔa, hΔe, hrn⟩ := hin hS hnd hdes hg
  exact P2_prop_nlkl M U Sig hpd hPn a b Pi hPi hPit hn gp hgp cp rn hc₀ hspec Q N' hκ₀ hc₁ hC₂ hC₃ hN'0 htv hI
    hNo hN'o e menv hcΔ hcr hQ hΔa hΔe hrn

end GaussianLean.R1
