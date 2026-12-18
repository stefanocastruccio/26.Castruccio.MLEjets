import MLEJets.NlNoiseBoundary
import GaussianLean.Matrices.GramLinearTerm
import GaussianLean.Matrices.TraceInvLimit
import GaussianLean.Lattice.RiemannCells

/-!
# Part 1: `gd-thm:lower` (lower bound for designs without large gaps) and `prop:gdpattern`

Paper: `notes/design/lower.tex`, Theorem `thm:lower` (`gd-thm:lower` in the supplement), with its proof (Steps 1–5);
`supp/part1.tex`, Proposition `prop:gdpattern` ("The constant of a periodic pattern") with its proof.

## `gd-thm:lower`
* `lower_step4`, `lower_step4_gram`: the step *Efficient information* (Step 4) for one `n`: from the Gram condition of
  `ass:boundary` (`‖∑x_jw_j‖² ≥ 2c₁|x|²` for `w_j = s_j/b_j(K)`), `|⟪s_J, w_j⟫| ≤ ε‖s_J‖` (`ε_j → 0`), the band
  bound for `∫_{ρ≤|ω|≤K}s_v²`, `E_lat ≤ δ(log K + |x|²)` and Step 3 (`E_diag ≤ q{CR² + (Cτ_R²+δ)log K + (Cτ_R²+δ)|x|²}`):
  `(1-η)(I_v - E_lat) - η⁻¹E_diag ≥ (1-η)(1-δ)∫s_J² - qη⁻¹(CR² + Cτ_R²log K) - (2+q/η)δ log K`, uniformly over
  `v` with `v_J = 1` (library step `GaussianLean.norm_add_sum_sq_ge`).
* `gd_thm_lower`: the theorem, `liminf I^eff_{T_n}(θ_J)/log n ≥ |D|A|S^{d-1}|/{2d(2π)^d}` in the form: for every
  `ε > 0`, eventually `wᵀI_nw ≥ (1-ε)X∞A'/d·log n` for all `w` with `w_J = 1`, hence for `P2effInfo I_n J`
  (`= {(I_n⁻¹)_{JJ}}⁻¹` for positive definite `I_n`). Steps 4 and 5 (the order of limits `n → ∞`, `R → ∞`, `η → 0`,
  `m → ∞`, `χ ↑ 1_D`) are proved; the named input `LowerStepInputs` collects, for each degree `m`, taper `χ_j`, `η`
  and `R`, the outputs of the reduction to `T'`, Steps 1–3 and `ass:design`.

* `P2_nlboundary_known_of_steps`, `P2_prop_nlboundary_covAt_steps`: `prop:nlboundary` with the input `hpb`
  (which contained the step *Efficient information* of `gd-thm:lower`) and `hlK` replaced by `LowerStepInputs` on the
  jet span (Construction 2 at `K' = M^{-1}h^{-d/(2β)}`, `M = m+1`, loss `C_mM^{-β}`).

## `prop:gdpattern`
* `prop_gdpattern`: `n^{-(1-(γ_j+γ_k)/d)}J^per_{h,jk} → κ_{jk}`, from the substitution `ω = w/h` (Mathlib
  `setIntegral_comp_smul_of_pos`), the scaling `tr((aA)⁻¹(bB)(aA)⁻¹(cC)) = (bc/a²)tr(A⁻¹BA⁻¹C)`, continuity of the
  inverse at `G∞(w)` (`GaussianLean.tendsto_trace_inv_mul`), dominated convergence with the dominating function
  `C|w|^{-(γ_j+γ_k)}`, integrable on the bounded cell as `γ_j + γ_k < d` (`GaussianLean.integrableOn_rpow_neg_norm`),
  and `h^{-d} = n/|D|{1+o(1)}`. Named inputs: the lattice-sum limits `G_h(w/h) = c_fh^{2β}{G∞(w)+o(1)}`,
  `∂_jG_h(w/h) = c_fh^{2β+γ_j}{M_{∞,j}(w)+o(1)}` for `w ≠ 0` in `C_Λ`, `det G∞(w) ≠ 0`, and the compression bound
  `|tr(G_h⁻¹∂_jG_hG_h⁻¹∂_kG_h)| ≤ Ch^{γ_j+γ_k}|w|^{-(γ_j+γ_k)}`.
* `prop_gdpattern_info`: the statement for `I_h`, from `Δ_h(I_h - J^per_h)Δ_h → 0` (`thm:gdperiodic`) and the limits of
  the diagonal entries.
-/

namespace MLEJets.Part1Lower

noncomputable section

open Filter Topology Matrix MeasureTheory Metric
open scoped InnerProductSpace

/-! ## `gd-thm:lower` -/

/-- **Step 4, arithmetic** (one `n`): with `I_v ≥ (1-δ)S + c₁|x|² - δ(L+|x|²)`, `E_lat ≤ δ(L+|x|²)`,
`E_diag ≤ q{CR + (T+δ)L + (T+δ)|x|²}` and `q(T+δ)/η ≤ (1-η)(c₁-2δ)` (the choice of `R`, then `n` large):
`(1-η)(I_v - E_lat) - η⁻¹E_diag ≥ (1-η)(1-δ)S - qη⁻¹(CR + TL) - (2+q/η)δL`. -/
theorem lower_step4 {S L c₁ η T δ Iv Elat Ediag X2 CR qc : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ)
    (hX2 : 0 ≤ X2) (hL : 0 ≤ L) (_hqc : 0 ≤ qc)
    (hI : (1 - δ) * S + c₁ * X2 - δ * (L + X2) ≤ Iv)
    (hlat : Elat ≤ δ * (L + X2))
    (hdiag : Ediag ≤ qc * (CR + (T + δ) * L + (T + δ) * X2))
    (habs : qc * (T + δ) / η ≤ (1 - η) * (c₁ - 2 * δ)) :
    (1 - η) * (1 - δ) * S - qc / η * (CR + T * L) - (2 + qc / η) * δ * L ≤
      (1 - η) * (Iv - Elat) - η⁻¹ * Ediag := by
  have hk : (1 - δ) * S + (c₁ - 2 * δ) * X2 - 2 * δ * L ≤ Iv - Elat := by linarith
  have h1 := mul_le_mul_of_nonneg_left hk (show 0 ≤ 1 - η by linarith)
  have h2 : η⁻¹ * Ediag ≤ qc / η * (CR + T * L) + qc / η * δ * L + qc * (T + δ) / η * X2 := by
    have := mul_le_mul_of_nonneg_left hdiag (inv_nonneg.2 hη0.le)
    have e : η⁻¹ * (qc * (CR + (T + δ) * L + (T + δ) * X2)) =
        qc / η * (CR + T * L) + qc / η * δ * L + qc * (T + δ) / η * X2 := by
      field_simp; ring
    linarith
  have h3 : qc * (T + δ) / η * X2 ≤ (1 - η) * (c₁ - 2 * δ) * X2 := mul_le_mul_of_nonneg_right habs hX2
  have h4 : (1 - η) * (2 * δ * L) ≤ 2 * δ * L := by nlinarith [mul_nonneg hδ hL]
  linarith

/-- **Step 4 with the Gram condition** (one `n`): `s_J`, `w_j = s_j/b_j(K)` in a real inner product space
(`L²({1 ≤ |ω| ≤ K})`), `‖∑x_jw_j‖² ≥ 2c₁|x|²`, `|⟪s_J, w_j⟫| ≤ ε‖s_J‖`, `ε ≤ δ`, `#{j}·ε²/c₁ ≤ δ`; the band bound
`I_v = ∫_{ρ≤|ω|≤K}s_v² ≥ ‖s_J + ∑x_jw_j‖² - ε(L + |x|²)`; `E_lat`, `E_diag` and the choice of `R` as in
`lower_step4`. -/
theorem lower_step4_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
    (sJ : H) (w : ι → H) {c₁ : ℝ} (hc₁ : 0 < c₁) (hG : ∀ x : ι → ℝ, 2 * c₁ * (x ⬝ᵥ x) ≤ ‖∑ i, x i • w i‖ ^ 2)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ i, |⟪sJ, w i⟫_ℝ| ≤ ε * ‖sJ‖) (hεδ : ε ≤ δ)
    (hεδ2 : Fintype.card ι * ε ^ 2 / c₁ ≤ δ) (x : ι → ℝ) {η T Iv Elat Ediag L CR qc : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hL : 0 ≤ L) (hqc : 0 ≤ qc)
    (hIv : ‖sJ + ∑ i, x i • w i‖ ^ 2 - ε * (L + x ⬝ᵥ x) ≤ Iv)
    (hlat : Elat ≤ δ * (L + x ⬝ᵥ x))
    (hdiag : Ediag ≤ qc * (CR + (T + δ) * L + (T + δ) * (x ⬝ᵥ x)))
    (habs : qc * (T + δ) / η ≤ (1 - η) * (c₁ - 2 * δ)) :
    (1 - η) * (1 - δ) * ‖sJ‖ ^ 2 - qc / η * (CR + T * L) - (2 + qc / η) * δ * L ≤
      (1 - η) * (Iv - Elat) - η⁻¹ * Ediag := by
  have hX2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hδ : 0 ≤ δ := hε0.trans hεδ
  have hg := GaussianLean.norm_add_sum_sq_ge sJ w hc₁ (fun _ => ε) hG hε x
  have hee : ((fun _ => ε) ⬝ᵥ (fun _ : ι => ε)) = Fintype.card ι * ε ^ 2 := by
    simp [dotProduct, sq]
  rw [hee] at hg
  have hS : (1 - δ) * ‖sJ‖ ^ 2 ≤ (1 - Fintype.card ι * ε ^ 2 / c₁) * ‖sJ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hεL : ε * (L + x ⬝ᵥ x) ≤ δ * (L + x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hεδ (by positivity)
  exact lower_step4 hη0 hη1 hδ hX2 hL hqc (by linarith) hlat hdiag habs

/-- Coordinates `x_j = v_jb_j(K)` of a direction `v`, `j ≠ J`. -/
def xco {q : ℕ} {J : Fin q} (b : Fin q → ℝ) (v : Fin q → ℝ) : {i : Fin q // i ≠ J} → ℝ := fun i => v i * b i

/-- **Named input of `gd-thm:lower`** at a fixed degree `m` (`a = a_m = 2d/(m+1+d)`), taper `χ_j`
(`X_j = ∫χ_j²/{2(2π)^d sup χ_j²}`), `η` and `R` (`CR = CR²`, `T = Cτ_R²`), with `q` coordinates (`qc = q`):
there are `o → 0`, `L = log K` (`K = h^{-1+a}`), `s_J`, `w_j = s_j/b_j(K)` (in `H = L²`), `b_j(K)`, and for each
direction `v` the band integral `I_v = ∫_{ρ≤|ω|≤K}s_v²` and the errors `E_lat`, `E_diag` of `lem:tv-sum`(b),(c), such
that eventually:
* `L ≥ (1-a)(1/d - o)log n` (`ass:design`: `log(1/h) ≥ (1/d - o(1))log n`);
* `‖s_J‖² = ∫_{1≤|ω|≤K}s_J² ≥ (A' - o)L` (`|ω|^ds_J² → A`, `A' = A|S^{d-1}|`);
* the Gram condition of `ass:boundary` (`λ_min ≥ 2c₁`) and `|⟪s_J, w_j⟫| ≤ o‖s_J‖` (`ε_j → 0`);
* for `v_J = 1` with `x_j = v_jb_j(K)`: the band `1 ≤ |ω| ≤ ρ` costs at most `o(L + |x|²)`; `E_lat ≤ o(L + |x|²)`;
  Step 3: `E_diag ≤ q{CR + (T+o)L + (T+o)|x|²}`; and Steps 1–2 with the reduction to `T'` and `lem:tv-sum`(d):
  `vᵀI_nv ≥ X_j(1-o){(1-η)(I_v - E_lat) - η⁻¹E_diag}` (`κ_Uϖ⁻¹ ≥ 2X_j(1-o(1))` by `gram_op_asymp`,
  `close_b_tv`, `kappaU_ratio_ge`; `vᵀI_{T'}v = ½tr(ΠS_vΠS_v)`; `I_{T_n} ⪰ I_{T'}`). -/
def LowerStepInputs {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : Set (Fin q → ℝ)) (d a a' ℓ Xj A' c₁ qc CR T η : ℝ) : Prop :=
  ∃ (o L : ℕ → ℝ) (sJ : ℕ → H) (w : ℕ → {i : Fin q // i ≠ J} → H) (b : ℕ → Fin q → ℝ)
      (Iv Elat Ediag : ℕ → (Fin q → ℝ) → ℝ), Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
    (1 - a) * (1 / d - o n) * Real.log n - ℓ ≤ L n ∧
    (A' - o n) * L n ≤ ‖sJ n‖ ^ 2 ∧
    (∀ x, 2 * c₁ * (x ⬝ᵥ x) ≤ ‖∑ i, x i • w n i‖ ^ 2) ∧
    (∀ i, |⟪sJ n, w n i⟫_ℝ| ≤ o n * ‖sJ n‖) ∧
    ∀ v ∈ V,
      ‖sJ n + ∑ i, xco (J := J) (b n) v i • w n i‖ ^ 2 -
          o n * (L n + xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v) ≤ Iv n v ∧
      Elat n v ≤ o n * (L n + xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v) ∧
      Ediag n v ≤ qc * (CR + (T + o n) * L n + (T + o n) * (xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v)) ∧
      Xj * (1 - a' - o n) * ((1 - η) * (Iv n v - Elat n v) - η⁻¹ * Ediag n v) ≤ v ⬝ᵥ (I n *ᵥ v)

/-- Final arithmetic of Step 5 (one `n`): the factors `(1-δ)` collected, `δ ≤ 1/16`. -/
lemma lower_final {δ Xinf Xf A' L lg d B Q : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 16) (hX : 0 ≤ Xinf) (hA' : 0 < A')
    (hd : 0 < d) (hlg : 0 ≤ lg) (hL : (1 - δ) * ((1 - δ) / d) * lg ≤ L) (hB : (1 - 6 * δ) * A' * L ≤ B)
    (hXf : (1 - δ) * ((1 - δ) * Xinf) ≤ Xf) (hQ : Xf * B ≤ Q) :
    (1 - 10 * δ) * (Xinf * A' / d * lg) ≤ Q := by
  have hc0 : 0 ≤ (1 - δ) * ((1 - δ) / d) := mul_nonneg (by linarith) (div_nonneg (by linarith) hd.le)
  have hL0 : 0 ≤ L := le_trans (mul_nonneg hc0 hlg) hL
  have hB0 : 0 ≤ (1 - 6 * δ) * A' * L := mul_nonneg (mul_nonneg (by linarith) hA'.le) hL0
  have hX0 : 0 ≤ (1 - δ) * ((1 - δ) * Xinf) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hX)
  have s1 : (1 - δ) * ((1 - δ) * Xinf) * ((1 - 6 * δ) * A' * L) ≤ Xf * B :=
    mul_le_mul hXf hB hB0 (hX0.trans hXf)
  have s2 : (1 - δ) * ((1 - δ) * Xinf) * ((1 - 6 * δ) * A' * ((1 - δ) * ((1 - δ) / d) * lg)) ≤
      (1 - δ) * ((1 - δ) * Xinf) * ((1 - 6 * δ) * A' * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (mul_nonneg (by linarith) hA'.le)) hX0
  have hpoly : 1 - 10 * δ ≤ (1 - δ) * (1 - δ) * (1 - 6 * δ) * (1 - δ) * (1 - δ) := by
    nlinarith [mul_nonneg hδ0 hδ0, mul_nonneg (mul_nonneg hδ0 hδ0) hδ0,
      mul_nonneg (mul_nonneg (mul_nonneg hδ0 hδ0) hδ0) hδ0,
      mul_nonneg (mul_nonneg hδ0 hδ0) (show 0 ≤ 1 - 16 * δ by linarith)]
  have hK : 0 ≤ Xinf * A' / d * lg := by positivity
  have e : (1 - δ) * ((1 - δ) * Xinf) * ((1 - 6 * δ) * A' * ((1 - δ) * ((1 - δ) / d) * lg)) =
      (1 - δ) * (1 - δ) * (1 - 6 * δ) * (1 - δ) * (1 - δ) * (Xinf * A' / d * lg) := by
    field_simp
  calc (1 - 10 * δ) * (Xinf * A' / d * lg)
      ≤ (1 - δ) * (1 - δ) * (1 - 6 * δ) * (1 - δ) * (1 - δ) * (Xinf * A' / d * lg) :=
        mul_le_mul_of_nonneg_right hpoly hK
    _ ≤ Q := by rw [← e]; linarith

set_option maxHeartbeats 1000000 in
/-- **Steps 4–5 for one `n`** (the body of `gd_thm_lower` after the choice of `m`, `χ_j`, `η = δ`, `R`):
all smallness conditions are explicit (`|oₙ| ≤ min(1, δ, δA', δ/d)`, `δ' = |oₙ|(1 + #/c₁)` small, `log n ≥ K₀`). -/
lemma lower_per_n {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
    (sJ : H) (w : ι → H) (x : ι → ℝ) {c₁ qc δ A' d Xinf Xj on δ' T CRv L lg Iv Elat Ediag Q a a' ℓ : ℝ}
    (hc₁ : 0 < c₁) (hqc : 0 ≤ qc) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hA' : 0 < A') (hd : 0 < d)
    (hXinf : 0 < Xinf) (_hT0 : 0 ≤ T) (hR : qc * T / δ ≤ min (δ * A') (c₁ / 4)) (hj : (1 - δ) * Xinf ≤ Xj)
    (ha : a ≤ δ) (ha' : a' ≤ δ / 2) (ho1 : |on| ≤ 1) (hoδ : |on| ≤ δ / 2) (hoA : |on| ≤ δ * A')
    (hod : |on| ≤ δ / (2 * d)) (hℓ : ℓ ≤ (1 - δ) * δ / (2 * d) * lg)
    (hδ'def : δ' = |on| * (1 + Fintype.card ι / c₁))
    (hd'δ : δ' ≤ δ) (hd'c : δ' ≤ c₁ / 8) (hd'A : δ' ≤ δ * A' / (2 + qc / δ))
    (hd'q : δ' ≤ c₁ * δ / (4 * (qc + 1)))
    (h3 : |qc / δ * CRv| * d / (δ * A' * ((1 - δ) * (1 - δ))) ≤ lg) (h4 : 0 ≤ lg)
    (hLn : (1 - a) * (1 / d - on) * lg - ℓ ≤ L) (hSn : (A' - on) * L ≤ ‖sJ‖ ^ 2)
    (hGn : ∀ x : ι → ℝ, 2 * c₁ * (x ⬝ᵥ x) ≤ ‖∑ i, x i • w i‖ ^ 2)
    (hεn : ∀ i, |⟪sJ, w i⟫_ℝ| ≤ on * ‖sJ‖)
    (hIv : ‖sJ + ∑ i, x i • w i‖ ^ 2 - on * (L + x ⬝ᵥ x) ≤ Iv)
    (hlat : Elat ≤ on * (L + x ⬝ᵥ x))
    (hdiag : Ediag ≤ qc * (CRv + (T + on) * L + (T + on) * (x ⬝ᵥ x)))
    (hQ : Xj * (1 - a' - on) * ((1 - δ) * (Iv - Elat) - δ⁻¹ * Ediag) ≤ Q) :
    (1 - 10 * δ) * (Xinf * A' / d * lg) ≤ Q := by
    have hoκ : |on| ≤ δ' := by
      rw [hδ'def]
      have : (0:ℝ) ≤ Fintype.card ι / c₁ := by positivity
      nlinarith [abs_nonneg on]
    have hcard : Fintype.card ι * |on| ^ 2 / c₁ ≤ δ' := by
      rw [hδ'def]
      have : Fintype.card ι * |on| ^ 2 / c₁ ≤
          Fintype.card ι * |on| / c₁ := by
        apply div_le_div_of_nonneg_right _ hc₁.le
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        nlinarith [abs_nonneg (on)]
      have e : |on| * (1 + Fintype.card ι / c₁) =
          |on| + Fintype.card ι * |on| / c₁ := by field_simp
      rw [e]; linarith [abs_nonneg (on)]
    -- `L ≥ (1-δ)²/d·log n ≥ 0`
    have hLlow : (1 - δ) * ((1 - δ) / d) * lg ≤ L := by
      refine le_trans ?_ hLn
      have hdd : (1 - δ) / d + δ / (2 * d) ≤ 1 / d - on := by
        have : on ≤ δ / (2 * d) := (le_abs_self _).trans hod
        have e : (1 - δ) / d + δ / (2 * d) = 1 / d - δ / (2 * d) := by field_simp; ring
        linarith
      have hm : (1 - δ) * ((1 - δ) / d + δ / (2 * d)) ≤ (1 - a) * (1 / d - on) :=
        mul_le_mul (by linarith) hdd (add_nonneg (div_nonneg (by linarith) hd.le) (by positivity))
          (by linarith)
      have := mul_le_mul_of_nonneg_right hm h4
      have e : (1 - δ) * ((1 - δ) / d + δ / (2 * d)) * lg = (1 - δ) * ((1 - δ) / d) * lg + (1 - δ) * δ / (2 * d) * lg := by
        ring
      linarith
    have hL0 : 0 ≤ L := le_trans (by
      have : 0 ≤ (1 - δ) * ((1 - δ) / d) := mul_nonneg (by linarith) (div_nonneg (by linarith) hd.le)
      exact mul_nonneg this h4) hLlow
    -- Step 4
    have habs : qc * (T + δ') / δ ≤ (1 - δ) * (c₁ - 2 * δ') := by
      have e1 : qc * (T + δ') / δ = qc * T / δ + qc * δ' / δ := by ring
      have e2 : qc * δ' / δ ≤ c₁ / 4 := by
        rw [div_le_iff₀ hδ0]
        have : qc * δ' ≤ qc * (c₁ * δ / (4 * (qc + 1))) := mul_le_mul_of_nonneg_left hd'q hqc
        have e3 : qc * (c₁ * δ / (4 * (qc + 1))) ≤ c₁ / 4 * δ := by
          rw [show qc * (c₁ * δ / (4 * (qc + 1))) = (qc / (qc + 1)) * (c₁ / 4 * δ) by field_simp]
          have : qc / (qc + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          have : 0 ≤ c₁ / 4 * δ := by positivity
          nlinarith
        linarith
      have e4 : qc * T / δ ≤ c₁ / 4 := hR.trans (min_le_right _ _)
      have e5 : (15 / 16) * (c₁ - 2 * δ') ≤ (1 - δ) * (c₁ - 2 * δ') :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hstep := lower_step4_gram sJ w hc₁ hGn (ε := |on|) (δ := δ') (abs_nonneg _)
      (fun i => (hεn i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) hoκ hcard x
      (η := δ) (T := T) (Iv := Iv) (Elat := Elat) (Ediag := Ediag) (L := L) (CR := CRv)
      hδ0 (by linarith) hL0 hqc
      (by
        have hX2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have : |on| * (L + x ⬝ᵥ x) ≥ on * (L + x ⬝ᵥ x) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        linarith)
      (by
        have hX2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        exact hlat.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hoκ) (by positivity)))
      (by
        have hX2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        refine hdiag.trans (mul_le_mul_of_nonneg_left ?_ hqc)
        have hle : T + on ≤ T + δ' := by linarith [(le_abs_self (on)).trans hoκ]
        have := mul_le_mul_of_nonneg_right hle hL0
        have := mul_le_mul_of_nonneg_right hle hX2
        linarith)
      habs
    -- `B ≥ (1 - 6δ)A'L`
    have hS : (1 - δ) * A' * L ≤ ‖sJ‖ ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hL0) hSn
      have : on ≤ δ * A' := (le_abs_self _).trans hoA
      linarith
    have hB : (1 - 6 * δ) * A' * L ≤ (1 - δ) * (Iv - Elat) - δ⁻¹ * Ediag := by
      have hfac : (1 - δ) * (1 - δ) ≤ (1 - δ) * (1 - δ') :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h5 : (1 - δ) * (1 - δ) * ((1 - δ) * A' * L) ≤ (1 - δ) * (1 - δ') * ‖sJ‖ ^ 2 :=
        mul_le_mul hfac hS (by have := mul_nonneg (mul_nonneg (show 0 ≤ 1 - δ by linarith) hA'.le) hL0
                               exact this) (mul_nonneg (by linarith) (by linarith))
      have h6 : qc / δ * (CRv + T * L) ≤ δ * A' * L + δ * A' * L := by
        have hCR : qc / δ * CRv ≤ δ * A' * L := by
          have hK0 := h3
          have hpos : 0 < δ * A' * ((1 - δ) * (1 - δ)) := by
            have : 0 < 1 - δ := by linarith
            positivity
          have : |qc / δ * CRv| * d ≤ δ * A' * ((1 - δ) * (1 - δ)) * lg := by
            rw [← div_le_iff₀' hpos]; exact hK0
          have hLd : (1 - δ) * (1 - δ) * lg ≤ d * L := by
            have := mul_le_mul_of_nonneg_left hLlow hd.le
            have e : d * ((1 - δ) * ((1 - δ) / d) * lg) = (1 - δ) * (1 - δ) * lg := by
              field_simp
            linarith
          have : |qc / δ * CRv| * d ≤ δ * A' * L * d := by
            have := mul_le_mul_of_nonneg_left hLd (show 0 ≤ δ * A' by positivity)
            nlinarith
          have := le_of_mul_le_mul_right this hd
          linarith [le_abs_self (qc / δ * CRv)]
        have hT : qc / δ * (T * L) ≤ δ * A' * L := by
          have : qc / δ * (T * L) = qc * T / δ * L := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (hR.trans (min_le_left _ _)) hL0
        have : qc / δ * (CRv + T * L) = qc / δ * CRv + qc / δ * (T * L) := by ring
        linarith
      have h7 : (2 + qc / δ) * δ' * L ≤ δ * A' * L := by
        refine mul_le_mul_of_nonneg_right ?_ hL0
        have hp : 0 < 2 + qc / δ := by positivity
        rw [le_div_iff₀ hp] at hd'A; linarith
      have hpoly : (1 - 6 * δ) * A' * L ≤ (1 - δ) * (1 - δ) * ((1 - δ) * A' * L) - 3 * (δ * A' * L) := by
        have hAL : 0 ≤ A' * L := mul_nonneg hA'.le hL0
        have hc : 1 - 3 * δ ≤ (1 - δ) * (1 - δ) * (1 - δ) := by
          nlinarith [mul_nonneg hδ0.le hδ0.le, mul_nonneg (mul_nonneg hδ0.le hδ0.le) (show 0 ≤ 1 - δ by linarith)]
        have := mul_le_mul_of_nonneg_right hc hAL
        have e1 : (1 - δ) * (1 - δ) * ((1 - δ) * A' * L) = (1 - δ) * (1 - δ) * (1 - δ) * (A' * L) := by ring
        have e2 : (1 - 6 * δ) * A' * L = (1 - 3 * δ) * (A' * L) - 3 * (δ * A' * L) := by ring
        rw [e1, e2]; linarith
      linarith
    have hXf : (1 - δ) * ((1 - δ) * Xinf) ≤ Xj * (1 - a' - on) := by
      have : 1 - δ ≤ 1 - a' - on := by linarith [(le_abs_self (on)).trans hoδ]
      have := mul_le_mul hj this (by linarith) (le_trans (mul_nonneg (by linarith) hXinf.le) hj)
      linarith
    exact lower_final hδ0.le hδ1 hXinf.le hA' hd h4 hLlow hB hXf hQ

/-- **Steps 4–5 of `gd-thm:lower`, general form.** For a set `V` of directions (`v_J = 1`), parameters `m` with
`a_m → 0` (`K = h^{-1+a_m}`), `a'_m → 0` (a loss factor `1 - a'_m` in Steps 1–2), constants `ℓ_m`
(`L ≥ (1-a_m)(1/d - o)log n - ℓ_m`), tapers `χ_j` (`X_j → X∞`), `τ_R → 0`: if `LowerStepInputs` holds for all
`m`, `j`, `η ∈ (0,1]`, `R ≥ 1`, then for every `ε > 0`, eventually `vᵀI_nv ≥ (1-ε)(X∞A'/d)log n` on `V`. -/
theorem gd_thm_lower_gen {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : Set (Fin q → ℝ)) {d A' c₁ qc Cτ Xinf : ℝ} (hd : 0 < d) (hA' : 0 < A')
    (hc₁ : 0 < c₁) (hqc : 0 ≤ qc) (hCτ : 0 ≤ Cτ) (hXinf : 0 < Xinf) {a a' ℓ : ℕ → ℝ} {X : ℕ → ℝ} {τ CR : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (ha' : Tendsto a' atTop (𝓝 0)) (hX : Tendsto X atTop (𝓝 Xinf))
    (hτ : Tendsto τ atTop (𝓝 0))
    (hsteps : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R →
      LowerStepInputs I J H V d (a m) (a' m) (ℓ m) (X j) A' c₁ qc (CR R) (Cτ * τ R ^ 2) η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v ∈ V, (1 - ε) * (Xinf * A' / d * Real.log n) ≤ v ⬝ᵥ (I n *ᵥ v) := by
  intro ε hε
  set δ := min ε 1 / 16 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 16 := by have := min_le_right ε 1; simp only [hδdef]; linarith
  have hδε : 1 - ε ≤ 1 - 10 * δ := by have := min_le_left ε 1; simp only [hδdef]; linarith
  -- the choices of `m`, `j`, `R`
  obtain ⟨m, hm, hm'⟩ : ∃ m, a m ≤ δ ∧ a' m ≤ δ / 2 :=
    ((ha.eventually (ge_mem_nhds hδ0)).and (ha'.eventually (ge_mem_nhds (by positivity)))).exists
  obtain ⟨j, hj⟩ : ∃ j, (1 - δ) * Xinf ≤ X j :=
    (hX.eventually (le_mem_nhds (show (1 - δ) * Xinf < Xinf by nlinarith))).exists
  set T : ℝ → ℝ := fun R => Cτ * τ R ^ 2
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ qc * T R / δ ≤ min (δ * A') (c₁ / 4) := by
    have ht : Tendsto (fun R => qc * T R / δ) atTop (𝓝 0) := by
      simpa [T] using (((hτ.pow 2).const_mul Cτ).const_mul qc).div_const δ
    exact ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds (by positivity)))).exists
  have hT0 : 0 ≤ T R := by simp only [T]; positivity
  obtain ⟨o, L, sJ, w, b, Iv, Elat, Ediag, ho, hev⟩ := hsteps m j δ hδ0 (by linarith) R hR1
  -- `δ'ₙ = |oₙ|(1 + #/c₁) → 0`
  set κ : ℝ := 1 + Fintype.card {i : Fin q // i ≠ J} / c₁
  set δ' : ℕ → ℝ := fun n => |o n| * κ
  have hδ' : Tendsto δ' atTop (𝓝 0) := by
    have := (ho.abs).mul_const κ; simpa [δ'] using this
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set K0 : ℝ := |qc / δ * CR R| * d / (δ * A' * ((1 - δ) * (1 - δ)))
  have ev1 : ∀ᶠ n in atTop, δ' n ≤ min (min δ (c₁ / 8)) (min (δ * A' / (2 + qc / δ)) (c₁ * δ / (4 * (qc + 1)))) :=
    hδ'.eventually (ge_mem_nhds (by positivity))
  have ev2 : ∀ᶠ n in atTop, |o n| ≤ min (min 1 (δ / 2)) (min (δ * A') (δ / (2 * d))) := by
    have h := ho.abs; rw [abs_zero] at h; exact h.eventually (ge_mem_nhds (by positivity))
  have ev3 : ∀ᶠ n : ℕ in atTop, K0 ≤ Real.log n := hlog.eventually_ge_atTop K0
  have ev4 : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n := hlog.eventually_ge_atTop 0
  have ev5 : ∀ᶠ n : ℕ in atTop, ℓ m ≤ (1 - δ) * δ / (2 * d) * Real.log n := by
    have hc : 0 < (1 - δ) * δ / (2 * d) := by
      have : 0 < 1 - δ := by linarith
      positivity
    exact ((hlog.const_mul_atTop hc).eventually_ge_atTop (ℓ m))
  filter_upwards [hev, ev1, ev2, ev3, ev4, ev5] with n hn h1 h2 h3 h4 h5 v hv
  obtain ⟨hLn, hSn, hGn, hεn, hvn⟩ := hn
  obtain ⟨hIv, hlat, hdiag, hQ⟩ := hvn v hv
  have := lower_per_n (sJ n) (w n) (xco (J := J) (b n) v) (δ' := δ' n) hc₁ hqc hδ0 hδ1 hA' hd hXinf hT0 hR hj
    hm hm'
    (h2.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (h2.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (h2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (h2.trans ((min_le_right _ _).trans (min_le_right _ _))) h5 rfl
    (h1.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (h1.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (h1.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (h1.trans ((min_le_right _ _).trans (min_le_right _ _))) h3 h4 hLn hSn hGn hεn hIv hlat hdiag hQ
  exact le_trans (mul_le_mul_of_nonneg_right hδε (by positivity)) this

/-- **`gd-thm:lower` (Lower bound).** Under `ass:design` and `ass:boundary`,
`liminf_n I^eff_{T_n}(θ_J)/log n ≥ |D|A|S^{d-1}|/{2d(2π)^d} = X∞A'/d`, `X∞ = |D|/{2(2π)^d}`, `A' = A|S^{d-1}|`: for every
`ε > 0`, eventually `wᵀI_nw ≥ (1-ε)(X∞A'/d)log n` for every `w` with `w_J = 1`, so the efficient information
`P2effInfo (I n) J = inf_{w_J=1}wᵀI_nw` (other coordinates unknown) is at least this.
Proved here: Step 4 (`lower_step4_gram`) and Step 5 (`gd_thm_lower_gen`: choice of `m` with `a_m ≤ δ`, of `χ_j` with
`X_j ≥ (1-δ)X∞` (`χ ↑ 1_D`, `|∂D| = 0`), `η = δ`, `R` with `qCτ_R²/δ ≤ min(δA', c₁/4)`, then `n` large).
Named input `hsteps`: `LowerStepInputs` (with `a' = ℓ = 0`) for all `m`, `j`, `η ∈ (0,1]`, `R ≥ 1` (reduction to
`T'`, Steps 1–3, `ass:design`, `∫_{1≤|ω|≤K}s_J² ~ A'log K`); `a_m → 0`, `τ_R → 0`, `X_j → X∞`. -/
theorem gd_thm_lower {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {d A' c₁ qc Cτ Xinf : ℝ} (hd : 0 < d) (hA' : 0 < A') (hc₁ : 0 < c₁) (hqc : 0 ≤ qc)
    (hCτ : 0 ≤ Cτ) (hXinf : 0 < Xinf) {a : ℕ → ℝ} {X : ℕ → ℝ} {τ CR : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hX : Tendsto X atTop (𝓝 Xinf)) (hτ : Tendsto τ atTop (𝓝 0))
    (hsteps : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R →
      LowerStepInputs I J H {v | v J = 1} d (a m) 0 0 (X j) A' c₁ qc (CR R) (Cτ * τ R ^ 2) η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * A' / d * Real.log n) ≤ w ⬝ᵥ (I n *ᵥ w)) ∧
      (1 - ε) * (Xinf * A' / d * Real.log n) ≤ GaussianLean.Skeleton.P2effInfo (I n) J := by
  intro ε hε
  have h := gd_thm_lower_gen I J H {v | v J = 1} (a' := fun _ => 0) (ℓ := fun _ => 0) hd hA' hc₁ hqc hCτ hXinf
    ha tendsto_const_nhds hX hτ hsteps ε hε
  filter_upwards [h] with n hn
  refine ⟨fun w hw => hn w hw, ?_⟩
  have : Nonempty {w : Fin q → ℝ // w J = 1} := ⟨⟨Pi.single J 1, by simp⟩⟩
  exact le_ciInf fun w => hn w.1 w.2

/-- **The `σ_ε²`-known bound of `prop:nlboundary` from the steps of `gd-thm:lower`** (replaces the input `hpb`, `hlK`
of `GaussianLean.Skeleton.P2_nlboundary_known`): Construction 2 at `K' = M^{-1}h^{-d/(2β)}` (`M = m+1`), with the loss
`a'_m = C_mM^{-β}` (`ε_W ≤ CM^{-β}`) in Steps 1–2, `L = log K' ≥ (1/(2β) - o)log n - log M` (`ass:design`), on the jet
span `V = P2jetDir J e`. Conclusion: the input `hknown` of `P2_prop_nlboundary`. -/
theorem P2_nlboundary_known_of_steps {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J e : Fin q) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {β A' c₁ qc Cτ Cm Xinf : ℝ} (hβ : 0 < β) (hA' : 0 < A')
    (hc₁ : 0 < c₁) (hqc : 0 ≤ qc) (hCτ : 0 ≤ Cτ) (hXinf : 0 < Xinf) {X : ℕ → ℝ} {τ CR : ℝ → ℝ}
    (hX : Tendsto X atTop (𝓝 Xinf)) (hτ : Tendsto τ atTop (𝓝 0))
    (hsteps : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R →
      LowerStepInputs I J H (GaussianLean.Skeleton.P2jetDir J e) (2 * β) 0 (Cm * ((m : ℝ) + 1) ^ (-β))
        (Real.log ((m : ℝ) + 1)) (X j) A' c₁ qc (CR R) (Cτ * τ R ^ 2) η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v ∈ GaussianLean.Skeleton.P2jetDir J e,
      (1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ v ⬝ᵥ (I n *ᵥ v) := by
  intro ε hε
  have ha' : Tendsto (fun m : ℕ => Cm * ((m : ℝ) + 1) ^ (-β)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa using ((tendsto_rpow_neg_atTop hβ).comp h1).const_mul Cm
  have h := gd_thm_lower_gen I J H _ (a := fun _ => 0) (by positivity) hA' hc₁ hqc hCτ hXinf tendsto_const_nhds
    ha' hX hτ hsteps ε hε
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0 v hv
  have e : Real.log ((n : ℝ) ^ (1 / (2 * β))) = Real.log n / (2 * β) := by
    rw [Real.log_rpow (by exact_mod_cast hn0)]; ring
  rw [e]
  have := hn v hv
  calc (1 - ε) * (Xinf * A' * (Real.log n / (2 * β))) = (1 - ε) * (Xinf * A' / (2 * β) * Real.log n) := by ring
    _ ≤ _ := this

/-! ## `prop:nlboundary` from the steps of `gd-thm:lower` -/

section NlBoundary

open GaussianLean.Skeleton

variable {q r : ℕ}

/-- **`prop:nlboundary` with the `σ_ε²`-known bound from the steps of `gd-thm:lower`.** As
`GaussianLean.Skeleton.P2_prop_nlboundary_covAt`, with its inputs `hpb` (the displayed bound, including the step
*Efficient information* of `gd-thm:lower`) and `hlK` replaced by `LowerStepInputs` on the jet span
(`P2_nlboundary_known_of_steps`): Step 4 and the order of limits are now proved. -/
theorem P2_prop_nlboundary_covAt_steps {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hcov : MLEJets.Bridge.P2IsCovAt M Sig dSig)
    {J e : Fin q} (hJe : J ≠ e) (F : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) {s : ℝ} (hs : 0 < s)
    (hSig : ∀ n, Sig n 0 = F n + s • 1) (hF : ∀ n, (F n).PosSemidef) (hde : ∀ n, dSig n e = 1)
    (Nd : ℕ → ℝ) (menv1 : ℕ → Fin q → ℝ) {C : ℝ} (hin : P2NlNoiseInputs M Sig dSig e F Nd menv1 C)
    (hNpos : ∀ᶠ n in atTop, 0 < M.N n) (hm1 : ∀ n a, 0 ≤ menv1 n a)
    (hNd : Tendsto (fun n => Nd n / M.N n) atTop (𝓝 0))
    (bb : ℕ → Fin q → ℝ) {c : ℝ} (hc : 0 < c) (hbb : ∀ᶠ n in atTop, ∀ a, a ≠ e → 0 < bb n a)
    (hlow : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
      c * ∑ a ∈ Finset.univ.erase e, v a ^ 2 * bb n a ≤ v ⬝ᵥ (M.Info n 0 M.η0 *ᵥ v))
    (hrate : Tendsto (fun n => (∑ a ∈ Finset.univ.erase e, (C / (2 * s) * menv1 n a) ^ 2 / bb n a) / (M.N n : ℝ))
      atTop (𝓝 0))
    {X : ℕ → ℝ} {τ CR : ℝ → ℝ} {Xinf A' β Cm Cτ c₁ qc : ℝ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hX0 : 0 < Xinf) (hA' : 0 < A') (hβ : 0 < β) (hc₁ : 0 < c₁) (hqc : 0 ≤ qc)
    (hCτ : 0 ≤ Cτ) (hX : Tendsto X atTop (𝓝 Xinf)) (hτ : Tendsto τ atTop (𝓝 0))
    (hsteps : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R →
      LowerStepInputs (fun n => M.Info n 0 M.η0) J H (P2jetDir J e) (2 * β) 0 (Cm * ((m : ℝ) + 1) ^ (-β))
        (Real.log ((m : ℝ) + 1)) (X j) A' c₁ qc (CR R) (Cτ * τ R ^ 2) η)
    (hup : ∀ ε > 0, ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop,
      M.Info n 0 M.η0 J J ≤ (1 + ε) * (Xinf * A') * Real.log ((n : ℝ) ^ (1 / (2 * β))) + C') :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ((1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ M.Info n 0 M.η0 J J ∧
        M.Info n 0 M.η0 J J ≤ (1 + ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β))))) ∧
      ((1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) ≤ P2effInfo (M.Info n 0 M.η0) J ∧
        P2effInfo (M.Info n 0 M.η0) J ≤ (1 + ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β))))) := by
  set I : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => M.Info n 0 M.η0
  have hsym : ∀ n, (I n)ᵀ = I n := fun n => by
    ext a b
    simp only [I, transpose_apply, hcov.Info_eq n, of_apply]
    congr 1
    rw [Matrix.mul_assoc _ _ (dSig n a), Matrix.mul_assoc _ _ (dSig n b), trace_mul_comm]
  obtain ⟨-, h2, h3, -⟩ := P2_prop_nlnoise hcov e F hs hSig hF hde Nd menv1 hin hNpos hm1
  -- `I_{n,εε} ≥ n/(4σ⁴)`
  have hee : ∀ᶠ n in atTop, 0 < (M.N n : ℝ) ∧ 1 / (4 * s ^ 2) * M.N n ≤ I n e e := by
    have := (h2 hNd).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [this, hNpos] with n hn hp
    have hp' : (0 : ℝ) < M.N n := by exact_mod_cast hp
    have hN : (0 : ℝ) < (M.N n : ℝ) / (2 * s ^ 2) := by positivity
    rw [lt_div_iff₀ hN] at hn
    have : 1 / (4 * s ^ 2) * (M.N n : ℝ) = 1 / 2 * ((M.N n : ℝ) / (2 * s ^ 2)) := by field_simp; ring
    exact ⟨hp', by simp only [I]; linarith⟩
  have hα : ∀ᶠ n in atTop, ∀ a, a ≠ e → |I n a e| ≤ C / (2 * s) * menv1 n a := by
    refine Filter.eventually_all.2 fun a => ?_
    by_cases h : a = e
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (h3 a h).mono fun n hn _ => hn
  obtain ⟨δ, hδ, hcross⟩ := P2_nlbdry_cross (I := I) e (fun n a => C / (2 * s) * menv1 n a) bb
    (fun n => (M.N n : ℝ)) hc (show (0 : ℝ) < 1 / (4 * s ^ 2) by positivity) hα hbb hlow hee hrate
  have hknown := P2_nlboundary_known_of_steps I J e H hβ hA' hc₁ hqc hCτ hX0 hX hτ hsteps
  refine P2_prop_nlboundary hsym hJe (mul_pos hX0 hA') hβ (fun ε hε => ?_) hup hδ hcross
    (hee.mono fun n hn => lt_of_lt_of_le (by have := hn.1; positivity) hn.2)
  filter_upwards [hknown ε hε] with n hn v hv
  have := hn v hv
  linarith [show (1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) =
    (1 - ε) * (Xinf * A' * Real.log ((n : ℝ) ^ (1 / (2 * β)))) from rfl]


end NlBoundary

/-! ## `prop:gdpattern` -/

section Pattern

open GaussianLean
open scoped Pointwise

variable {d p : ℕ}

/-- The information integrand `tr(G⁻¹MG⁻¹M')` of a periodic design. -/
def infoTr (G M M' : Matrix (Fin p) (Fin p) ℂ) : ℂ := trace (G⁻¹ * M * G⁻¹ * M')

/-- Rescaled fibre matrices: `(c_fh^e)⁻¹ A_h(w/h)`. -/
def rescale (A : ℝ → Freq d → Matrix (Fin p) (Fin p) ℂ) (cf e h : ℝ) (w : Freq d) : Matrix (Fin p) (Fin p) ℂ :=
  (((cf * h ^ e : ℝ) : ℂ))⁻¹ • A h (h⁻¹ • w)

/-- Scaling of the integrand: `tr(G_h⁻¹∂_jG_hG_h⁻¹∂_kG_h)(w/h) = h^{γ_j+γ_k}tr(G̃⁻¹M̃_jG̃⁻¹M̃_k)(w)`. -/
lemma infoTr_rescale (G Mj Mk : ℝ → Freq d → Matrix (Fin p) (Fin p) ℂ) {cf β γj γk h : ℝ} (hcf : 0 < cf)
    (hh : 0 < h) (w : Freq d) :
    infoTr (G h (h⁻¹ • w)) (Mj h (h⁻¹ • w)) (Mk h (h⁻¹ • w)) =
      ((h ^ (γj + γk) : ℝ) : ℂ) * infoTr (rescale G cf (2 * β) h w) (rescale Mj cf (2 * β + γj) h w)
        (rescale Mk cf (2 * β + γk) h w) := by
  have ha : ((cf * h ^ (2 * β) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < cf * h ^ (2 * β) := by positivity
    exact_mod_cast this.ne'
  have hb : ((cf * h ^ (2 * β + γj) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < cf * h ^ (2 * β + γj) := by positivity
    exact_mod_cast this.ne'
  have hc : ((cf * h ^ (2 * β + γk) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < cf * h ^ (2 * β + γk) := by positivity
    exact_mod_cast this.ne'
  have eG : G h (h⁻¹ • w) = ((cf * h ^ (2 * β) : ℝ) : ℂ) • rescale G cf (2 * β) h w := by
    simp only [rescale, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have eJ : Mj h (h⁻¹ • w) = ((cf * h ^ (2 * β + γj) : ℝ) : ℂ) • rescale Mj cf (2 * β + γj) h w := by
    simp only [rescale, smul_smul, mul_inv_cancel₀ hb, one_smul]
  have eK : Mk h (h⁻¹ • w) = ((cf * h ^ (2 * β + γk) : ℝ) : ℂ) • rescale Mk cf (2 * β + γk) h w := by
    simp only [rescale, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hj : ((cf * h ^ (2 * β + γj) : ℝ) : ℂ) / ((cf * h ^ (2 * β) : ℝ) : ℂ) = ((h ^ γj : ℝ) : ℂ) := by
    rw [div_eq_iff ha, Real.rpow_add hh]; push_cast; ring
  have hk : ((cf * h ^ (2 * β + γk) : ℝ) : ℂ) / ((cf * h ^ (2 * β) : ℝ) : ℂ) = ((h ^ γk : ℝ) : ℂ) := by
    rw [div_eq_iff ha, Real.rpow_add hh]; push_cast; ring
  unfold infoTr
  rw [eG, eJ, eK, trace_inv_smul_mul _ _ _ ha, hj, hk, Real.rpow_add hh]
  push_cast; ring

/-- **`prop:gdpattern` (The constant of a periodic pattern).** With `C = C_Λ` (measurable, bounded:
`C ⊆ B(0,r)`), `g = γ_j + γ_k < d`, and `J^per_{h,jk} = |D|/{2(2π)^d}∫_{C_{h,Λ}}tr(G_h⁻¹∂_jG_hG_h⁻¹∂_kG_h)`
(`C_{h,Λ} = h⁻¹C_Λ`): `n^{-(1-g/d)}J^per_{h,jk} → κ_{jk} = |D|^{g/d}/{2(2π)^d}∫_{C_Λ}tr(G∞⁻¹M_{∞,j}G∞⁻¹M_{∞,k})` as
`h → 0`, `n = n(h)` with `nh^d/|D| → 1`. Named inputs (the steps of the proof not formalized): for `w ≠ 0` in
`C_Λ`, `G_h(w/h) = c_fh^{2β}{G∞(w) + o(1)}`, `∂_jG_h(w/h) = c_fh^{2β+γ_j}{M_{∞,j}(w) + o(1)}` (uniform convergence of
the alias sums, `f(w_q/h) = c_fh^{2β}|w_q|^{-2β}{1+o(1)}` uniformly in `q`), `det G∞(w) ≠ 0` (the characters
`q ↦ e^{iw_q·x_r}` are independent), the compression bound `|tr(G_h⁻¹∂_jG_hG_h⁻¹∂_kG_h)(w/h)| ≤ C h^g|w|^{-g}`, and
measurability of the integrand. -/
theorem prop_gdpattern (hd : 0 < d) {C : Set (Freq d)} (hC : MeasurableSet C) {r : ℝ} (hCr : C ⊆ closedBall 0 r)
    {cf β γj γk Cd Dvol : ℝ} (hcf : 0 < cf) (hD : 0 < Dvol) (hg : γj + γk < d)
    (G Mj Mk : ℝ → Freq d → Matrix (Fin p) (Fin p) ℂ) (Ginf Mjinf Mkinf : Freq d → Matrix (Fin p) (Fin p) ℂ)
    (hG : ∀ w ∈ C, w ≠ 0 → Tendsto (fun h => rescale G cf (2 * β) h w) (𝓝[>] 0) (𝓝 (Ginf w)))
    (hMj : ∀ w ∈ C, w ≠ 0 → Tendsto (fun h => rescale Mj cf (2 * β + γj) h w) (𝓝[>] 0) (𝓝 (Mjinf w)))
    (hMk : ∀ w ∈ C, w ≠ 0 → Tendsto (fun h => rescale Mk cf (2 * β + γk) h w) (𝓝[>] 0) (𝓝 (Mkinf w)))
    (hdet : ∀ w ∈ C, w ≠ 0 → (Ginf w).det ≠ 0)
    (hdom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ w ∈ C,
      ‖infoTr (G h (h⁻¹ • w)) (Mj h (h⁻¹ • w)) (Mk h (h⁻¹ • w))‖ ≤ Cd * h ^ (γj + γk) * ‖w‖ ^ (-(γj + γk)))
    (hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun w => infoTr (G h (h⁻¹ • w)) (Mj h (h⁻¹ • w)) (Mk h (h⁻¹ • w))) (volume.restrict C))
    (nn : ℝ → ℝ) (hn : Tendsto (fun h => nn h * h ^ d / Dvol) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun h => ((nn h ^ (-(1 - (γj + γk) / d)) : ℝ) : ℂ) *
        (((Dvol / (2 * (2 * Real.pi) ^ d) : ℝ) : ℂ) * ∫ ω in h⁻¹ • C, infoTr (G h ω) (Mj h ω) (Mk h ω)))
      (𝓝[>] 0)
      (𝓝 (((Dvol ^ ((γj + γk) / d) / (2 * (2 * Real.pi) ^ d) : ℝ) : ℂ) *
        ∫ w in C, infoTr (Ginf w) (Mjinf w) (Mkinf w))) := by
  set g := γj + γk with hgdef
  set F : ℝ → Freq d → ℂ := fun h w => infoTr (rescale G cf (2 * β) h w) (rescale Mj cf (2 * β + γj) h w)
    (rescale Mk cf (2 * β + γk) h w)
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  -- dominated convergence for `∫_C F_h`
  have hDCT : Tendsto (fun h => ∫ w in C, F h w) (𝓝[>] 0) (𝓝 (∫ w in C, infoTr (Ginf w) (Mjinf w) (Mkinf w))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => Cd * ‖w‖ ^ (-g)) ?_ ?_ ?_ ?_
    · filter_upwards [hmeas, hpos] with h hm hh
      have : F h = fun w => ((h ^ g : ℝ) : ℂ)⁻¹ * infoTr (G h (h⁻¹ • w)) (Mj h (h⁻¹ • w)) (Mk h (h⁻¹ • w)) := by
        funext w
        rw [infoTr_rescale G Mj Mk hcf hh w, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Real.rpow_pos_of_pos hh g).ne'), one_mul]
      rw [this]; exact hm.const_mul _
    · filter_upwards [hdom, hpos] with h hb hh
      filter_upwards [ae_restrict_mem hC] with w hw
      have e := infoTr_rescale G Mj Mk (β := β) (γj := γj) (γk := γk) hcf hh w
      have hb' := hb w hw
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hh.le _)] at hb'
      have hhg : 0 < h ^ g := Real.rpow_pos_of_pos hh g
      have : h ^ g * ‖F h w‖ ≤ h ^ g * (Cd * ‖w‖ ^ (-g)) := by
        calc h ^ g * ‖F h w‖ ≤ Cd * h ^ g * ‖w‖ ^ (-g) := hb'
          _ = h ^ g * (Cd * ‖w‖ ^ (-g)) := by ring
      exact le_of_mul_le_mul_left this hhg
    · exact ((integrableOn_rpow_neg_norm hd hg r).mono_set hCr).const_mul Cd
    · filter_upwards [ae_restrict_mem hC, ae_restrict_of_ae (ae_ne_zero_freq' hd)] with w hw hw0
      exact tendsto_trace_inv_mul (hG w hw hw0) (hMj w hw hw0) (hMk w hw hw0) (hdet w hw hw0)
  -- the substitution `ω = w/h`
  have hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∫ ω in h⁻¹ • C, infoTr (G h ω) (Mj h ω) (Mk h ω) =
      ((h⁻¹ ^ d * h ^ g : ℝ) : ℂ) * ∫ w in C, F h w := by
    filter_upwards [hpos] with h hh
    have hc := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
      (fun ω => infoTr (G h ω) (Mj h ω) (Mk h ω)) C (inv_pos.2 hh)
    rw [finrank_euclideanSpace_fin] at hc
    have e1 : ∫ ω in h⁻¹ • C, infoTr (G h ω) (Mj h ω) (Mk h ω) =
        ((h⁻¹ ^ d : ℝ) : ℂ) * ∫ w in C, infoTr (G h (h⁻¹ • w)) (Mj h (h⁻¹ • w)) (Mk h (h⁻¹ • w)) := by
      rw [hc, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
        Complex.ofReal_one, one_mul]
    rw [e1]
    simp_rw [infoTr_rescale G Mj Mk (β := β) (γj := γj) (γk := γk) hcf hh]
    rw [integral_const_mul]; push_cast; ring
  -- the normalization
  have hnpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < nn h := by
    filter_upwards [hn.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hpos] with h h1 hh
    have : 0 < nn h * h ^ d := by
      have := (div_pos_iff_of_pos_right hD).1 h1; exact this
    exact pos_of_mul_pos_left this (by positivity)
  have hfac : Tendsto (fun h => (nn h * h ^ d / Dvol) ^ (-(1 - g / d))) (𝓝[>] 0) (𝓝 1) := by
    have := hn.rpow_const (p := -(1 - g / d)) (Or.inl one_ne_zero)
    simpa using this
  have hident : ∀ᶠ h in 𝓝[>] (0 : ℝ), nn h ^ (-(1 - g / d)) * (Dvol / (2 * (2 * Real.pi) ^ d)) * (h⁻¹ ^ d * h ^ g) =
      Dvol ^ (g / d) / (2 * (2 * Real.pi) ^ d) * (nn h * h ^ d / Dvol) ^ (-(1 - g / d)) := by
    filter_upwards [hpos, hnpos] with h hh hnh
    have hdd : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [Real.div_rpow (by positivity) hD.le, Real.mul_rpow hnh.le (by positivity)]
    have e1 : (h ^ d) ^ (-(1 - g / d)) = h⁻¹ ^ d * h ^ g := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hh.le,
        ← Real.rpow_add hh]
      congr 1; field_simp; ring
    have e2 : Dvol ^ (g / d) / Dvol ^ (-(1 - g / d)) = Dvol := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hD.le, ← Real.rpow_add hD]
      have : g / d + -(-(1 - g / d)) = 1 := by ring
      rw [this, Real.rpow_one]
    rw [e1]
    have hDp : 0 < Dvol ^ (-(1 - g / d)) := Real.rpow_pos_of_pos hD _
    rw [show Dvol / (2 * (2 * Real.pi) ^ d) = Dvol ^ (g / d) / Dvol ^ (-(1 - g / d)) / (2 * (2 * Real.pi) ^ d) by
      rw [e2]]
    field_simp
  have hlim : Tendsto (fun h => ((nn h ^ (-(1 - g / d)) * (Dvol / (2 * (2 * Real.pi) ^ d)) * (h⁻¹ ^ d * h ^ g) : ℝ) : ℂ)
      * ∫ w in C, F h w) (𝓝[>] 0)
      (𝓝 (((Dvol ^ (g / d) / (2 * (2 * Real.pi) ^ d) : ℝ) : ℂ) * ∫ w in C, infoTr (Ginf w) (Mjinf w) (Mkinf w))) := by
    refine Tendsto.mul ?_ hDCT
    have h2 : Tendsto (fun h => Dvol ^ (g / d) / (2 * (2 * Real.pi) ^ d) * (nn h * h ^ d / Dvol) ^ (-(1 - g / d)))
        (𝓝[>] 0) (𝓝 (Dvol ^ (g / d) / (2 * (2 * Real.pi) ^ d))) := by
      simpa using hfac.const_mul (Dvol ^ (g / d) / (2 * (2 * Real.pi) ^ d))
    exact (Complex.continuous_ofReal.tendsto _).comp (h2.congr' (hident.mono fun h hh => hh.symm))
  refine hlim.congr' ?_
  filter_upwards [hsub] with h hs
  rw [hs]; push_cast; ring

/-- **`prop:gdpattern`, the statement for `I_h`.** If `n^{-(1-2γ_j/d)}J_{jj} → κ_{jj}`, `n^{-(1-2γ_k/d)}J_{kk} → κ_{kk}`,
`n^{-(1-(γ_j+γ_k)/d)}J_{jk} → κ_{jk}` and `(I_{jk} - J_{jk})/(J_{jj}J_{kk})^{1/2} → 0` (`Δ_h(I_h - J^per_h)Δ_h → 0`,
`thm:gdperiodic`, which needs `γ_j, γ_k < d/2`), then `n^{-(1-(γ_j+γ_k)/d)}I_{jk} → κ_{jk}`. -/
theorem prop_gdpattern_info {α : Type*} {l : Filter α} {nn Jjj Jkk Jjk Ijk : α → ℝ} {γj γk dd κjj κkk κjk : ℝ}
    (hn : ∀ᶠ x in l, 0 < nn x) (hjpos : ∀ᶠ x in l, 0 < Jjj x) (hkpos : ∀ᶠ x in l, 0 < Jkk x)
    (hjj : Tendsto (fun x => nn x ^ (-(1 - 2 * γj / dd)) * Jjj x) l (𝓝 κjj))
    (hkk : Tendsto (fun x => nn x ^ (-(1 - 2 * γk / dd)) * Jkk x) l (𝓝 κkk))
    (hjk : Tendsto (fun x => nn x ^ (-(1 - (γj + γk) / dd)) * Jjk x) l (𝓝 κjk))
    (hIJ : Tendsto (fun x => (Ijk x - Jjk x) / Real.sqrt (Jjj x * Jkk x)) l (𝓝 0)) :
    Tendsto (fun x => nn x ^ (-(1 - (γj + γk) / dd)) * Ijk x) l (𝓝 κjk) := by
  have hprod : Tendsto (fun x => (Ijk x - Jjk x) / Real.sqrt (Jjj x * Jkk x) *
      Real.sqrt (nn x ^ (-(1 - 2 * γj / dd)) * Jjj x * (nn x ^ (-(1 - 2 * γk / dd)) * Jkk x))) l (𝓝 0) := by
    have := hIJ.mul ((hjj.mul hkk).sqrt)
    simpa using this
  have e : ∀ᶠ x in l, nn x ^ (-(1 - (γj + γk) / dd)) * Ijk x = nn x ^ (-(1 - (γj + γk) / dd)) * Jjk x +
      (Ijk x - Jjk x) / Real.sqrt (Jjj x * Jkk x) *
        Real.sqrt (nn x ^ (-(1 - 2 * γj / dd)) * Jjj x * (nn x ^ (-(1 - 2 * γk / dd)) * Jkk x)) := by
    filter_upwards [hn, hjpos, hkpos] with x hx hj hk
    have hs : Real.sqrt (nn x ^ (-(1 - 2 * γj / dd)) * Jjj x * (nn x ^ (-(1 - 2 * γk / dd)) * Jkk x)) =
        nn x ^ (-(1 - (γj + γk) / dd)) * Real.sqrt (Jjj x * Jkk x) := by
      have e1 : nn x ^ (-(1 - 2 * γj / dd)) * Jjj x * (nn x ^ (-(1 - 2 * γk / dd)) * Jkk x) =
          (nn x ^ (-(1 - (γj + γk) / dd))) ^ 2 * (Jjj x * Jkk x) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        have : nn x ^ (-(1 - 2 * γj / dd)) * nn x ^ (-(1 - 2 * γk / dd)) =
            nn x ^ (-(1 - (γj + γk) / dd) * ((2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hx]; congr 1; push_cast; ring
        rw [← this]; ring
      rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hx.le _)]
    rw [hs]
    have : 0 < Real.sqrt (Jjj x * Jkk x) := Real.sqrt_pos.2 (mul_pos hj hk)
    field_simp; ring
  have := hjk.add hprod
  rw [add_zero] at this
  exact this.congr' (e.mono fun x hx => hx.symm)

end Pattern

end

end MLEJets.Part1Lower
