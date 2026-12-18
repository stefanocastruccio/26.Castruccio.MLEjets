import MLEJets.TVSumCells
import MLEJets.KLIdent
import MLEJets.GramTransfer

/-!
# `cor:kl-int`, `prop:kl-ID`(c) and `lem:tv-sum`(d) with the concrete lattice cells

The named hypothesis `TvSumBC` (`lem:tv-sum`(b),(c)) of `cor_kl_int`, `kl_ID_c` is derived from the concrete cells of
`aℤ^d ∩ {ρ ≤ |k| ≤ K}` (`lem_tv_sum_b`, `lem_tv_sum_c`):

* `EdiagC`, `ElatC`, `latN`: the error terms `E_diag`, `E_lat` of `lem:tv-sum` with explicit constants;
* `tvSumBC_of_cells`: `TvSumBC` for the test vectors indexed by `𝒦` (finite-rank form), from an envelope system;
* `card_latK_le'`: `ϖ#𝒦 ≤ (2K)^d |B_1|` (`K ≥ 0`);
* `kappaU_cell_asymp`: the asymptotic constant of `lem:tv-sum`(d) and `cor:kl-int`: for every `η' > 0` there is `ρ₀`
  such that for `ρ ≥ ρ₀` the model Gram bound `hGt` holds with `γ̃ = γ₀ + η'` (`γ₀ = L^d sup χ²/∫χ²`, from
  `gram_op_asymp`) and `(1+ε_W²)²κ_Uϖ⁻¹ ≥ ∫χ²/((2π)^d sup χ²) {1 - C(ε_U+ε_W) - 2√(η'/γ₀)}`, `C = 2 + 2/√γ₀`;
* `cor_kl_int_paper`: **`cor:kl-int`**; `kl_ID_c_paper`: **`prop:kl-ID`(c)**; `lem_tv_sum_d_paper`:
  **`lem:tv-sum`(d)** (finite-rank form, as `tv_sum_d`).

As in the finite-rank form of `lem:tv-generic` (`tv_generic_b`), the model vectors enter through
`|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)` with `e_k(g)` the `L²(f)` integral `ekC` of the tapered exponential `q_k/‖q_k‖`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.R1

open MeasureTheory Set GaussianLean.Taper GaussianLean Matrix
open scoped Classical

variable {d : ℕ}

/-- The exceptional set `N = {||ω|-ρ| ≤ r or ||ω|-K| ≤ r}` of `lem:tv-sum`(c). -/
def latN (d : ℕ) (ρ K r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {ω | |‖ω‖ - ρ| ≤ r ∨ |‖ω‖ - K| ≤ r}

/-- `E_diag = C ∫_{ρ/2≤|ω|≤2K} {R²o² + (τ_R² + ε'²)m²}` (`lem:tv-sum`(b)). -/
def EdiagC (d : ℕ) (C R τ ε' ρ K : ℝ) (m o : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  C * ∫ ω in closedAnnulus (ρ / 2) (2 * K), (R ^ 2 * o ω ^ 2 + (τ ^ 2 + ε' ^ 2) * m ω ^ 2)

/-- `E_lat = C ∫_{ρ/2≤|ω|≤2K} o(|c| + m) + C ∫_N (c² + m²)` (`lem:tv-sum`(c), `r = r_L`). -/
def ElatC (d : ℕ) (C r ρ K c : ℝ) (m o : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  C * (∫ ω in closedAnnulus (ρ / 2) (2 * K), o ω * (|c| + m ω)) + C * ∫ ω in latN d ρ K r, (c ^ 2 + m ω ^ 2)

/-- **`TvSumBC` from the lattice cells** (`lem:tv-sum`(b),(c) for the test vectors indexed by `𝒦`). -/
theorem tvSumBC_of_cells {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ →
      2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (cp ε' : ℝ) (gfun m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable gfun → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) gfun m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      ∀ σ : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ,
      (∀ k, |σ k - gfun (lcPt d (2 * Real.pi / L) k)| ≤
        ekC f χ gfun (lcPt d (2 * Real.pi / L) k) + dk (lcPt d (2 * Real.pi / L) k)) →
      TvSumBC ((2 * Real.pi / L) ^ d) σ (fun k => gfun (lcPt d (2 * Real.pi / L) k))
        (fun k => cp + gfun (lcPt d (2 * Real.pi / L) k)) (∫ ω in closedAnnulus ρ Kb, (cp + gfun ω) ^ 2)
        (ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb cp m o)
        (EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) := by
  obtain ⟨Cb, hCb, hb⟩ := lem_tv_sum_b hf hχ hne ha Cs
  obtain ⟨Cc, hCc, hc⟩ := lem_tv_sum_c (d := d) Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun ρ Kb R hR hRρ hrρ hρ1 cp ε' gfun m o dk hgm hmm hom henv hdk σ hσ => ?_⟩
  have hz : (fun ω => (0 : ℝ) + gfun ω) = gfun := funext fun ω => zero_add _
  refine ⟨?_, ?_⟩
  · have hb' := hb L ρ Kb R hL hR hRρ hrρ hρ1 0 gfun m o hmm hom henv
      (fun n => if h : n ∈ annIdx d (2 * Real.pi / L) ρ Kb then σ ⟨n, h⟩ else 0) dk ε'
      (fun n hn => by rw [dite_eq_left hn, hz]; simpa only [zero_add] using hσ ⟨n, hn⟩) hdk
    rw [EdiagC]
    refine le_trans (le_of_eq ?_) hb'
    congr 1
    rw [← Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left k.2, zero_add]
  · have hc' := hc ρ Kb hrρ hρ1 cp gfun m o hgm hmm hom henv
    rw [ElatC, latN]
    refine le_trans hc' (le_of_eq ?_)
    congr 1
    exact (Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb)
      fun n => (cp + gfun (lcPt d (2 * Real.pi / L) n)) ^ 2).symm

lemma lat_eq_lcPt (L : ℝ) (n : Fin d → ℤ) : lat L n = lcPt d (2 * Real.pi / L) n := rfl

/-- The count `ϖ#𝒦 ≤ (2K)^d|B_1|` for every `K ≥ 0` (`cor:kl-int`). -/
theorem card_latK_le' {L ρ K : ℝ} (hL : 0 < L) (hρ : 2 * (√d * (2 * Real.pi / L)) ≤ ρ) (hK : 0 ≤ K) :
    (2 * Real.pi / L) ^ d * (annIdx d (2 * Real.pi / L) ρ K).card ≤
      (2 * K) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have ha : 0 < 2 * Real.pi / L := by positivity
  rcases le_or_gt (√d * (2 * Real.pi / L)) K with h | h
  · exact card_latK_le hL h
  · have hS : annIdx d (2 * Real.pi / L) ρ K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rw [mem_annIdx ha] at hn
      have := Real.sqrt_nonneg (d : ℝ)
      nlinarith [hn.1, hn.2]
    rw [hS, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

/-- **The asymptotic constant of `lem:tv-sum`(d) and `cor:kl-int`** (under `ass:tr-density`(ii), `SlowVar`): with
`γ₀ = L^d B²/∫χ²` (`B ≥ sup|χ|`, the paper's `sup χ² = B²` for `B = sup|χ|`), for every `η' > 0` there is `ρ₀` such
that for test vectors indexed by `𝒦 ⊂ {|k| ≥ ρ₀}` whose model vectors realize the normalized taper Gram matrix
(`ũ_k·ũ_l = Re G̃_{kl}`), the Gram bound holds with `γ̃ = γ₀ + η'` and
`(1+ε_W²)²κ_U(γ̃)ϖ⁻¹ ≥ ∫χ²/((2π)^d B²) {1 - (2 + 2/√γ₀)(ε_U + ε_W) - 2√η'/√γ₀}`. -/
theorem kappaU_cell_asymp {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) :
    ∀ η' > 0, ∃ ρ₀ : ℝ, ∀ (ρ Kb : ℝ), ρ₀ ≤ ρ → ∀ {α : Type} [Fintype α]
      (ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → α → ℝ),
      (∀ k l, ut k ⬝ᵥ ut l = (TaperGrid.gramT f χ (lat L k.1) (lat L l.1)).re) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η') * ∑ k, c k ^ 2) ∧
      ∀ εW εU : ℝ, 0 ≤ εW → 0 ≤ εU →
        (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2) *
            (1 - (2 + 2 / Real.sqrt (L ^ d * B ^ 2 / ∫ x, χ x ^ 2)) * (εU + εW) -
              2 * Real.sqrt η' / Real.sqrt (L ^ d * B ^ 2 / ∫ x, χ x ^ 2)) ≤
          (1 + εW ^ 2) ^ 2 * kappaU εW εU (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η') *
            ((2 * Real.pi / L) ^ d)⁻¹ := by
  intro η' hη'
  obtain ⟨ρ₀, hρ₀⟩ := TaperGrid.hGt_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB η' hη'
  refine ⟨ρ₀, fun ρ Kb hρ α _ ut hut => ⟨?_, ?_⟩⟩
  · have ha : 0 < 2 * Real.pi / L := by positivity
    have hρk : ∀ k : ↥(annIdx d (2 * Real.pi / L) ρ Kb), ρ₀ ≤ ‖lat L k.1‖ := fun k => by
      rw [lat_eq_lcPt]; exact hρ.trans ((mem_annIdx ha k.1).1 k.2).1
    have h1 := @hρ₀ ↥(annIdx d (2 * Real.pi / L) ρ Kb) α _ _ (fun k => k.1) Subtype.val_injective hρk ut (fun k l => hut k l)
    exact h1
  · intro εW εU hW hU
    -- `∫χ² > 0`, `B > 0`
    have hcχ : Continuous χ := hχ.smooth.continuous
    obtain ⟨x0, hx0⟩ := hne
    have hI2 : 0 < ∫ x, χ x ^ 2 := by
      have hN0 := TaperGrid.integral_norm_sq_chiHat_pos hχ ⟨x0, hx0⟩
      rw [TaperGrid.integral_norm_sq_chiHat hχ] at hN0
      exact pos_of_mul_pos_right hN0 (by positivity)
    have hB0 : 0 < B := lt_of_lt_of_le (abs_pos.2 hx0) (hB x0)
    set I2 := ∫ x, χ x ^ 2
    set S2 := B ^ 2
    have hS2 : 0 < S2 := by positivity
    set γ0 := L ^ d * S2 / I2
    have hγ0 : 0 < γ0 := by positivity
    set κ := kappaU εW εU (γ0 + η')
    have hκ0 : 0 ≤ κ := by simp only [κ, kappaU]; positivity
    have hdiv := kappaU_div_cell (d := d) hL hI2 hS2 εW εU (γ0 + η')
    have hpre : 0 < I2 / ((2 * Real.pi) ^ d * S2) := by positivity
    have hA1 : 1 ≤ (1 + εW ^ 2) ^ 2 := by nlinarith [sq_nonneg εW, sq_nonneg (εW ^ 2)]
    have hϖ : 0 ≤ ((2 * Real.pi / L) ^ d)⁻¹ := by positivity
    have hmono : κ * ((2 * Real.pi / L) ^ d)⁻¹ ≤ (1 + εW ^ 2) ^ 2 * κ * ((2 * Real.pi / L) ^ d)⁻¹ := by
      have : 0 ≤ κ * ((2 * Real.pi / L) ^ d)⁻¹ := mul_nonneg hκ0 hϖ
      nlinarith
    refine le_trans ?_ hmono
    rw [hdiv]
    apply mul_le_mul_of_nonneg_left _ hpre.le
    rcases le_or_gt εW 1 with hW1 | hW1
    · exact kappaU_ratio_ge hγ0 hη'.le hU hW hW1
    · -- the bound is negative
      have hs : 0 ≤ 2 / Real.sqrt γ0 := by positivity
      have h1 : 1 < (2 + 2 / Real.sqrt γ0) * (εU + εW) := by nlinarith
      have : 0 ≤ γ0 * κ := mul_nonneg hγ0.le hκ0
      have : 0 ≤ 2 * Real.sqrt η' / Real.sqrt γ0 := by positivity
      linarith

section Paper

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **`cor:kl-int`** with the concrete lattice cells (finite-rank form of the test vectors, as `cor_kl_int`): for
`𝒦 = Λ ∩ {ρ ≤ |k| ≤ K}`, `ρ ≥ max{2R, 2r_L, 1}`, an envelope system `(m,o)` for `r_p = c_p + g_p` on `𝒦` with
`d_k(g_p) ≤ ε'm(k)`, and every `η ∈ (0,1]`,
`tr(E_p²) ≥ (1+ε_W²)²κ_Uϖ⁻¹{(1-η)(1+ε_W²)⁻²(∫_{ρ≤|ω|≤K} r_p² - E_lat) - 2η⁻¹E_diag - 2η⁻¹ε_W⁴ϖ#𝒦 r_n²}`, with
`E_lat`, `E_diag` of `lem:tv-sum` (constants depending only on `C_f`, `M_f`, `C_*`, `χ`, `L`, `d`), and
`ϖ#𝒦 ≤ (2K)^d|B_1|`. The asymptotic lower bound on `(1+ε_W²)²κ_Uϖ⁻¹` is `kappaU_cell_asymp`. -/
theorem cor_kl_int_paper {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ →
      2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ), Pi * Pi = Pi → Piᵀ = Pi →
      ∀ (gp : Matrix α α ℝ), gpᵀ = gp → ∀ (cp rn : ℝ) (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ)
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
      ∀ (ε' : ℝ) (gfun m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable gfun → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) gfun m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      (∀ k, |u k ⬝ᵥ (gp *ᵥ u k) - gfun (lcPt d (2 * Real.pi / L) k)| ≤
        ekC f χ gfun (lcPt d (2 * Real.pi / L) k) + dk (lcPt d (2 * Real.pi / L) k)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      (1 + εW ^ 2) ^ 2 * kappaU εW εU γt * ((2 * Real.pi / L) ^ d)⁻¹ *
          ((1 - η) / (1 + εW ^ 2) ^ 2 * ((∫ ω in closedAnnulus ρ Kb, (cp + gfun ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb cp m o) -
            2 / η * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o -
            2 / η * εW ^ 4 * (2 * Real.pi / L) ^ d * (Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb)) * rn ^ 2) ≤
        (Pi * symbolR gp cp rn * Pi * (Pi * symbolR gp cp rn * Pi)).trace ∧
      (0 ≤ Kb → (2 * Real.pi / L) ^ d * (Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb)) ≤
        (2 * Kb) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := tvSumBC_of_cells hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun ρ Kb R hR hRρ hrρ hρ1 Pi hP hPt gp hgp cp rn r u ut w εW εU γt hr0 hr1 hu hU hV
    hW hεW hεU hγt hGt hUt ε' gfun m o dk hgm hmm hom henv hdk hσ η hη0 hη1 => ⟨?_, fun hK => ?_⟩⟩
  · have hTv := hT ρ Kb R hR hRρ hrρ hρ1 cp ε' gfun m o dk hgm hmm hom henv hdk _ hσ
    exact cor_kl_int Pi hP hPt gp hgp cp rn r u ut w εW εU γt hr0 hr1 hu hU hV hW hεW hεU hγt hGt hUt _ _ _ _ _
      (by positivity) hTv η hη0 hη1
  · rw [Fintype.card_coe]
    exact card_latK_le' hL hrρ hK

/-- **`prop:kl-ID`(c)** with the concrete lattice cells: the hypotheses of `kl_ID_c` with `E_lat`, `E_diag` those of
`lem:tv-sum` for the envelope system of `r_p` (`TvSumBC` discharged by `tvSumBC_of_cells`). -/
theorem kl_ID_c_paper {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ →
      2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ), Pi * Pi = Pi → Piᵀ = Pi →
      ∀ (gp : Matrix α α ℝ), gpᵀ = gp → ∀ (cp rn : ℝ) (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ)
        (u ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → α → ℝ) (w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → β → ℝ)
        (εW εU γt : ℝ),
      (∀ k, 0 < r k) → (∀ k, r k ≤ 1) → (∀ k, u k ⬝ᵥ u k = 1) →
      (∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1) →
      (∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ,
        (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤ εW ^ 2 * ∑ k, c k ^ 2) →
      0 ≤ εW → 0 ≤ εU → 1 ≤ γt →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ,
        (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ,
        (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2) →
      ∀ (ε' : ℝ) (gfun m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable gfun → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) gfun m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      (∀ k, |u k ⬝ᵥ (gp *ᵥ u k) - gfun (lcPt d (2 * Real.pi / L) k)| ≤
        ekC f χ gfun (lcPt d (2 * Real.pi / L) k) + dk (lcPt d (2 * Real.pi / L) k)) →
      ∀ {CW c₁ C₁ Q : ℝ}, εW ≤ CW →
      ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb cp m o +
          8 * (1 + CW ^ 2) ^ 2 * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o ≤ c₁ * Q / 2 + C₁ →
      (1 / 2 * kappaU εW εU γt * ((2 * Real.pi / L) ^ d)⁻¹) *
          ((∫ ω in closedAnnulus ρ Kb, (cp + gfun ω) ^ 2) - c₁ * Q / 2 - C₁) -
        (4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 / (2 * Real.pi / L) ^ d) *
          ((2 * Real.pi / L) ^ d * Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb)) * rn ^ 2 ≤
        (Pi * symbolR gp cp rn * Pi * (Pi * symbolR gp cp rn * Pi)).trace := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := tvSumBC_of_cells hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun ρ Kb R hR hRρ hrρ hρ1 Pi hP hPt gp hgp cp rn r u ut w εW εU γt hr0 hr1 hu hU hV
    hW hεW hεU hγt hGt hUt ε' gfun m o dk hgm hmm hom henv hdk hσ CW c₁ C₁ Q hCW hE => ?_⟩
  have hTv := hT ρ Kb R hR hRρ hrρ hρ1 cp ε' gfun m o dk hgm hmm hom henv hdk _ hσ
  exact kl_ID_c Pi hP hPt gp hgp cp rn r u ut w εW εU γt hr0 hr1 hu hU hV hW hεW hεU hγt hGt hUt _ _ _ _ _
    (by positivity) hTv hCW hE

/-- **`lem:tv-sum`(d)** with the concrete lattice cells (finite-rank form, as `tv_sum_d`): for `g = c + g'` with an
envelope system on `𝒦` and `d_k(g) ≤ ε'm(k)`, for every `η ∈ (0,1]`,
`tr{Π(g⊕0)Π(g⊕0)} ≥ κ_Uϖ⁻¹{(1-η)(∫_{ρ≤|ω|≤K} g² - E_lat) - η⁻¹E_diag}`. The constant is `kappaU_cell_asymp`. -/
theorem lem_tv_sum_d_paper {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ →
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
  refine ⟨Cb, Cc, hCb, hCc, fun ρ Kb R hR hRρ hrρ hρ1 Pi hP hPt gp hgp r u ut w εW εU γt hr0 hr1 hu hU hV
    hW hεW hεU hγt hGt hUt c ε' g' m o dk hgm hmm hom henv hdk hσ η hη0 hη1 => ?_⟩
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

end Paper

end GaussianLean.R1
