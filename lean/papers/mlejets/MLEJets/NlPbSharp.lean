import MLEJets.NlPbLower
import MLEJets.KLIntPaper
import MLEJets.LowerHilbert

/-!
# `eq:pb-lower` on the concrete noisy model with the sharp constant (`prop:nlboundary`, general `M`)

Paper: `supp/part2.tex`, proof of `prop:nlboundary` (*`σ_ε²` known*): the displayed lower bound
`vᵀIₙv ≥ ∫χ²/{2(2π)^d sup χ²}·{1 − CM^{-β} − o(1)}·{…}`, where the factor `1 − CM^{-β}` comes from
`ε_W = σ_ε ε_N`, `ε_N² ≤ CM^{-2β}` (`lem:tv-noise`), in `κ_Uϖ⁻¹`.

`noisy_pb_lower_fixed` (NlPbLower) has a fixed constant `κ = κ_U(σC_N, 1, γ₀+1)ϖ⁻¹` (the paper's `M = 1`). Here the
constant is the asymptotic one of `kappaU_cell_asymp`, with the noise:

* `kappa_noise_alg`: from `(1+t)²κ ≥ X(1−θ)` (`t = ε_W²`), `κ ≥ X(1 − θ − 2t)`.
* **`noisy_pb_lower_sharp`**: for every `η' > 0` there is `ρ₁` such that, from the noisy Construction 2
  (`Constr2HypCN`), eventually, for every `v` of the jet span,
  `X_j(1 − c₁(ε_U + σε_N) − 2σ²ε_N² − c₂√η')·{(1−η)(∫_{ρ≤|ω|≤K'}s_v² − E_lat) − η⁻¹E_diag} ≤ vᵀIₙv`
  for every `0 ≤ X_j ≤ ∫χ²/{2(2π)^dB²}` (`c₁ = 2 + 2/√γ₀`, `c₂ = 2/√γ₀`, `γ₀ = L^dB²/∫χ²`).
* **`noisy_pb_lower_sharp_seq`**: the same with a diagonal choice `η'_n → 0` and `ρ_n → ∞`:
  `X_j(1 − c₁σε_N − 2σ²ε_N² − o_n){…} ≤ vᵀIₙv` with `o_n → 0`. With `ε_N ≤ CM^{-β}` this is the factor
  `1 − C_mM^{-β} − o(1)` of the display `hpb` of `P2_prop_nlboundary_covAt`.
* `jetInfo`, `jetInfo_quad`: the jet block `(I_{n,ab})_{a,b ≤ q}` of the noisy information;
  `vᵀI^{jet}v = (v,0)ᵀIₙ(v,0)`.
* **`noisy_traceLinkHyp`**: the noiseless trace-link input `TraceLinkHyp` (`LowerHilbert`) holds for the jet block
  of the noisy information, with the loss `a' = c₁σε̄ + 2σ²ε̄²` (`ε_N ≤ ε̄` eventually). With
  `lowerStepInputs_of_boundary`, `lowerStepInputs_rescale` and `gd_thm_lower_loss` (`LowerRescale`), this is the route
  to the sharp constant of `prop:nlboundary` on `ass:design` designs.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper
  GaussianLean.L2CosSin GaussianLean.L2Compression MLEJets.Part1Lower

/-- From `(1+t)²κ ≥ X(1−θ)` with `t ≥ 0`, `θ ≥ 0`, `θ + 2t ≤ 1`: `κ ≥ X(1−θ−2t)`. -/
lemma kappa_noise_alg {X κ θ t : ℝ} (hX : 0 ≤ X) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hθt : θ + 2 * t ≤ 1)
    (h : X * (1 - θ) ≤ (1 + t) ^ 2 * κ) : X * (1 - θ - 2 * t) ≤ κ := by
  have key : (1 - θ - 2 * t) * (1 + t) ^ 2 ≤ 1 - θ := by
    have e : 1 - θ - (1 - θ - 2 * t) * (1 + t) ^ 2 =
        t * (2 * θ + t * (3 + θ) + 2 * t ^ 2) := by ring
    have : 0 ≤ t * (2 * θ + t * (3 + θ) + 2 * t ^ 2) := by positivity
    linarith
  have h1 : X * (1 - θ - 2 * t) * (1 + t) ^ 2 ≤ κ * (1 + t) ^ 2 := by
    calc X * (1 - θ - 2 * t) * (1 + t) ^ 2 = X * ((1 - θ - 2 * t) * (1 + t) ^ 2) := by ring
      _ ≤ X * (1 - θ) := mul_le_mul_of_nonneg_left key hX
      _ ≤ (1 + t) ^ 2 * κ := h
      _ = κ * (1 + t) ^ 2 := by ring
  exact le_of_mul_le_mul_right h1 (by positivity)

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- **`eq:pb-lower` on the noisy model with the sharp constant, at fixed `η'`.** -/
theorem noisy_pb_lower_sharp (hσ : 0 < σ0sq) (γ : Fin q → ℝ) (C₀ : ℝ) {Cf Mf : ℝ}
    (hf : DensityRatio (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) Cf Mf)
    (hii : SlowVar (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ} (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ)
    (henv : ∀ (S : Set E) (vj : Fin q → ℝ), EnvSys S (fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
      (powM C₀ (fun b => |vj b|) γ) (powO C₀ (fun b => |vj b|) γ) Cs) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ η' > 0, ∃ ρ₁ : ℝ, ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (K n))
      (_ : ∀ n, Function.Injective (e n)) (Wh' : ((P.cov K x fun _ _ => 1).sub k e).Whitening)
      (Kp ρ ε' εU εN : ℕ → ℝ),
      Constr2HypCN (P.cov K x fun _ _ => 1) k e Wh' (P.DrE fun _ _ => 1)
        (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) γ C₀ χ L Kp ρ ε' εU εN →
      (∀ n, 0 ≤ εU n) → (∀ n, 0 ≤ εN n) →
      ∀ R η Xj : ℝ, 0 ≤ R → 0 < η → η ≤ 1 → 0 ≤ Xj →
      Xj ≤ (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2) / 2 →
      (∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n) →
      ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
        (2 + 2 / Real.sqrt (L ^ d * B ^ 2 / ∫ x, χ x ^ 2)) * (εU n + Real.sqrt σ0sq * εN n) +
          2 * (Real.sqrt σ0sq * εN n) ^ 2 +
          2 * Real.sqrt η' / Real.sqrt (L ^ d * B ^ 2 / ∫ x, χ x ^ 2) ≤ 1 →
        Xj * (1 - ((2 + 2 / Real.sqrt (L ^ d * B ^ 2 / ∫ x, χ x ^ 2)) * (εU n + Real.sqrt σ0sq * εN n) +
            2 * (Real.sqrt σ0sq * εN n) ^ 2 +
            2 * Real.sqrt η' / Real.sqrt (L ^ d * B ^ 2 / ∫ x, χ x ^ 2))) *
          ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n),
              (∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b.castSucc|) γ)
              (powO C₀ (fun b => |v b.castSucc|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n)
              (powM C₀ (fun b => |v b.castSucc|) γ) (powO C₀ (fun b => |v b.castSucc|) γ)) ≤
        v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := P.noisy_tv_rawInfo K x σ0sq hσ hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun η' hη' => ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := kappaU_cell_asymp hf hii hχ hne c0 hL hsupp hB η' hη'
  obtain ⟨ρ₂, hρ₂⟩ := hGt_pair_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB η' hη'
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set X2 : ℝ := (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2) with hX2
  have hX20 : 0 ≤ X2 := div_nonneg (integral_nonneg fun x => sq_nonneg _) (by positivity)
  refine ⟨max ρ₀ ρ₂, fun k e he Wh' Kp ρ ε' εU εN hC hεU0 hεN0 R η Xj hR hη0 hη1 hXj0 hXj hρ => ?_⟩
  filter_upwards [hC, hρ] with n hn hρn v hv hθ1
  obtain ⟨M', u, ut, hu1, hgram, hclose, hray, hnoise⟩ := hn
  have h1 := (le_max_left _ _).trans hρn
  have h2 := (le_max_right _ _).trans hρn
  have h0 := (le_max_left _ _).trans h1
  set W : Matrix (Fin (k n)) (Fin (k n)) ℝ := Wh'.W n with hWdef
  have hWi : W⁻¹ * W = 1 := nonsing_inv_mul W (Wh'.unit n)
  have hWi' : W * W⁻¹ = 1 := mul_nonsing_inv W (Wh'.unit n)
  have hW : W * Wᵀ = specCov volume (x n ∘ e n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) := Wh'.eq_f0 n
  set Ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) × Fin 2 → (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M') → ℝ :=
    fun p => rvec (unitTwo p.2 • ut p.1) with hUtdef
  have hgramR : ∀ p p', Ut p ⬝ᵥ Ut p' = ((star (unitTwo p.2) * unitTwo p'.2) *
      TaperGrid.gramT (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) χ (lat L p.1.1) (lat L p'.1.1)).re := by
    intro p p'
    simp only [Ut, rvec_dot, star_smul_dot_smul, hgram]
    rfl
  have hgram0 : ∀ i l, Ut (i, 0) ⬝ᵥ Ut (l, 0) =
      (TaperGrid.gramT (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) χ (lat L i.1) (lat L l.1)).re := by
    intro i l
    rw [hgramR]; simp [unitTwo]
  have hGt := hρ₂ (ρ n) (Kp n) ((le_max_right _ _).trans h0) Ut hgramR
  obtain ⟨-, hκ⟩ := hρ₀ (ρ n) (Kp n) ((le_max_left _ _).trans h0) (fun i => Ut (i, 0)) hgram0
  set εW := Real.sqrt σ0sq * εN n with hεW
  have hεW0 : 0 ≤ εW := mul_nonneg (Real.sqrt_nonneg _) (hεN0 n)
  have hκ' := hκ εW (εU n) hεW0 (hεU0 n)
  have hclR : ∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) × Fin 2 → ℝ,
      (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - Ut p)) ⬝ᵥ
        (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - Ut p)) ≤
          εU n ^ 2 * ∑ p, c p ^ 2 := by
    intro c
    have := rvec_pair_close c (fun i => (Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ)) ut
    simp only [Ut]
    rw [this, ← sum_norm_sq_pair]
    exact hclose _
  set vj : Fin q → ℝ := fun b => v b.castSucc
  set g : E → ℝ := fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) with hgdef
  have hgm : Measurable g := Finset.measurable_sum _ fun b _ => (P.measD _ _ _).const_mul _
  have hcomp := P.compress_eq_l2Mat K x (P.rawDF_integrable) n hv (e n) W⁻¹ g hgm (P.jet_symbol_eq hv)
  have hsv : ∀ ω, Bridge.P1CovData.sv (P.DrE fun _ _ => 1) n (P.cov K x fun _ _ => 1).η0 vj ω = g ω :=
    fun ω => P.sv_one_eq n vj ω
  have hray' : ∀ i, |(star (u i) ⬝ᵥ ((W⁻¹ * (P.rawDSv K x n v).submatrix (e n) (e n) * W⁻¹ᵀ).map
      (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re - (0 + g (lcPt d (2 * Real.pi / L) i.1))| ≤
      ekC (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) χ (fun ω => 0 + g ω) (lcPt d (2 * Real.pi / L) i.1) +
        (fun ω => ε' n * powM C₀ (fun b => |vj b|) γ ω) (lcPt d (2 * Real.pi / L) i.1) := by
    intro i
    have := hray vj i
    simp only [hsv] at this
    rw [hcomp]
    simp only [zero_add]
    exact this
  have hT' := hT n v (k n) (e n) (he n) W W⁻¹ hWi hWi' hW M' (ρ n) (Kp n) R hR
    ((le_max_right _ _).trans h1) ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) u Ut (εN n) (εU n)
    (γ₀ + η') hu1 hnoise (hεN0 n) (hεU0 n) (by positivity) hGt hclR 0 (ε' n) g
    (powM C₀ (fun b => |vj b|) γ) (powO C₀ (fun b => |vj b|) γ) (fun ω => ε' n * powM C₀ (fun b => |vj b|) γ ω)
    hgm (continuous_powM _ _ _).measurable (continuous_powO _ _ _).measurable (henv _ vj) (fun _ _ => le_rfl)
    hray' η hη0 hη1
  simp only [zero_add] at hT'
  set Br := (1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), g ω ^ 2) -
      ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |vj b|) γ)
        (powO C₀ (fun b => |vj b|) γ)) -
    η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n) (powM C₀ (fun b => |vj b|) γ)
      (powO C₀ (fun b => |vj b|) γ) with hBr
  set κ := kappaU εW (εU n) (γ₀ + η') * ((2 * Real.pi / L) ^ d)⁻¹ with hκdef
  set θ := (2 + 2 / Real.sqrt γ₀) * (εU n + εW) + 2 * Real.sqrt η' / Real.sqrt γ₀ with hθdef
  have hθ0 : 0 ≤ θ := by
    have := hεU0 n
    positivity
  have hκX : X2 * (1 - θ) ≤ (1 + εW ^ 2) ^ 2 * κ := by
    refine le_trans (le_of_eq ?_) (hκ'.trans (le_of_eq ?_))
    · simp only [X2, θ]; ring
    · simp only [κ]; ring
  have hθt : θ + 2 * εW ^ 2 ≤ 1 := by
    have : θ + 2 * εW ^ 2 = (2 + 2 / Real.sqrt γ₀) * (εU n + εW) + 2 * εW ^ 2 +
        2 * Real.sqrt η' / Real.sqrt γ₀ := by simp only [θ]; ring
    rw [this]; exact hθ1
  have hXκ := kappa_noise_alg hX20 (sq_nonneg εW) hθ0 hθt hκX
  have hI := P.rawInfo_quad_nonneg K x σ0sq hσ n v
  have hgoal : Xj * (1 - (θ + 2 * εW ^ 2)) * Br ≤ v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
    have ha0 : 0 ≤ 1 - (θ + 2 * εW ^ 2) := by linarith
    rcases le_or_gt 0 Br with hB0 | hB0
    · have e1 : Xj * (1 - (θ + 2 * εW ^ 2)) ≤ X2 / 2 * (1 - (θ + 2 * εW ^ 2)) :=
        mul_le_mul_of_nonneg_right hXj ha0
      have e2 : X2 / 2 * (1 - (θ + 2 * εW ^ 2)) ≤ κ / 2 := by
        have : X2 * (1 - θ - 2 * εW ^ 2) = X2 * (1 - (θ + 2 * εW ^ 2)) := by ring
        linarith
      have e3 := mul_le_mul_of_nonneg_right (e1.trans e2) hB0
      linarith
    · have : Xj * (1 - (θ + 2 * εW ^ 2)) * Br ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hXj0 ha0) hB0.le
      linarith
  refine le_trans (le_of_eq ?_) hgoal
  simp only [θ, εW, Br, g, vj]
  ring

set_option maxHeartbeats 2000000 in
/-- **`eq:pb-lower` on the noisy model with the sharp constant**, `η'_n → 0` by a diagonal choice and `ρ_n → ∞`:
`X_j(1 − c₁σε_N − 2σ²ε_N² − o_n){(1−η)(∫_{ρ≤|ω|≤K'}s_v² − E_lat) − η⁻¹E_diag} ≤ vᵀIₙv`, `o_n → 0`, eventually and
for every `v` of the jet span. -/
theorem noisy_pb_lower_sharp_seq (hσ : 0 < σ0sq) (γ : Fin q → ℝ) (C₀ : ℝ) {Cf Mf : ℝ}
    (hf : DensityRatio (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) Cf Mf)
    (hii : SlowVar (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ} (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ)
    (henv : ∀ (S : Set E) (vj : Fin q → ℝ), EnvSys S (fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
      (powM C₀ (fun b => |vj b|) γ) (powO C₀ (fun b => |vj b|) γ) Cs) :
    ∃ Cb Cc c₁ : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ 0 ≤ c₁ ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (K n))
      (_ : ∀ n, Function.Injective (e n)) (Wh' : ((P.cov K x fun _ _ => 1).sub k e).Whitening)
      (Kp ρ ε' εU εN : ℕ → ℝ),
      Constr2HypCN (P.cov K x fun _ _ => 1) k e Wh' (P.DrE fun _ _ => 1)
        (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) γ C₀ χ L Kp ρ ε' εU εN →
      (∀ n, 0 ≤ εU n) → Tendsto εU atTop (𝓝 0) → (∀ n, 0 ≤ εN n) → Tendsto ρ atTop atTop →
      ∀ R η Xj : ℝ, 0 ≤ R → 0 < η → η ≤ 1 → 0 ≤ Xj →
      Xj ≤ (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2) / 2 →
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
        c₁ * (Real.sqrt σ0sq * εN n) + 2 * (Real.sqrt σ0sq * εN n) ^ 2 + o n ≤ 1 →
        Xj * (1 - (c₁ * (Real.sqrt σ0sq * εN n) + 2 * (Real.sqrt σ0sq * εN n) ^ 2 + o n)) *
          ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n),
              (∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b.castSucc|) γ)
              (powO C₀ (fun b => |v b.castSucc|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n)
              (powM C₀ (fun b => |v b.castSucc|) γ) (powO C₀ (fun b => |v b.castSucc|) γ)) ≤
        v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
  obtain ⟨Cb, Cc, hCb, hCc, hS⟩ := P.noisy_pb_lower_sharp K x σ0sq hσ γ C₀ hf hii hχ hne c0 hL hsupp hB ha Cs henv
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2)
  set c₁ : ℝ := 2 + 2 / Real.sqrt γ₀
  set c₂ : ℝ := 2 / Real.sqrt γ₀
  have hc₁ : 0 ≤ c₁ := by positivity
  refine ⟨Cb, Cc, c₁, hCb, hCc, hc₁, fun k e he Wh' Kp ρ ε' εU εN hC hεU0 hεU hεN0 hρ R η Xj hR hη0 hη1 hXj0
    hXj => ?_⟩
  have hkey : ∀ η' > 0, ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₁ * (εU n + Real.sqrt σ0sq * εN n) + 2 * (Real.sqrt σ0sq * εN n) ^ 2 + c₂ * Real.sqrt η' ≤ 1 →
      Xj * (1 - (c₁ * (εU n + Real.sqrt σ0sq * εN n) + 2 * (Real.sqrt σ0sq * εN n) ^ 2 + c₂ * Real.sqrt η')) *
          ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n),
              (∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b.castSucc|) γ)
              (powO C₀ (fun b => |v b.castSucc|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n)
              (powM C₀ (fun b => |v b.castSucc|) γ) (powO C₀ (fun b => |v b.castSucc|) γ)) ≤
        v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
    intro η' hη'
    obtain ⟨ρ₁, hρ₁⟩ := hS η' hη'
    have h := hρ₁ k e he Wh' Kp ρ ε' εU εN hC hεU0 hεN0 R η Xj hR hη0 hη1 hXj0 hXj
      (hρ.eventually_ge_atTop _)
    filter_upwards [h] with n hn v hv hθ
    have e1 : c₂ * Real.sqrt η' = 2 * Real.sqrt η' / Real.sqrt γ₀ := by simp only [c₂]; ring
    rw [e1] at hθ ⊢
    exact hn v hv hθ
  obtain ⟨eη, -, heη, hev⟩ := exists_seq_tendsto_zero_of_forall_eventually _ hkey
  have hoT : Tendsto (fun n => c₁ * εU n + c₂ * Real.sqrt (eη n)) atTop (𝓝 0) := by
    have := (hεU.const_mul c₁).add ((heη.sqrt).const_mul c₂)
    simpa using this
  refine ⟨fun n => c₁ * εU n + c₂ * Real.sqrt (eη n), hoT, ?_⟩
  filter_upwards [hev] with n hn v hv h1
  have e : c₁ * (Real.sqrt σ0sq * εN n) + 2 * (Real.sqrt σ0sq * εN n) ^ 2 + (c₁ * εU n + c₂ * Real.sqrt (eη n)) =
      c₁ * (εU n + Real.sqrt σ0sq * εN n) + 2 * (Real.sqrt σ0sq * εN n) ^ 2 + c₂ * Real.sqrt (eη n) := by ring
  rw [e] at h1 ⊢
  exact hn v hv h1

/-- The jet block of the noisy information. -/
def jetInfo (n : ℕ) : Matrix (Fin q) (Fin q) ℝ := fun a b => P.rawInfo K x σ0sq n a.castSucc b.castSucc

lemma jetInfo_quad (n : ℕ) (v : Fin q → ℝ) :
    v ⬝ᵥ (P.jetInfo K x σ0sq n *ᵥ v) =
      (Fin.snoc v 0 : Fin (q + 1) → ℝ) ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ (Fin.snoc v 0 : Fin (q + 1) → ℝ)) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, mul_zero,
    add_zero, jetInfo]

set_option maxHeartbeats 2000000 in
/-- **`TraceLinkHyp` for the jet block of the noisy information** (Steps 1–2 of `prop:nlboundary` with the loss
`a' = c₁σε̄ + 2σ²ε̄²` from `ε_N ≤ ε̄`). -/
theorem noisy_traceLinkHyp (hσ : 0 < σ0sq) (γ : Fin q → ℝ) (C₀ : ℝ) {Cf Mf : ℝ}
    (hf : DensityRatio (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) Cf Mf)
    (hii : SlowVar (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ} (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ)
    (henv : ∀ (S : Set E) (vj : Fin q → ℝ), EnvSys S (fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
      (powM C₀ (fun b => |vj b|) γ) (powO C₀ (fun b => |vj b|) γ) Cs) :
    ∃ Cb Cc c₁ : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ 0 ≤ c₁ ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (K n))
      (_ : ∀ n, Function.Injective (e n)) (Wh' : ((P.cov K x fun _ _ => 1).sub k e).Whitening)
      (Kp ρ ε' εU εN : ℕ → ℝ),
      Constr2HypCN (P.cov K x fun _ _ => 1) k e Wh' (P.DrE fun _ _ => 1)
        (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) γ C₀ χ L Kp ρ ε' εU εN →
      (∀ n, 0 ≤ εU n) → Tendsto εU atTop (𝓝 0) → (∀ n, 0 ≤ εN n) → Tendsto ρ atTop atTop →
      ∀ εb : ℝ, (∀ᶠ n in atTop, εN n ≤ εb) →
      c₁ * (Real.sqrt σ0sq * εb) + 2 * (Real.sqrt σ0sq * εb) ^ 2 < 1 →
      ∀ R η Xj : ℝ, 0 ≤ R → 0 < η → η ≤ 1 → 0 ≤ Xj →
      Xj ≤ (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2) / 2 → ∀ J : Fin q,
      TraceLinkHyp (P.jetInfo K x σ0sq) J (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) γ Cc Cb C₀
        (√d * (2 * Real.pi / L)) R (tauR (angFT (cplx χ)) aτ R)
        (c₁ * (Real.sqrt σ0sq * εb) + 2 * (Real.sqrt σ0sq * εb) ^ 2) Xj η Kp ρ ε' := by
  obtain ⟨Cb, Cc, c₁, hCb, hCc, hc₁, hS⟩ :=
    P.noisy_pb_lower_sharp_seq K x σ0sq hσ γ C₀ hf hii hχ hne c0 hL hsupp hB ha Cs henv
  refine ⟨Cb, Cc, c₁, hCb, hCc, hc₁, fun k e he Wh' Kp ρ ε' εU εN hC hεU0 hεU hεN0 hρ εb hεb ha'1 R η Xj hR
    hη0 hη1 hXj0 hXj J => ?_⟩
  obtain ⟨o, ho, hev⟩ := hS k e he Wh' Kp ρ ε' εU εN hC hεU0 hεU hεN0 hρ R η Xj hR hη0 hη1 hXj0 hXj
  set a' := c₁ * (Real.sqrt σ0sq * εb) + 2 * (Real.sqrt σ0sq * εb) ^ 2 with ha'
  refine ⟨o, ho, ?_⟩
  have hsm : ∀ᶠ n in atTop, |o n| ≤ 1 - a' := by
    have h := ho.abs; rw [abs_zero] at h; exact h.eventually (ge_mem_nhds (by linarith))
  filter_upwards [hev, hεb, hsm] with n hn hεn hon v _
  set v' : Fin (q + 1) → ℝ := Fin.snoc v 0 with hv'
  have hv'l : v' (Fin.last q) = 0 := by simp [v']
  have hv'c : ∀ b : Fin q, v' b.castSucc = v b := fun b => by simp [v']
  set t := c₁ * (Real.sqrt σ0sq * εN n) + 2 * (Real.sqrt σ0sq * εN n) ^ 2 with ht
  have hσs := Real.sqrt_nonneg σ0sq
  have hta : t ≤ a' := by
    have h1 : Real.sqrt σ0sq * εN n ≤ Real.sqrt σ0sq * εb := mul_le_mul_of_nonneg_left hεn hσs
    have h0 : 0 ≤ Real.sqrt σ0sq * εN n := mul_nonneg hσs (hεN0 n)
    have h2 : (Real.sqrt σ0sq * εN n) ^ 2 ≤ (Real.sqrt σ0sq * εb) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 := mul_le_mul_of_nonneg_left h1 hc₁
    simp only [t, a']; linarith
  have hle := le_abs_self (o n)
  have H := hn v' hv'l (by linarith)
  simp only [hv'c] at H
  rw [jetInfo_quad]
  set Br := (1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), (∑ b : Fin q, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2) -
      ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b|) γ)
        (powO C₀ (fun b => |v b|) γ)) -
    η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n) (powM C₀ (fun b => |v b|) γ)
      (powO C₀ (fun b => |v b|) γ) with hBr
  show Xj * (1 - a' - o n) * Br ≤ _
  rcases le_or_gt 0 Br with hB0 | hB0
  · refine le_trans ?_ H
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hXj0) hB0
  · have : Xj * (1 - a' - o n) * Br ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hXj0 (by linarith)) hB0.le
    exact this.trans (P.rawInfo_quad_nonneg K x σ0sq hσ n v')

end MLEJets.Bridge.P1ScoreFamily
