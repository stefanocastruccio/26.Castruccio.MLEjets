import MLEJets.NlTestVec
import MLEJets.Constr2Noise

/-!
# `eq:pb-lower` on the concrete noisy model, before the `E_lat`/`E_diag` bookkeeping

Paper: `supp/part2.tex`, proof of `prop:nlorders`, *The lower bound in direction `v`*, with `M = 1`.

* `kappaU_anti`: `κ_U(ε_W, ε_U, γ̃)` is antitone in `ε_W, ε_U ≥ 0`, so `ε_W = σ₀ε_N ≤ σ₀C_N`, `ε_U ≤ 1`,
  `γ̃ = γ₀ + 1` give a fixed `κ = κ_U(σ₀C_N, 1, γ₀+1)ϖ⁻¹ > 0` (the paper's `κ_Uϖ⁻¹ ≥ c` at `M = 1`).
* `rawInfo_quad_nonneg`, `rawDF_integrable`, `jet_symbol_eq`: the noisy information is PSD; the jet densities
  `∂_{θ_a}ℓ₀f₀` are integrable; on the jet span `s_v f₀ = ∑_a v_a∂_{θ_a}ℓ₀f₀` with `s_v = ∑_b v_b∂_bℓ₀`.
* **`noisy_pb_lower_fixed`**: there are `κ > 0`, `C_b, C_c`, `ρ₁` such that, from `Constr2HypCN` on the family's
  Part 1 data with `Δ = 1` (noisy Construction 2, `ε_N ≤ C_N`, `ε_U → 0`, `ρ ≥ max(ρ₁, 2R, 2r_L, 1)`, e.g. the
  paper's fixed `ρ(R)`) and the power envelope system of `s_v`, there are `κ > 0`, `C_b, C_c` with,
  for all `R ≥ 0`, `η ∈ (0,1]`, eventually in `n` and for every `v` of the jet span,
  `κ{(1−η)(∫_{ρ≤|ω|≤K'}s_v² − E_lat) − η⁻¹E_diag} ≤ 2vᵀIₙv` (`noisy_tv_rawInfo`; Gram bound
  `hGt_pair_of_gram_op_asymp` at `η' = 1`; model closeness `rvec_pair_close`; Rayleigh clause `compress_eq_l2Mat`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open GaussianLean.R1

/-- `κ_U` is antitone in `ε_W, ε_U ≥ 0` (for `γ̃ > 0`). -/
lemma kappaU_anti {a a' b b' γt : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b) (hbb : b ≤ b') (hγ : 0 < γt) :
    kappaU a' b' γt ≤ kappaU a b γt := by
  unfold kappaU
  have hs : 0 < Real.sqrt γt := Real.sqrt_pos.2 hγ
  have h1 : (1 + a ^ 2) ^ 2 ≤ (1 + a' ^ 2) ^ 2 := by gcongr
  have h2 : (Real.sqrt γt + b + a) ^ 2 ≤ (Real.sqrt γt + b' + a') ^ 2 := by gcongr
  exact mul_le_mul (inv_anti₀ (by positivity) h1) (inv_anti₀ (by positivity) h2) (by positivity) (by positivity)

lemma kappaU_pos' {a b γt : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 < γt) : 0 < kappaU a b γt := by
  unfold kappaU
  have hs : 0 < Real.sqrt γt := Real.sqrt_pos.2 hγ
  positivity

end MLEJets.Part1Lower

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper
  GaussianLean.L2CosSin GaussianLean.L2Compression MLEJets.Part1Lower

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The noisy information is positive semidefinite. -/
lemma rawInfo_quad_nonneg (hσ : 0 < σ0sq) (n : ℕ) (v : Fin (q + 1) → ℝ) :
    0 ≤ v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
  have hq : v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) =
      ((P.S0 K x σ0sq n)⁻¹ * P.rawDSv K x n v * (P.S0 K x σ0sq n)⁻¹ * P.rawDSv K x n v).trace / 2 :=
    quad_info_eq _ _ v
  rw [hq]
  exact div_nonneg (trace_inv_mul_inv_self_nonneg _ _ (P.S0_posDef K x σ0sq hσ n) (P.rawDSv_symm K x n v))
    zero_le_two

/-- The jet densities `∂_{θ_a}ℓ₀f₀` are integrable (`|∂_aℓ₀| ≤ C_ℓw_{γ_a} ≤ C_ℓ`). -/
lemma rawDF_integrable (a : Fin (q + 1)) : Integrable (P.rawDF a) := by
  unfold rawDF
  split_ifs with h
  · exact integrable_zero _ _ _
  · refine ((P.integrable_exp P.θ0 P.η0).const_mul P.Cℓ).mono'
      ((P.measD _ _ _).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem (a.castPred h) ω
    have h2 := wN_le_one' (P.γ (a.castPred h)) (P.γ_nonneg _) ω
    have h3 : |P.Dℓ P.θ0 P.η0 ω (Pi.single (a.castPred h) 1)| ≤ P.Cℓ := by
      have := P.Cℓ_nonneg; nlinarith
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- On the jet span, `s_v f₀ = ∑_a v_a ∂_{θ_a}ℓ₀f₀` with `s_v = ∑_b v_b∂_bℓ₀`. -/
lemma jet_symbol_eq {v : Fin (q + 1) → ℝ} (hv : v (Fin.last q) = 0) (ω : E) :
    (∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) * Real.exp (P.ℓ P.θ0 P.η0 ω) =
      ∑ a, v a * P.rawDF a ω := by
  rw [Fin.sum_univ_castSucc, hv, zero_mul, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : b.castSucc ≠ Fin.last q := Fin.castSucc_ne_last b
  simp only [rawDF, dite_eq_right hb, Fin.castPred_castSucc]
  ring

/-- The symbol of the family's Part 1 data with `Δ = 1` is the score `∂ℓ₀`. -/
lemma sv_one_eq (n : ℕ) (vj : Fin q → ℝ) (ω : E) :
    Bridge.P1CovData.sv (P.DrE fun _ _ => 1) n P.η0 vj ω = ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) := by
  rw [Bridge.P1CovData.sv_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [DrE_single, p3Loc_zero, div_self (Real.exp_pos _).ne', one_mul, one_mul]

set_option maxHeartbeats 1000000 in
/-- **`eq:pb-lower` on the noisy model at fixed `R`, `η`, before the bookkeeping of `E_lat`, `E_diag`.** -/
theorem noisy_pb_lower_fixed (hσ : 0 < σ0sq) (γ : Fin q → ℝ) (C₀ : ℝ) {Cf Mf : ℝ} (hf : DensityRatio (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) Cf Mf)
    (hii : SlowVar (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ} (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) (CN : ℝ)
    (henv : ∀ (S : Set E) (vj : Fin q → ℝ), EnvSys S (fun ω => ∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
      (powM C₀ (fun b => |vj b|) γ) (powO C₀ (fun b => |vj b|) γ) Cs) :
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (K n))
      (_ : ∀ n, Function.Injective (e n)) (Wh' : ((P.cov K x fun _ _ => 1).sub k e).Whitening)
      (Kp ρ ε' εU εN : ℕ → ℝ),
      Constr2HypCN (P.cov K x fun _ _ => 1) k e Wh' (P.DrE fun _ _ => 1)
        (fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) γ C₀ χ L Kp ρ ε' εU εN →
      (∀ n, 0 ≤ εU n) → Tendsto εU atTop (𝓝 0) → (∀ n, 0 ≤ εN n) → (∀ᶠ n in atTop, εN n ≤ CN) →
      ∀ R η : ℝ, 0 ≤ R → 0 < η → η ≤ 1 →
      (∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n) →
      ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
        κ * ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n),
              (∑ b : Fin q, v b.castSucc * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b.castSucc|) γ)
              (powO C₀ (fun b => |v b.castSucc|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n)
              (powM C₀ (fun b => |v b.castSucc|) γ) (powO C₀ (fun b => |v b.castSucc|) γ)) ≤
        2 * (v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v)) := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := P.noisy_tv_rawInfo K x σ0sq hσ hf hχ hne ha Cs L hL
  obtain ⟨ρ₁, hρ₁⟩ := hGt_pair_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB 1 one_pos
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set CN' := max CN 0
  set κ : ℝ := kappaU (Real.sqrt σ0sq * CN') 1 (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹
  have hκ : 0 < κ := mul_pos (kappaU_pos' (by positivity) zero_le_one (by linarith)) (by positivity)
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun k e he Wh' Kp ρ ε' εU εN hC hεU0 hεU hεN0 hεN R η hR hη0 hη1 hρ => ?_⟩
  filter_upwards [hC, hεN, hεU.eventually (ge_mem_nhds one_pos), hρ] with n hn hNn hUn hρn v hv
  obtain ⟨M', u, ut, hu1, hgram, hclose, hray, hnoise⟩ := hn
  have h1 := (le_max_left _ _).trans hρn
  have h2 := (le_max_right _ _).trans hρn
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
  have hGt := hρ₁ (ρ n) (Kp n) ((le_max_left _ _).trans h1) Ut hgramR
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
    (γ₀ + 1) hu1 hnoise (hεN0 n) (hεU0 n) (by positivity) hGt hclR 0 (ε' n) g
    (powM C₀ (fun b => |vj b|) γ) (powO C₀ (fun b => |vj b|) γ) (fun ω => ε' n * powM C₀ (fun b => |vj b|) γ ω)
    hgm (continuous_powM _ _ _).measurable (continuous_powO _ _ _).measurable (henv _ vj) (fun _ _ => le_rfl)
    hray' η hη0 hη1
  simp only [zero_add] at hT'
  set X := (1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), g ω ^ 2) -
      ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |vj b|) γ)
        (powO C₀ (fun b => |vj b|) γ)) -
    η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n) (powM C₀ (fun b => |vj b|) γ)
      (powO C₀ (fun b => |vj b|) γ) with hX
  show κ * X ≤ _
  have hI := P.rawInfo_quad_nonneg K x σ0sq hσ n v
  rcases le_or_gt 0 X with hX0 | hX0
  · have hk : κ ≤ kappaU (Real.sqrt σ0sq * εN n) (εU n) (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹ := by
      refine mul_le_mul_of_nonneg_right (kappaU_anti (mul_nonneg (Real.sqrt_nonneg _) (hεN0 n)) ?_ (hεU0 n) hUn (by linarith))
        (by positivity)
      exact mul_le_mul_of_nonneg_left (hNn.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_right hk hX0).trans hT'
  · have : κ * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hX0.le
    linarith

end MLEJets.Bridge.P1ScoreFamily
