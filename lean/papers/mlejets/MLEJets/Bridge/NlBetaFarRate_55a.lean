import MLEJets.Bridge.NlBetaFarHPaper_54b
import MLEJets.Bridge.NlBetaCSub_55a

/-!
# the far-region rate of `prop:nlbeta`(c)

Paper: `supp/part2.tex` l.573–574 (`prop:nlbeta`(c)): "moreover, with probability tending to one, for every `C₀ ≥ 2`
the log-likelihood ratio is at most `−cN_n^d(log n)^{-C}` at every parameter with `|β−β₀| ≥ C₀/Lₙ`". `P2FarBound`
(used for the maximiser) has a constant level; the block argument (`prop:far`, `κₙ = c_Ac₀m/Lₙ²`,
`m ≥ c_me^{dLₙ}Lₙ^{-(κ₁+2)d}`) gives the rate:

* `farLevel_of_farDensProb_55a`, **`P2FarBlocksCev.farRate_55a`** (generic);
* **`NlBetaAssH2_53o.corFar_rate_55a`**: general family, any norming, any atoms;
* **`nlbeta_far_rate_55a`**: the statement of `prop:nlbeta`(c), natural norming, constants `c, C` not depending on
  `C₀ ≥ 2`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

variable {q r : ℕ}

/-- **The far bound at the level `tₙ ≤ κₙ/2`** from the density form (`p2FarBound_of_farDensProb`). -/
theorem farLevel_of_farDensProb_55a (D : P2GaussCovData q r) (A : P2Atoms q r D.N)
    {far : ℕ → Set (P2Vec q × P2Vec r)} {Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)}
    (hA : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ Af n) {κ t : ℕ → ℝ} (ht : ∀ᶠ n in atTop, t n ≤ κ n / 2)
    (hD : Tendsto (fun n => farDensProb D.farCov n (Af n) (κ n / 2)) atTop (𝓝 0)) :
    Tendsto (fun n => (D.toModel A).QM (D.toModel A).η0 {ω | ∃ p ∈ far n, -t n ≤ (D.toModel A).L n p.1 p.2 ω})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [ht] with n hn
  have hS₀ := D.Sig_pd n 0 D.η0
  have hlaw : ((D.toModel A).QM (D.toModel A).η0).map (fun ω : D.Ω => ω n) =
      (multivariateGaussian 0 (D.Sig n 0 D.η0)).map WithLp.ofLp :=
    (D.toModel A).Q_data n (D.toModel A).η0
  have hmeas : AEMeasurable (fun ω : D.Ω => ω n) ((D.toModel A).QM (D.toModel A).η0) :=
    (measurable_pi_apply n).aemeasurable
  rw [farDensProb, D.farCov_Sig_zero, withDensity_gaussDens hS₀, ← hlaw]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply hmeas _)
  rintro ω ⟨p, hp, hL⟩
  change ENNReal.ofReal (Real.exp (-(κ n / 2))) * ENNReal.ofReal (gaussDens (D.Sig n 0 D.η0) ((ω : D.Ω) n)) ≤
    ⨆ θ ∈ Af n, ENNReal.ofReal (gaussDens (D.farCov.Sig n θ.1 θ.2) ((ω : D.Ω) n))
  have h0 := mvGaussianPDFReal_pos hS₀ (WithLp.toLp 2 (ω n))
  have h1 := mvGaussianPDFReal_pos (D.Sig_pd n p.1 p.2) (WithLp.toLp 2 (ω n))
  have hle : Real.exp (-(κ n / 2)) * mvGaussianPDFReal (D.Sig n 0 D.η0) (WithLp.toLp 2 (ω n)) ≤
      mvGaussianPDFReal (D.Sig n p.1 p.2) (WithLp.toLp 2 (ω n)) := by
    have hL' : -(κ n / 2) ≤ (D.toModel A).L n p.1 p.2 ω := by linarith [neg_le_neg hn]
    have := Real.exp_le_exp.2 hL'
    change Real.exp (-(κ n / 2)) ≤ Real.exp (Real.log (mvGaussianPDFReal (D.Sig n p.1 p.2) (WithLp.toLp 2 (ω n))) -
      Real.log (mvGaussianPDFReal (D.Sig n 0 D.η0) (WithLp.toLp 2 (ω n)))) at this
    rw [← Real.log_div h1.ne' h0.ne', Real.exp_log (div_pos h1 h0), le_div_iff₀ h0] at this
    exact this
  refine le_trans ?_ (le_iSup₂_of_le (WithLp.ofLp p.1, p.2) (hA n p hp) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [gaussDens_eq_mvGaussianPDFReal, D.farCov_Sig] using hle


open FarBlocks Real in
/-- **`cor:far`(c) with its rate, from block data for large `n`**: `P₀(∃ p ∈ far, −ce^{dLₙ}Lₙ^{-C} ≤ Lₙ(p)) → 0`. -/
theorem P2FarBlocksCev.farRate_55a {D : P2GaussCovData q r} {far : ℕ → Set (P2Vec q × P2Vec r)} {ι κ' : Type}
    [DecidableEq κ'] {L : ℕ → ℝ} {d : ℕ} (h : P2FarBlocksCev D far ι κ' L d) (A : P2Atoms q r D.N)
    (hL : Tendsto L atTop atTop) (hd : 1 ≤ d) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    (hN : ∀ᶠ n in atTop, (D.N n : ℝ) = Real.exp (2 * β₀ * L n)) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ Tendsto (fun n => (D.toModel A).QM (D.toModel A).η0
      {ω | ∃ p ∈ far n, -(c₁ * Real.exp (d * L n) * L n ^ (-C₁)) ≤ (D.toModel A).L n p.1 p.2 ω}) atTop (𝓝 0) := by
  obtain ⟨c₀, Af, κ₁, κ₃, η, cm, C', Cδ, Cε, CN, hc₀, hcm, hC', hCδ, hCε, hCN, hη, hκ₁, hκ₃, hA, hev⟩ := h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and hN)
  have H0 : ∀ k, _ := fun k => (hn₀ (k + n₀) (Nat.le_add_left _ _)).1
  have HN : ∀ k, (D.N (k + n₀) : ℝ) = Real.exp (2 * β₀ * L (k + n₀)) := fun k =>
    (hn₀ (k + n₀) (Nat.le_add_left _ _)).2
  choose B H using H0
  set Cs := D.farCov.shift n₀ with hCsdef
  set ρ : ℕ → ℝ := fun k => exp (d * L (k + n₀)) / D.N (k + n₀) * L (k + n₀) ^ (-κ₃)
  obtain ⟨hb, hκ, hlog⟩ := GaussianLean.cor_far_budget_c (L := fun k => L (k + n₀))
    (n := fun k => (D.N (k + n₀) : ℝ))
    (m := fun k => 2 * ((B k).K.card : ℝ)) (δ := fun k => C' * ρ k * Real.log (D.N (k + n₀)))
    (δ' := fun k => Cδ * ρ k * Real.log (D.N (k + n₀))) (εb := fun k => (B k).ε + (B k).ε')
    (N := fun k => ((B k).s.card : ℝ)) (ρ := ρ) ((tendsto_add_atTop_iff_nat n₀).2 hL) hd hβ hcm hC' hCδ
    hCε hCN (cA := cA) (CA := CA) cA_pos (by norm_num [CA]) hc₀ hη hκ₁ hκ₃ HN (fun _ => rfl)
    (fun k => (H k).2.1) (fun _ => rfl) (fun _ => rfl) (fun k => (H k).2.2.2.2.1)
    (fun k => Real.log_nonneg (by exact_mod_cast (B k).hs.card_pos)) (fun k => (H k).2.2.2.2.2)
  have hkap : ∀ k, (B k).kap = cA * c₀ * (2 * ((B k).K.card : ℝ)) / L (k + n₀) ^ 2 := fun k => by
    simp only [FarBlockData.kap, (H k).1]
  have hκ' : Tendsto (fun k => (B k).kap) atTop atTop := by simpa only [hkap] using hκ
  have hlog' : Tendsto (fun k => Real.log ((B k).s.card) / (B k).kap) atTop (𝓝 0) := by
    simpa only [hkap] using hlog
  have hbud : ∀ᶠ k in atTop, (B k).budget := by
    filter_upwards [hb] with k hk'
    unfold FarBlockData.budget
    rw [hkap]
    have hK : 0 ≤ 2 * ((B k).K.card : ℝ) := by positivity
    have h1 : (D.N (k + n₀) : ℝ) * (B k).δ ≤ D.N (k + n₀) * (C' * ρ k * Real.log (D.N (k + n₀))) :=
      mul_le_mul_of_nonneg_left (H k).2.2.1 (by positivity)
    have h2 : cA * (2 * ((B k).K.card : ℝ)) * (B k).δ' ≤ cA * (2 * ((B k).K.card : ℝ)) *
        (Cδ * ρ k * Real.log (D.N (k + n₀))) :=
      mul_le_mul_of_nonneg_left (H k).2.2.2.1 (mul_nonneg cA_pos.le hK)
    linarith
  have htend : Tendsto (fun k => farDensProb Cs k (Af (k + n₀)) ((B k).kap / 2)) atTop (𝓝 0) :=
    farDensProb_tendsto_of_blocks Cs (A := fun k => Af (k + n₀)) B hbud hκ' hlog'
  -- back to the unshifted sequence
  set κ : ℕ → ℝ := fun n => (B (n - n₀)).kap
  have hκs : ∀ k, κ (k + n₀) = (B k).kap := fun k => by
    show (B (k + n₀ - n₀)).kap = (B k).kap
    rw [Nat.add_sub_cancel]
  have hκT : Tendsto κ atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := κ) n₀).1 (by simpa only [hκs] using hκ')
  have hrate : ∀ᶠ n in atTop, cA * c₀ * cm / 2 * Real.exp (d * L n) * L n ^ (-((κ₁ + 2) * d + 2)) ≤ κ n / 2 := by
    filter_upwards [eventually_ge_atTop n₀, hL.eventually_gt_atTop 0] with n hn hLn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + n₀ := ⟨n - n₀, (Nat.sub_add_cancel hn).symm⟩
    rw [hκs, hkap]
    have h1 := (H k).2.1
    have hcA := cA_pos
    have e : L (k + n₀) ^ (-((κ₁ + 2) * d + 2)) = L (k + n₀) ^ (-((κ₁ + 2) * d)) / L (k + n₀) ^ 2 := by
      rw [neg_add, Real.rpow_add hLn, Real.rpow_neg hLn.le 2, div_eq_mul_inv]
      congr 2
      exact Real.rpow_natCast _ 2
    rw [e]
    have h2 : cA * c₀ * (cm * Real.exp (d * L (k + n₀)) * L (k + n₀) ^ (-((κ₁ + 2) * d))) / L (k + n₀) ^ 2 ≤
        cA * c₀ * (2 * ((B k).K.card : ℝ)) / L (k + n₀) ^ 2 := by gcongr
    calc _ = cA * c₀ * (cm * Real.exp (d * L (k + n₀)) * L (k + n₀) ^ (-((κ₁ + 2) * d))) / L (k + n₀) ^ 2 / 2 := by
          ring
      _ ≤ _ := by linarith
  refine ⟨cA * c₀ * cm / 2, (κ₁ + 2) * d + 2, by have := cA_pos; positivity, by positivity,
    farLevel_of_farDensProb_55a D A hA hrate ?_⟩
  refine (tendsto_add_atTop_iff_nat (f := fun n => farDensProb D.farCov n (Af n) (κ n / 2)) n₀).1 ?_
  have hf : (fun k => farDensProb D.farCov (k + n₀) (Af (k + n₀)) (κ (k + n₀) / 2)) =
      fun k => farDensProb Cs k (Af (k + n₀)) ((B k).kap / 2) := funext fun k => by rw [hκs]; rfl
  rw [hf]
  exact htend


end MLEJets.Bridge

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc QuasiUnifK2)
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

set_option maxHeartbeats 4000000 in
/-- **`cor:far`(c) with its rate, on `{|β − β₀| ≥ 2/Lₙ} × H`, general family** (`corFar_cH_54b` with the level
`−cN_n^dLₙ^{-C}` in place of a constant). -/
theorem NlBetaAssH2_53o.corFar_rate_55a (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (A : P2Atoms (q + 1) r K) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ Tendsto (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).QM
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
      {ω | ∃ p ∈ P2far ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A) (Fin.castSucc P.iβ) L 2
          (P.noisyRawSet_52m L Δ σ0sq Θ S) H n,
        -(c₁ * Real.exp (d * L n) * L n ^ (-C₁)) ≤
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).L n p.1 p.2 ω}) atTop (𝓝 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hdβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  -- the positive part of `S` lies in `[σ₀²e^{-κ₀}, σ₀²e^{κ₀}]`
  set S' : Set ℝ := S ∩ Ioi 0 with hS'def
  have hS' : S' ∈ 𝓝 σ0sq := inter_mem hS (Ioi_mem_nhds hσ)
  have hSb : ∀ s ∈ S', σ0sq * Real.exp (-κ0) ≤ s ∧ s ≤ σ0sq * Real.exp κ0 := by
    intro s hs
    have hs0 : 0 < s := hs.2
    have hl := abs_le.1 (hSκ s hs.1)
    have hr : 0 < s / σ0sq := div_pos hs0 hσ
    have e1 : s = σ0sq * Real.exp (Real.log (s / σ0sq)) := by
      rw [Real.exp_log hr]; field_simp
    constructor
    · rw [e1]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hl.1])) hσ.le
    · rw [e1]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hl.2) hσ.le
  have hslo : 0 < σ0sq * Real.exp (-κ0) := by positivity
  -- the LPR degree `m` of `lem:nlsparse`(a) and `κ₁`
  have hgap : 0 < 1 / (d : ℝ) - 1 / (2 * P.β0) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hd0 hdβ
  obtain ⟨m, hm'⟩ := exists_nat_gt (max ((d : ℝ) / (2 * P.β0) / (1 / d - 1 / (2 * P.β0))) βhi)
  have hm : (d : ℝ) / (2 * P.β0) < (m + 1) * (1 / d - 1 / (2 * P.β0)) := by
    have h1 : (d : ℝ) / (2 * P.β0) / (1 / d - 1 / (2 * P.β0)) < m + 1 := by
      linarith [le_max_left ((d : ℝ) / (2 * P.β0) / (1 / d - 1 / (2 * P.β0))) βhi]
    rwa [div_lt_iff₀ hgap] at h1
  have hβm : 2 * βhi < 2 * (m : ℝ) + 2 + d := by
    linarith [le_max_right ((d : ℝ) / (2 * P.β0) / (1 / d - 1 / (2 * P.β0))) βhi]
  set κ₁ : ℝ := 1 / P.β0
  have hκ₁ : 1 < 2 * P.β0 * κ₁ := by simp only [κ₁]; field_simp; norm_num
  have hκ₁0 : 0 ≤ κ₁ := by positivity
  -- taper and ball
  obtain ⟨c0, hc0⟩ := hD₂
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  have hrr : 0 < ε / 4 := by positivity
  have hDc : Metric.closedBall c0 (2 * (ε / 4)) ⊆ D₂ := fun y hy =>
    interior_subset (hball (Metric.closedBall_subset_ball (by linarith) hy))
  obtain ⟨χ, hχ, hne, h1, hsupp, hχK⟩ := exists_taper_ball_cube c0 hrr
  have hLχ : (0 : ℝ) < 2 * (ε / 4) := by positivity
  set Lχ : ℝ := 2 * (ε / 4)
  have hsp : ∀ᶠ n in atTop, 0 < 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ∧
      2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ≤ 4 * Real.pi / Lχ * L n := by
    filter_upwards [hLt.eventually (eventually_ge_atTop 1)] with n hn
    have hc0' : (0 : ℝ) < ((⌈L n⌉₊ : ℕ) : ℝ) := by
      have : 0 < ⌈L n⌉₊ := Nat.ceil_pos.mpr (by linarith)
      exact_mod_cast this
    have hc1 : ((⌈L n⌉₊ : ℕ) : ℝ) ≤ 2 * L n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L n by linarith)
      linarith
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hLχ]
    nlinarith [Real.pi_pos]
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hK1
    have : max (K n : ℝ) 1 = K n := max_eq_left (by exact_mod_cast hK1)
    rw [this] at hn; exact hn
  -- the far set
  set far := P2far ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A) (Fin.castSucc P.iβ) L 2
    (P.noisyRawSet_52m L Δ σ0sq Θ S) H
  have hfar : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ P.AfGH_54b L Δ σ0sq Θ S' H n := by
    rintro n p ⟨hU, hβ, hη⟩
    obtain ⟨hU1, hU2⟩ := hU
    refine ⟨hη, ?_, ⟨?_, ?_⟩, hβ⟩
    · rw [rawG_init_53h, P.cpt_toLp_52m]; exact hU1
    · rw [rawG_last_53h]
      convert hU2 using 3
      simp only [nc]
      ring
    · rw [rawG_last_53h]; exact Set.mem_Ioi.2 (by positivity)
  have hPS : ∀ n, ∀ p ∈ (fun θ : (Fin (q + 1) → ℝ) × P2Vec r => P.rawH_54b L Δ σ0sq n θ) ''
      P.AfGH_54b L Δ σ0sq Θ S' H n,
      Fin.init (jH_54b p) ∈ Θ' ∧ eH_54b p ∈ H' ∧ 0 ≤ jH_54b p (Fin.last q) ∧
        jH_54b p (Fin.last q) ≤ σ0sq * Real.exp κ0 := by
    rintro n _ ⟨θ, hθ, rfl⟩
    rw [jH_rawH_54b, eH_rawH_54b]
    exact ⟨h.base.sub hθ.2.1, hN.sub hθ.1, (hθ.2.2.1.2 : (0 : ℝ) < _).le, (hSb _ hθ.2.2.1).2⟩
  have hFR2 := h.base.hFR2_seqH_54b hd L K xd Δ hΔ σ0sq hσ hL hK hCh hfill' (by positivity) hPS hκ₁ hχ hne _
    hLχ h1 hsupp c0 hrr hχK hDc m hβm hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd)
    (GaussianLean.halfSpaceLike_lex hd)
  have hblocks := h.blocksEvH_54b hd L K xd Δ hΔ σ0sq hσ hL hK hslo hSb far hfar
    (h.base.far_nonemptyH_54b L hLt Δ hΔ σ0sq hS') hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd) hFR2
  exact hblocks.farRate_55a A hLt hd hdβ (affK_hN hβ0 L K hL hK)


set_option maxHeartbeats 2000000 in
/-- **`prop:nlbeta`(c), the far region** (supp l.573–574): there are `c > 0`, `C ≥ 0` such that, with probability
tending to one, for every `C₀ ≥ 2` the log-likelihood ratio `Lₙ(ϑ,η)` is below `−cN_n^d(log Kₙ)^{-C}` at every
`(ϑ,η) ∈ Θ × H × S` with `|β − β₀| ≥ C₀/Lₙ` (`|Δ_βu_β| = |β − β₀|`). -/
theorem nlbeta_far_rate_55a (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : QuasiUnifK2 D K xd) (A : P2Atoms (q + 1) r K) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ Tendsto (fun n => M.QM P.η0
      {ω | ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ p ∈ P2far M (Fin.castSucc P.iβ) L C₀
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H n,
        -(c₁ * noiseFreq P.β0 (K n) ^ d * Real.log (K n) ^ (-C₁)) ≤ M.L n p.1 p.2 ω}) atTop (𝓝 0) := by
  intro M
  obtain ⟨κ0, hSκ⟩ := S_log_55a σ0sq hσ hSc hSp
  obtain ⟨D₂, m, Ch, hD₂, -, -, -, hCh, hfill⟩ := P.design_55a K xd hd hK hQ
  obtain ⟨c₁, C₁, hc₁, hC₁, hT⟩ := h.corFar_rate_55a hd L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq
    hσ hLn hK hS hSκ hD₂ hCh hfill A
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith [P.dim_lt]
  refine ⟨c₁ * (2 * P.β0) ^ C₁, C₁, by positivity, hC₁, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hK.eventually_ge_atTop 2] with n hn
  refine measure_mono ?_
  rintro ω ⟨C₀, hC₀, p, hp, hL⟩
  have hK2 : (2 : ℝ) ≤ K n := by exact_mod_cast hn
  have hlK : 0 < Real.log (K n) := Real.log_pos (by linarith)
  have hLe : L n = Real.log (K n) / (2 * P.β0) := by rw [hLn n, Lsc_eq]
  have hL0 : 0 < L n := by rw [hLe]; positivity
  refine ⟨p, ⟨hp.1, le_trans (div_le_div_of_nonneg_right hC₀ hL0.le) hp.2.1, hp.2.2⟩, ?_⟩
  have hNf : 0 < noiseFreq P.β0 (K n) := Real.rpow_pos_of_pos (by linarith) _
  have e1 : Real.exp (d * L n) = noiseFreq P.β0 (K n) ^ d := by
    rw [hLn n, Lsc, ← Real.log_pow, Real.exp_log (by positivity)]
  have e2 : L n ^ (-C₁) = (2 * P.β0) ^ C₁ * Real.log (K n) ^ (-C₁) := by
    rw [hLe, Real.div_rpow hlK.le (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * P.β0)]
    field_simp
  rw [e1, e2]
  refine le_trans (le_of_eq ?_) hL
  ring

end NlBetaFamily

end MLEJets.NlBeta
