import MLEJets.Bridge.NlBetaMLAbs_55f
import MLEJets.Bridge.NlBetaInfoEps_55f
import MLEJets.Bridge.ThmPart2_55a

/-!
# `prop:nlbeta`(c) and main-text `thm:part2`(c) on both design classes of the paper

Paper: `supp/part2.tex`, `prop:nlbeta` (l.566-576): "let `T_n` satisfy the hypothesis of `prop:nlorders` or
`ass:nlregular` (in the latter case with `2m+2+d > 2(β₊+1)` for its degree `m`)"; `sections/part2.tex`, `thm:part2`(c).

* **`NlBetaDesign_55f β₀ β₊ D K xd`**: that hypothesis (`QuasiUnifK2 ∨ AssNlRegular_55f`), as written in the paper;
* **`nlbeta_c_H1_paper_55f`**: maximum likelihood over the raw `Θ × H₁ × S`, ANY nonempty `H₁ ⊆ H`, any atoms, no named
  hypothesis (`ass:infoeps` proved from the design);
* `nlbeta_far_rate_55f`: the far-region rate of (c);
* **`thm_part2_c_paper_55f`**: `thm:part2`(c) complete, ML included, on both classes (replaces `thm_part2_c_LR_55a`, which
  had no ML, distinct locations and `2β₀ < 2m+2`).
Generated in part from `NlBetaCSub_55a`, `NlBetaFarRate_55a`, `ThmPart2_55a` (`w55f/gen9.py`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MLEJets.Bridge

/-- **The design hypothesis of `prop:nlbeta`**: the hypothesis of `prop:nlorders` (`QuasiUnifK2`), or `ass:nlregular` with
the degree condition `2m+2+d > 2(β₊+1)`. -/
def NlBetaDesign_55f {d : ℕ} (β₀ βhi : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) : Prop :=
  P1ScoreFamily.QuasiUnifK2 D K xd ∨ AssNlRegular_55f β₀ βhi D K xd

theorem NlBetaDesign_55f.mem_55f {d : ℕ} {β₀ βhi : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ → ℕ}
    {xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (h : NlBetaDesign_55f β₀ βhi D K xd) : ∀ n j, xd n j ∈ D :=
  h.elim (fun h => h.1) fun h => h.1

theorem NlBetaDesign_55f.lpr_55f {d : ℕ} (hd : 1 ≤ d) {β₀ βhi : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    {D : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ → ℕ} {xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
    (hK : Tendsto K atTop atTop) (h : NlBetaDesign_55f β₀ βhi D K xd) : LprDesign_55f β₀ βhi K xd :=
  h.elim (lprDesign_of_quasiUnif_55f hd βhi hβ hK) (lprDesign_of_nlRegular_55f hd hK)

end MLEJets.NlBeta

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
/-- **`cor:far`(c) with its rate, on `{|β − β₀| ≥ 2/Lₙ} × H`, general family** (`corFar_cH_55f` with the level
`−cN_n^dLₙ^{-C}` in place of a constant). -/
theorem NlBetaAssH2_53o.corFar_rate_55f (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hDes : LprDesign_55f P.β0 βhi K xd)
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
  -- the design: weights, and the degree condition of `lem:nlsparse`(a)
  obtain ⟨m, hmd, -, hβm, ham, K₁, hK₁i, CW, κd, hseq, hκd, hhpos, hhT, hrate, hdes, -⟩ := hDes
  have hm := degree_sparse_55f hd hdβ ham
  set κ₁ : ℝ := 1 / P.β0
  have hκ₁ : 1 < 2 * P.β0 * κ₁ := by simp only [κ₁]; field_simp; norm_num
  have hκ₁0 : 0 ≤ κ₁ := by positivity
  -- taper and ball
  obtain ⟨c0, hc0⟩ := hK₁i
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  have hrr : 0 < ε / 4 := by positivity
  obtain ⟨χ, hχ, hne, h1, hsupp, hχKb⟩ := exists_taper_ball_cube c0 hrr
  have hχK : ∀ x, x ∉ K₁ → χ x = 0 := fun x hx => hχKb x fun hx' =>
    hx (interior_subset (hball (Metric.closedBall_subset_ball (by linarith) hx')))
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
  have hFR2 := h.base.hFR2_seqH_55f hd L K xd Δ hΔ σ0sq hσ hL hK hκd hrate hdes (by positivity) hPS hκ₁ hχ hne _
    hLχ h1 hsupp hχK hβm hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd)
    (GaussianLean.halfSpaceLike_lex hd)
  have hblocks := h.blocksEvH_54b hd L K xd Δ hΔ σ0sq hσ hL hK hslo hSb far hfar
    (h.base.far_nonemptyH_54b L hLt Δ hΔ σ0sq hS') hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd) hFR2
  exact hblocks.farRate_55a A hLt hd hdβ (affK_hN hβ0 L K hL hK)


set_option maxHeartbeats 2000000 in
/-- **`prop:nlbeta`(c), the far region** (supp l.573–574): there are `c > 0`, `C ≥ 0` such that, with probability
tending to one, for every `C₀ ≥ 2` the log-likelihood ratio `Lₙ(ϑ,η)` is below `−cN_n^d(log Kₙ)^{-C}` at every
`(ϑ,η) ∈ Θ × H × S` with `|β − β₀| ≥ C₀/Lₙ` (`|Δ_βu_β| = |β − β₀|`). -/
theorem nlbeta_far_rate_55f (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : NlBetaDesign_55f P.β0 βhi D K xd) (A : P2Atoms (q + 1) r K) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ Tendsto (fun n => M.QM P.η0
      {ω | ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ p ∈ P2far M (Fin.castSucc P.iβ) L C₀
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H n,
        -(c₁ * noiseFreq P.β0 (K n) ^ d * Real.log (K n) ^ (-C₁)) ≤ M.L n p.1 p.2 ω}) atTop (𝓝 0) := by
  intro M
  obtain ⟨κ0, hSκ⟩ := S_log_55a σ0sq hσ hSc hSp
  have hDes := hQ.lpr_55f hd P.dim_lt hK
  obtain ⟨c₁, C₁, hc₁, hC₁, hT⟩ := h.corFar_rate_55f hd L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq
    hσ hLn hK hS hSκ hDes A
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

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc QuasiUnifK2)
open MLEJets.Bridge.R52j
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 16000000 in
/-- **`prop:nlbeta`(c), general family, nuisance maximised over any nonempty `H₁ ⊆ H`** (the paper's `H₁ = H` or
`{η*}`): every exact maximiser of the likelihood over the raw `Θ × H₁ × S` satisfies
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀`, `Δₙ = diag(Iₙ)^{-1/2}`. Hypotheses: `ass:nlbeta`
(`NlBetaAssH2_53o`, `QuNearF3w`), `S` compact in `(0,∞)` with `σ₀²` in its interior, a design of either class (`NlBetaDesign_55f`; repeated
locations allowed). `η₀ ∈ H₁` is not required. -/
theorem nlbeta_c_H1_paper_55f (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd)
    (A : P2Atoms (q + 1) r K) {H₁ : Set (P2Vec r)} (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh → M.Expand uh P.η0 := by
  intro M uh eh hmax
  obtain ⟨κ0, hSκ⟩ := S_log_55a σ0sq hσ hSc hSp
  have hxD := hQ.mem_55f
  have hDes := hQ.lpr_55f hd P.dim_lt hK
  have hIE := P.nlbeta_infoEps_55f L K xd σ0sq h.base hF3 hσ hd hLn hD hxD hDes hK
  obtain ⟨η₁, hη₁⟩ := hne
  have hb := h.base
  -- thresholds of the envelope constant
  obtain ⟨Cs0, hF⟩ := P.nlbeta_field_J_55f L K xd D2ℓ σ0sq hσ hb hF3 hS hSκ hLn hK
  obtain ⟨Cs1, hA12⟩ := hb.eta0_A12_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs2, hA3⟩ := h.eta0_A3_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs3, hA3d⟩ := h.eta0_A3dir_53o L K xd σ0sq hσ hLn hK
  obtain ⟨R, BH, hN⟩ := hb.quNearF_52m
  have hN2 := hb.quNearF2log_52m
  set Cs := max (max Cs0 (max Cs1 (max Cs2 Cs3))) (max (CsN R (C + Real.log 2) BH) 1)
  have hCa : max Cs0 (max Cs1 (max Cs2 Cs3)) ≤ Cs := le_max_left _ _
  have hCsN : max (CsN R (C + Real.log 2) BH) 1 ≤ Cs := le_max_right _ _
  have hC0 : Cs0 ≤ Cs := (le_max_left _ _).trans hCa
  have hC1 : Cs1 ≤ Cs := ((le_max_left _ _).trans (le_max_right _ _)).trans hCa
  have hC2 : Cs2 ≤ Cs := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCa
  have hC3 : Cs3 ≤ Cs := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCa
  set κ : ℝ := κ0 + 1
  have hκ : κ0 < κ := by simp only [κ]; linarith
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hκp : 0 < κ := lt_of_le_of_lt hκ0 hκ
  set A0 := A
  set wN : ℝ → ℝ := fun _ => 0
  set Cn : ℝ := 0
  have hwN : ∀ t, 0 ≤ wN t := fun _ => le_rfl
  have hCn : 0 ≤ Cn := le_rfl
  set At := ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d) with hAt
  set hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel At
  set MG := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn with hMG
  set U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
  -- the field bound (ID1), `hdiff`, the far bound
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := hF Cs κ hC0 hκ A0 wN Cn hwN hCn hd hD hxD hIE
    (P.id1At_of_lprDesign_55f L K xd σ0sq hσ hd (NlBetaAss_52m.slowVar_f0_53c P hb) hK hDes)
  obtain ⟨Cd, hdiff⟩ := h.toH_53o.hdiff_53m L K xd σ0sq hσ hd hD hxD hLn hK S κ Cs A0 wN Cn
  have hfar := nlbeta_FarH_55f L K xd σ0sq hσ h hd hLn hK hS hSκ hDes κ Cs A0 wN Cn
  -- rates
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨hb.γ_nonneg j, by linarith [hb.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hω := P.hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  -- (KH)
  obtain ⟨cK, CK, hcK, htr⟩ := P.nlbeta_htr_rawSet_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ Cs A0 wN Cn hD hxD hK hω
    hc₁ hε hε0 hfield
  obtain ⟨c', C', hc', hkl⟩ := P.nlbeta_KH_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ0 hκ Cs A0 wN Cn hd hLn hK hβL hcK
    htr hdiff
  -- (d3) at `η₀` and the chaos/KL equicontinuity: (d3H)
  have hΔp := P.natΔ_pos L K xd σ0sq
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    (P.natΔ L K xd σ0sq) hΔp σ0sq hσ κ Cs hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L (P.natΔ L K xd σ0sq) hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hb.isOpen' P.ϑ0 hb.ϑ0_mem_52m
  have hLM := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) hΔp
    σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) hκp hCsN hρ' hΘρ' hΔ0 hβL
    hbΔ hbt hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm hint2 hint4
  obtain ⟨Cη, RH', hNS⟩ := hb.nuis
  have hη0' : P.η0 ∈ H' := hNS.sub hb.η0mem
  have hbase := P.nlbeta_d3_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ κ Cs
    A0 wN Cn hb.isOpen' hb.ϑ0_mem_52m (fun θ hθ ω a => hb.D2 θ hθ P.η0 hη0' ω a)
    (fun ω a => hb.D2cont P.η0 hη0' ω a) hΔ0 hβL hLM hR
  obtain ⟨h1, h2⟩ := hA12 Cs κ hC1 hκp A0 hd hD hxD hIE
  have h3 := hA3 Cs κ hC2 hκp A0 hd hD hxD hIE
  have h3d := hA3d Cs κ hC3 hκp A0 hd hD hxD hIE
  have hV := fun T t ε ht hε => h.chaosEqui_53o L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt h1 h2 h3 T t ε ht hε
  have hKe := h.KEqui_53o L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ At hD hxD hκ0 hκ hΔ0 hβL hLt h1 h3d
  have hpt := P.nuisRem_pt_53v D2ℓ L K xd σ0sq hσ hb hLn hK hIE At hd hD hxD
  have hX := CovData.isCovExper_toExper hc.cov
  have hd3 := GaussianLean.Skeleton.LK.unifQuadApproxOn_of_base_nuisRem hc.cov.toExper hbase
    (contrNuisRem_of_pt_equi hb.Hcpt hpt fun T t ε ht hε =>
      covNuisRemEqui_of_chaos_kl hX (H := H) hb.η0mem subset_rfl hV hKe T t ε ht hε)
  -- (ChH)
  have hUsub : ∀ n, U n ⊆ P.noisyRawU_52m L (P.natΔ L K xd σ0sq) σ0sq κ0 Θ n := fun n =>
    P.noisyRawSet_sub_52m L (P.natΔ L K xd σ0sq) σ0sq hσ hSκ n
  have hsig := h.sigTailData_of_eta0_53o L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt hUsub h1 h2 h3
  -- balls in the near region
  have hΘn : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 hb.mem_int
  have hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆
      P2near MG (Fin.castSucc P.iβ) L 2 U n := by
    intro T
    set T' := max T 0 + 1 with hT'
    have hT'0 : 0 < T' := by positivity
    have hΔL' : Tendsto (fun n => |P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n|) atTop (𝓝 0) := by
      simpa using hβL.abs
    have hev := hΔL'.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / T' by positivity))
    filter_upwards [P.noisyRawSet_balls_52m L (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hΘn hS hΔ0
      hβL T, hev, hLt.eventually_gt_atTop 0] with n h1 h2 h3 u hu
    refine ⟨h1 hu, ?_⟩
    have hu' : |u (Fin.castSucc P.iβ)| ≤ T' := by
      have := PiLp.norm_apply_le u (Fin.castSucc P.iβ)
      rw [Real.norm_eq_abs] at this
      have := mem_closedBall_zero_iff.1 hu
      linarith [le_max_left T 0]
    have hΔpos : 0 < P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) := P.natΔ_pos L K xd σ0sq n _
    show |P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n
    rw [abs_mul, lt_div_iff₀ h3, abs_of_pos hΔpos]
    rw [abs_mul, abs_of_pos h3, abs_of_pos hΔpos] at h2
    calc P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * |u (Fin.castSucc P.iβ)| * L n
        ≤ P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * T' * L n := by gcongr
      _ = (P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) * T' := by ring
      _ < 2 / T' * T' := mul_lt_mul_of_pos_right h2 hT'0
      _ = 2 := by field_simp
  have hEigB : GaussianLean.Skeleton.LK.EigBdd (fun n => MG.Γn n MG.η0) :=
    MLEJets.MeanE.eigBdd_of_euclid hcE ((hEig At).mono fun n hn u => hn u)
  -- contiguity at `η₁`
  obtain ⟨-, -, hcon, -⟩ := P.nlbeta_stab_eta_nat_ev_52u D2ℓ L K xd σ0sq hσ hb hLn hK At hd hD hxD one_pos
    hΔj hβL hω (hH₁ hη₁)
  exact expand_sub_cov_55a (M := MG) hc (Fin.castSucc P.iβ) L U hH₁ hη₁ hcon.1 hfar hUb hEigB hd3 hc' hkl
    (fun hc' _ hε' => farChaos_of_tailHSBody (R53f.tailHSBody_of_sigData_53f hsig) hc' hε') uh eh hmax

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- **Main-text `thm:part2`(c), general family, both design classes of `prop:nlbeta`, maximum likelihood
included** (`NlBetaDesign_55f`: designs without large gaps, or `ass:nlregular`; repeated locations allowed). -/
theorem thm_part2_c_paper_55f (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    -- (a)(iii): the information about every jet term is as large as the model allows (`ass:infoeps`)
    (P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) ∧
      P.NlBetaA_55a L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ γ (P2Atoms.triv (q + 1) r K)) ∧
    -- (b): LAN, stability in the nuisance, eigenvalues of `Γₙ`
    ((∃ cE : ℝ, 0 < cE ∧ ∀ᶠ n in atTop, P2EigIn (M.Γn n P.η0) cE ((q + 1 : ℕ) : ℝ)) ∧
      ∀ η ∈ H, M.LAN η ∧ Tendsto (fun n => M.Γn n η - M.Γn n P.η0) atTop (𝓝 0) ∧
        TendstoInMeasure (M.QM P.η0) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0 ∧
        P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 P.η0) ∧
        TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0) ∧
    -- (b): no estimator does better than the bound, whatever the value of the nuisance
    (∀ η ∈ H, LamMinimaxAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.toExper η) ∧
    -- (b): the one-step estimator, nuisance fixed at any `η* ∈ H`, attains it, whatever the value of the nuisance
    (∀ ηs ∈ H, ∀ vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1),
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt → P2OP (M.QM P.η0) vt → ∀ η ∈ H, P.EffAt_55a L K xd σ0sq hσ
        (P.oneStep_55a L K xd σ0sq hσ ηs vt (fun n ω => P.infoLin_55a L K xd σ0sq hσ ηs n (vt n ω))) η) ∧
    -- maximum likelihood over `Θ × H₁ × S`, `H₁ ⊆ H` nonempty (`H₁ = H` joint, `H₁ = {η*}` nuisance fixed)
    (∀ H₁ ⊆ H, H₁.Nonempty →
      (IsCompact H₁ → ∃ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh ∧
        (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh ∧ (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat eh) ∧
      ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh →
        P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) P.η0 ∧
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh → ∀ η ∈ H,
          P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) η)) ∧
    -- the far region: `Lₙ ≤ −cN_n^d(log Kₙ)^{-C}` on `{|β−β₀| ≥ C₀/Lₙ}` for every `C₀ ≥ 2`, w.p. → 1
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ Tendsto (fun n => M.QM P.η0
      {ω | ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ p ∈ P2far M (Fin.castSucc P.iβ) L C₀
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H n,
        -(c₁ * noiseFreq P.β0 (K n) ^ d * Real.log (K n) ^ (-C₁)) ≤ M.L n p.1 p.2 ω}) atTop (𝓝 0)) := by
  intro M
  have h52 := h.base
  have hxD := hQ.mem_55f
  have hDes := hQ.lpr_55f hd P.dim_lt hK
  have hIE := P.nlbeta_infoEps_55f L K xd σ0sq h52 hF3 hσ hd hLn hD hxD hDes hK
  refine ⟨⟨hIE, P.nlbeta_a_55f L K xd _ _ σ0sq hσ h52 hF3 hd hLn hD hxD hDes _ hK⟩, P.nlbeta_lan_stab_55a L K xd σ0sq hσ h52 hLn hK hIE _ hd hD hxD,
    fun η hη => P.nlbeta_lamMin_eta_55a L K xd σ0sq hσ h52 hLn hK hIE hd hD hxD hη,
    fun ηs hηs vt hvs hvt => P.nlbeta_onestep_exact_55a L K xd σ0sq hσ h52 hLn hK hIE hd hD hxD ηs hηs vt hvs hvt,
    fun H₁ hH₁ hne => ⟨fun hc => P.nlbeta_exists_isMax_55a L K xd σ0sq hσ h hSc hSp hS _ hH₁ hc hne,
      fun uh eh hmax => ?_⟩,
    nlbeta_far_rate_55f h hd L K xd σ0sq hσ hSc hSp hS hLn hK hQ _⟩
  have hE := P.nlbeta_c_H1_paper_55f L K xd σ0sq hσ h hF3 hSc hSp hS hLn hK hd hD hQ (P2Atoms.triv (q + 1) r K) hH₁ hne
    uh eh hmax
  exact ⟨P.eff_of_expand_55a L K xd σ0sq hσ h52 hLn hK hIE _ hd hD hxD h52.η0mem hE,
    fun hs η hη => P.eff_all_of_expand_55a L K xd σ0sq hσ h52 hLn hK hIE _ hd hD hxD hs hE hη⟩

end NlBetaFamily

end MLEJets.NlBeta
