import MLEJets.Bridge.NlDesign_55f
import MLEJets.Bridge.NlBetaRemlFarH_55b
import MLEJets.Bridge.NlBetaJointH1_55c

/-!
# the far region and `prop:nlbeta`(c) over `Θ × H₁ × S` on both design classes

Paper: `supp/tool_far.tex` (`cor:far`(c)), `supp/part2.tex` (`prop:nlbeta`(c), l.566-576: "let `T_n` satisfy the hypothesis
of `prop:nlorders` or `ass:nlregular`").

* `NlBetaAssH2_53o.corFar_cH_55f`, `nlbeta_FarH_55f`: `cor:far`(c) on `{|β − β₀| ≥ 2/Lₙ} × H`;
* `NlBetaAssH2_53o.contrFarH_55f`: the far-region data of the contrasts (REML);
* **`nlbeta_c_H1_abs_55f`**: `prop:nlbeta`(c) for every nonempty `H₁ ⊆ H`, on every design of the abstract predicate
  `LprDesign_55f`, `ass:infoeps` as input (discharged in `NlBetaMLPaper_55f`).
Generated from `NlBetaFarHPaper_54b`, `NlBetaRemlFarH_55b`, `NlBetaJointH1_55c` (`w55f/gen7.py`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks MLEJets.MeanE MLEJets.Bridge.R53r MLEJets.Bridge.R55b
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d}
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- The degree condition of `lem:nlsparse`(a) follows from the one of `ass:nlregular`. -/
theorem _root_.MLEJets.NlBeta.degree_sparse_55f {β₀ : ℝ} (hd : 1 ≤ d) (hβ : (d : ℝ) < 2 * β₀) {m : ℕ}
    (ham : closeExp d m < 1 - d / (2 * β₀)) : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β₀ := by linarith
  have hM : (0 : ℝ) < (m : ℝ) + 1 + d := by positivity
  set y : ℝ := d / (2 * β₀) with hy
  have hy0 : 0 < y := by positivity
  have h1 : 2 * (d : ℝ) < (1 - y) * ((m : ℝ) + 1 + d) := by
    rw [closeExp, div_lt_iff₀ hM] at ham; exact ham
  have h2 : 1 / (2 * β₀) = y / d := by simp only [hy]; field_simp
  have h3 : ((m : ℝ) + 1) * (1 / d - 1 / (2 * β₀)) = ((m : ℝ) + 1) * (1 - y) / d := by rw [h2]; ring
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [h3, lt_div_iff₀ hd0]
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **`cor:far`(c) on `{|β − β₀| ≥ 2/Lₙ} × H` for the general family** (any positive norming `Δ`, any atoms), under
`NlBetaAssH2_53o`, on every design of the abstract predicate. -/
theorem NlBetaAssH2_53o.corFar_cH_55f (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hDes : LprDesign_55f P.β0 βhi K xd)
    (A : P2Atoms (q + 1) r K) :
    P2FarBound ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A)
      (P2far ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L Δ σ0sq Θ S) H) := by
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
  exact hblocks.farBound A hLt hd hdβ (affK_hN hβ0 L K hL hK)

/-- **(FarH) for a general family**: `cor:far`(c) on `{|β − β₀| ≥ 2/Lₙ} × H` for the concrete general-family model
`modelG_52m` (natural norming), in the form of the input of `nlbeta_c_H1_abs_55f`. -/
theorem nlbeta_FarH_55f (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hDes : LprDesign_55f P.β0 βhi K xd)
    (κ Cs : ℝ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) :
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    P2FarBound M (P2far M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H) :=
  h.corFar_cH_55f hd L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hLn hK hS hSκ hDes _

set_option maxHeartbeats 8000000 in
/-- **The far-region data of the contrasts over the compact `H`, general family** ( any positive norming `Δ`,
any atoms, any regressors and contrasts), see the module docstring. -/
theorem NlBetaAssH2_53o.contrFarH_55f (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hDes : LprDesign_55f P.β0 βhi K xd)
    (κ Cs : ℝ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (q + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (P.covG_53r D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk) :
    RemlFarDataH_55b Dm (fun n => {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L Δ σ0sq Θ S n})
      (fun n => {u | WithLp.toLp 2 u ∈
        P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          (P.noisyRawSet_52m L Δ σ0sq Θ S) n}) H := by
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  subst hDm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hdβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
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
  set M := P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn with hMdef
  set far := P2far M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) H with hfardef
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
  have hFR2 := h.base.hFR2_seqH_55f hd L K xd Δ hΔ σ0sq hσ hL hK hκd hrate hdes (by positivity) hPS hκ₁ hχ hne _ hLχ h1
    hsupp hχK hβm hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd)
    (GaussianLean.halfSpaceLike_lex hd)
  have hblocks := h.blocksEvH_54b hd L K xd Δ hΔ σ0sq hσ hL hK hslo hSb far hfar
    (h.base.far_nonemptyH_54b L hLt Δ hΔ σ0sq hS') hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd) hFR2
  set Dm := meanDataOfSpan (P.covG_53r D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk with hDmdef
  obtain ⟨κf, Af, cκ, pκ, hcκ, hAf, hκlow, hDf⟩ := R53f.contr_far_of_P2blocks_53f hblocks Dm
    (fun _ _ _ => rfl) rfl hLt hd hdβ (affK_hN hβ0 L K hL hK)
  -- the eigenvalue bracket
  have hβlo : (d : ℝ) < 2 * βlo := h.base.βlo_gt
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (1 + ‖ω‖) ^ (-(2 * βlo)) with hg
  have hgi : Integrable g := integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  set Cb : ℝ := C * ∫ ω, g ω with hCb
  have hC0 : 0 ≤ C := h.base.C_nonneg_52m
  have hCb0 : 0 ≤ Cb := mul_nonneg hC0 (integral_nonneg fun ω => by positivity)
  set shi : ℝ := σ0sq * Real.exp κ0 with hshi
  set slo : ℝ := σ0sq * Real.exp (-κ0) with hslodef
  have hslshi : slo ≤ shi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hσ.le
  have hsig0 : slo ≤ σ0sq ∧ σ0sq ≤ shi := by
    constructor
    · calc slo = σ0sq * Real.exp (-κ0) := rfl
        _ ≤ σ0sq * 1 := mul_le_mul_of_nonneg_left (by rw [Real.exp_le_one_iff]; linarith) hσ.le
        _ = σ0sq := mul_one _
    · calc σ0sq = σ0sq * 1 := (mul_one _).symm
        _ ≤ shi := mul_le_mul_of_nonneg_left (Real.one_le_exp hκ0) hσ.le
  have hbr : ∀ n (u : Fin (q + 1) → ℝ) (η : P2Vec r), η ∈ H → P.cpt L Δ n (WithLp.toLp 2 u) ∈ Θ →
      slo ≤ σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) →
      σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) ≤ shi →
      ∀ x : Fin (K n) → ℝ, slo * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n u η *ᵥ x ∧
        x ⬝ᵥ Dm.C.Sig n u η *ᵥ x ≤ ((K n : ℝ) * Cb + shi) * (x ⬝ᵥ x) := by
    intro n u η hη hu hlo hhi x
    have hSig : Dm.C.Sig n u η = specCov volume (xd n) (P.fH_54b (P.rawH_54b L Δ σ0sq n (u, η))) +
        (jH_54b (P.rawH_54b L Δ σ0sq n (u, η)) (Fin.last q)) • 1 :=
      P.noisyCov_Sig_eqH_54b L K xd Δ hΔ σ0sq hσ n (u, η)
    rw [hSig, jH_rawH_54b, rawG_last_53h]
    set s := σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq)
    set f := P.fH_54b (P.rawH_54b L Δ σ0sq n (u, η)) with hf
    have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (P.fH_pos_54b _ ω).le
    have hdom : ∀ ω, f ω ≤ C * g ω := fun ω =>
      h.base.fH_le_54b _ (by rw [jCLM_apply_54b, jH_rawH_54b, rawG_init_53h]; exact h.base.sub hu)
        (by rw [eCLM_apply_54b, eH_rawH_54b]; exact hN.sub hη) ω
    have hfi : Integrable f := by
      refine (hgi.const_mul C).mono' ?_ (ae_of_all _ fun ω => ?_)
      · exact (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (hf0 ω)]; exact hdom ω
    have hq : x ⬝ᵥ ((specCov volume (xd n) f + s • 1) *ᵥ x) =
        x ⬝ᵥ (specCov volume (xd n) f *ᵥ x) + s * (x ⬝ᵥ x) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hq]
    have hpsd := specCov_posSemidef (μ := volume) (xd n) hf0 hfi
    have hS0 : 0 ≤ x ⬝ᵥ (specCov volume (xd n) f *ᵥ x) := by
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 x
      simpa [star_trivial] using this
    have hxx : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_right hlo hxx], ?_⟩
    have hI : ∫ ω, f ω ≤ Cb := by
      rw [hCb, ← integral_const_mul]
      exact integral_mono hfi (hgi.const_mul C) hdom
    have hsp := R53f.quad_specCov_le_53f (μ := volume) (xd n) hf0 hfi x
    have hK0 : (0 : ℝ) ≤ (K n : ℝ) := Nat.cast_nonneg _
    have h1 : (K n : ℝ) * (∫ ω, f ω) * (x ⬝ᵥ x) ≤ (K n : ℝ) * Cb * (x ⬝ᵥ x) := by
      gcongr
    have h2 : s * (x ⬝ᵥ x) ≤ shi * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hhi hxx
    nlinarith
  refine ⟨fun n => ((fun n => {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L Δ σ0sq Θ S n}) n \
      (fun n => {u | WithLp.toLp 2 u ∈ P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n}) n)
      ×ˢ H,
    κf, fun _ => slo, fun n => (K n : ℝ) * Cb + shi, fun n => subset_rfl, ?_, fun _ => hslo, fun n => ?_, ?_, ?_, ?_⟩
  · -- the far bound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDf (fun _ => bot_le) fun n => ?_
    refine R53f.farDensProb_mono_53f _ n ?_ _
    rintro ⟨u, η⟩ ⟨⟨hu, hun⟩, hη⟩
    have hfar' : (WithLp.toLp 2 u, η) ∈ far n := by
      refine ⟨hu, ?_, hη⟩
      by_contra hlt
      exact hun ⟨hu, not_le.1 hlt⟩
    exact hAf n _ hfar'
  · have : (0 : ℝ) ≤ (K n : ℝ) * Cb := mul_nonneg (Nat.cast_nonneg _) hCb0
    show slo ≤ (K n : ℝ) * Cb + shi
    linarith
  · rintro n ⟨u, η⟩ ⟨⟨hu, -⟩, hη⟩ x
    obtain ⟨hu1, hu2⟩ := hu
    have hs : σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) ∈ S' := by
      refine ⟨?_, Set.mem_Ioi.2 (by positivity)⟩
      convert hu2 using 3
      simp only [nc]
      ring
    have hc : P.cpt L Δ n (WithLp.toLp 2 u) ∈ Θ := by rw [P.cpt_toLp_52m]; exact hu1
    exact hbr n u η hη hc (hSb _ hs).1 (hSb _ hs).2 x
  · intro n x
    have hc : P.cpt L Δ n (WithLp.toLp 2 (0 : Fin (q + 1) → ℝ)) ∈ Θ := by
      have e : P.cpt L Δ n (WithLp.toLp 2 (0 : Fin (q + 1) → ℝ)) = P.ϑ0 := P.cpt_zero L Δ n
      rw [e]; exact interior_subset h.base.mem_int
    have e0 : σ0sq * Real.exp (Δ n (Fin.last q) * (0 : Fin (q + 1) → ℝ) (Fin.last q) / σ0sq) = σ0sq := by simp
    exact hbr n 0 P.η0 h.base.η0mem hc (by rw [e0]; exact hsig0.1) (by rw [e0]; exact hsig0.2) x
  · -- the growth of the level
    have hg' : ∀ᶠ n in atTop, (r₀ / 2 : ℝ) * Real.log (((K n : ℝ) * Cb + shi) / slo) ≤
        (r₀ / 2 : ℝ) * Real.log ((Cb + shi) / slo) + (r₀ / 2 * (2 * P.β0)) * L n := by
      filter_upwards [affK_hN hβ0 L K hL hK, hK.eventually_ge_atTop 1] with n hN hK1
      have hK1' : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
      have hshi0 : 0 ≤ shi := hslo.le.trans hslshi
      have hpos : 0 < ((K n : ℝ) * Cb + shi) / slo := by
        have : 0 < (K n : ℝ) * Cb + shi := by
          have := mul_nonneg (Nat.cast_nonneg (K n)) hCb0; linarith
        positivity
      have hle : ((K n : ℝ) * Cb + shi) / slo ≤ (K n : ℝ) * ((Cb + shi) / slo) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hslo]; nlinarith
      have hlog := Real.log_le_log hpos hle
      rw [Real.log_mul (by positivity) (by
        have : 0 < Cb + shi := by linarith
        positivity)] at hlog
      have hlK : Real.log (K n : ℝ) = 2 * P.β0 * L n := by rw [hN, Real.log_exp]
      rw [hlK] at hlog
      have hr : (0 : ℝ) ≤ r₀ / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlog hr]
    exact R53f.growth_53f hLt hcκ hd0 hκlow hg'

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 16000000 in
/-- **`prop:nlbeta`(c) over `Θ × H₁ × S` for every nonempty `H₁ ⊆ H`, general family** (`H₁ = H`, `{η*}`, `{η₀}`, …;
`η₀ ∈ H₁` is NOT required). Under `NlBetaAssH2_53o` (`ass:nlbeta` + `ass:scorebounds` on `Θ' × H'`), `QuNearF3w`,
ass:infoeps, locations in a bounded set and a design of the abstract predicate `LprDesign_55f`
(both classes of `prop:nlbeta`), every exact maximiser over the raw
`Θ × H₁ × S` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. The uniform inputs of `thm:far-U` over `H` ((FarH),
(d3H), (KH), (ChH)) are derived as in 53o/53v/54b; the comparison point is `(ϑ₀,η₁)`, `η₁ ∈ H₁`, with contiguity from
`thm:lk-main`(c3) (`nlbeta_stab_eta_nat_ev_52u`). -/
theorem nlbeta_c_H1_abs_55f (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    LprDesign_55f P.β0 βhi K xd →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
    ∀ H₁ ⊆ H, H₁.Nonempty → ∀ uh eh, M.IsMax M.L U H₁ uh eh → M.Expand uh P.η0 := by
  obtain ⟨CsF, hF⟩ := P.nlbeta_field_J_55f L K xd D2ℓ σ0sq hσ h.base hF3 hS hSκ hLn hK
  obtain ⟨Cs1, hA12⟩ := h.base.eta0_A12_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs2, hA3⟩ := h.eta0_A3_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs3, hA3d⟩ := h.eta0_A3dir_53o L K xd σ0sq hσ hLn hK
  have hb := h.base
  obtain ⟨R, BH, hN⟩ := hb.quNearF_52m
  have hN2 := hb.quNearF2log_52m
  refine ⟨max (max CsF (max Cs1 (max Cs2 Cs3))) (max (CsN R (C + Real.log 2) BH) 1), ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE hDes M U H₁ hH1 hne
  obtain ⟨η₁, hη₁⟩ := hne
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hκp : 0 < κ := lt_of_le_of_lt hκ0 hκ
  have hCa : max CsF (max Cs1 (max Cs2 Cs3)) ≤ Cs := (le_max_left _ _).trans hCs
  have hCsN : max (CsN R (C + Real.log 2) BH) 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hCF : CsF ≤ Cs := (le_max_left _ _).trans hCa
  have hCb : max Cs1 (max Cs2 Cs3) ≤ Cs := (le_max_right _ _).trans hCa
  have hC1 : Cs1 ≤ Cs := (le_max_left _ _).trans hCb
  have hCc : max Cs2 Cs3 ≤ Cs := (le_max_right _ _).trans hCb
  have hC2 : Cs2 ≤ Cs := (le_max_left _ _).trans hCc
  have hC3 : Cs3 ≤ Cs := (le_max_right _ _).trans hCc
  let At : P2Atoms (q + 1) r K := ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
  let hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel At
  -- rates and orders
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨hb.γ_nonneg j, by linarith [hb.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hω := P.hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIE
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  -- (A1)–(A3) at `η₀`
  obtain ⟨h1, h2⟩ := hA12 Cs κ hC1 hκp A0 hd hD hxD hIE
  have h3 := hA3 Cs κ hC2 hκp A0 hd hD hxD hIE
  have h3d := hA3d Cs κ hC3 hκp A0 hd hD hxD hIE
  -- (FarH)
  have hfar := nlbeta_FarH_55f L K xd σ0sq hσ h hd hLn hK hS hSκ hDes κ Cs A0 wN Cn
  -- (Rpt), the chaos and KL equicontinuity, (d3H)
  have hpt := P.nuisRem_pt_53v D2ℓ L K xd σ0sq hσ hb hLn hK hIE At hd hD hxD
  have hKe := h.KEqui_53o L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt h1 h3d
  have hV := fun T t ε ht hε => h.chaosEqui_53o L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt h1 h2 h3 T t ε ht hε
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L (P.natΔ L K xd σ0sq) hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hb.isOpen' P.ϑ0 hb.ϑ0_mem_52m
  have hLM := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) hκp hCsN hρ' hΘρ' hΔ0 hβL hbΔ hbt
    hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm hint2 hint4
  obtain ⟨Cη, RH', hNS⟩ := hb.nuis
  have hη0' : P.η0 ∈ H' := hNS.sub hb.η0mem
  have hbase := P.nlbeta_d3_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    hb.isOpen' hb.ϑ0_mem_52m (fun θ hθ ω a => hb.D2 θ hθ P.η0 hη0' ω a) (fun ω a => hb.D2cont P.η0 hη0' ω a)
    hΔ0 hβL hLM hR
  have hX := CovData.isCovExper_toExper hc.cov
  have hd3 := GaussianLean.Skeleton.LK.unifQuadApproxOn_of_base_nuisRem hc.cov.toExper hbase
    (contrNuisRem_of_pt_equi hb.Hcpt hpt fun T t ε ht hε =>
      covNuisRemEqui_of_chaos_kl hX (H := H) hb.η0mem subset_rfl hV hKe T t ε ht hε)
  -- (ChH)
  have hU : ∀ n, U n ⊆ P.noisyRawU_52m L (P.natΔ L K xd σ0sq) σ0sq κ0 Θ n := fun n =>
    P.noisyRawSet_sub_52m L (P.natΔ L K xd σ0sq) σ0sq hσ hSκ n
  have hsig := h.sigTailData_of_eta0_53o L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt hU h1 h2 h3
  -- (KH)
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := hF Cs κ hCF hκ A0 wN Cn hwN hCn hd hD hxD hIE
    (P.id1At_of_lprDesign_55f L K xd σ0sq hσ hd (NlBetaAss_52m.slowVar_f0_53c P h.base) hK hDes)
  obtain ⟨Cd, hdiff⟩ := h.toH_53o.hdiff_53m L K xd σ0sq hσ hd hD hxD hLn hK S κ Cs A0 wN Cn
  obtain ⟨cK, CK, hcK, htr⟩ := P.nlbeta_htr_rawSet_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ Cs A0 wN Cn hD hxD hK hω
    hc₁ hε hε0 hfield
  obtain ⟨c', C', hc', hkl⟩ := P.nlbeta_KH_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ0 hκ Cs A0 wN Cn hd hLn hK hβL hcK
    htr hdiff
  -- balls in the near region
  have hΘn : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 hb.mem_int
  have hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆
      P2near M (Fin.castSucc P.iβ) L 2 U n := by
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
    have hΔpos : 0 < M.Δ n (Fin.castSucc P.iβ) := P.natΔ_pos L K xd σ0sq n _
    show |M.Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n
    rw [abs_mul, lt_div_iff₀ h3, abs_of_pos hΔpos]
    rw [abs_mul, abs_of_pos h3] at h2
    have h2' : |M.Δ n (Fin.castSucc P.iβ)| * L n < 2 / T' := h2
    rw [abs_of_pos hΔpos] at h2'
    calc M.Δ n (Fin.castSucc P.iβ) * |u (Fin.castSucc P.iβ)| * L n
        ≤ M.Δ n (Fin.castSucc P.iβ) * T' * L n := by gcongr
      _ = (M.Δ n (Fin.castSucc P.iβ) * L n) * T' := by ring
      _ < 2 / T' * T' := mul_lt_mul_of_pos_right h2' hT'0
      _ = 2 := by field_simp
  have hEigB : GaussianLean.Skeleton.LK.EigBdd (fun n => M.Γn n M.η0) :=
    MLEJets.MeanE.eigBdd_of_euclid hcE ((hEig At).mono fun n hn u => hn u)
  -- (c3) at the comparison point
  obtain ⟨-, -, hcon, -⟩ := P.nlbeta_stab_eta_nat_ev_52u D2ℓ L K xd σ0sq hσ hb hLn hK At hd hD hxD one_pos
    hΔj hβL hω (hH1 hη₁)
  exact hc.expand_joint_H1_55c (Fin.castSucc P.iβ) L U hH1 hη₁ hcon.1 hfar hUb hEigB hd3 hc' hkl
    (fun hc' _ hε' => farChaos_of_tailHSBody (R53f.tailHSBody_of_sigData_53f hsig) hc' hε')

end NlBetaFamily

end MLEJets.NlBeta
