import MLEJets.Bridge.NlBetaFarFR2Ev_53h

/-!
# `cor:far`(c) for a general `NlBetaFamily` and the unconditional `prop:nlbeta`(c) for `(τ, β)` jets

Paper: `supp/tool_far.tex` (`prop:far`, `cor:far`(c), `sec:far-brackets`), `supp/part2.tex` (proof of
`prop:nlbeta`(c), far region), for the general family under `ass:nlbeta` (`NlBetaAss_52m`), nuisance fixed at `η₀`.

* `rawG_far_nonempty_53h`: the far part of `Θ × S` is eventually nonempty (`ϑ₀ ∈ int Θ`, `S ∈ 𝓝 σ₀²`);
* **`NlBetaAss_52m.corFar_c_53h`**: **`cor:far`(c) for the general family**: `P2FarBound` on
  `{(u, η₀) : u ∈ Uₙ, |Δₙ_βu_β| ≥ 2/Lₙ}` (`Uₙ` the image of `Θ × S`) for the concrete noisy model with ANY positive
  norming `Δ` and ANY atoms, on designs with fill distance `O(Kₙ^{-1/d})` on a set with nonempty interior. Proof:
  `blocksEv_53h` (FR1, FR3 from `ass:nlbeta`(iii) and `gradω`, `δ'`) + `hFR2_seq_53h` (FR2 from `lem:nlsparse`(a) at
  `f₀` and at the upper brackets, uniform over the class) + `P2FarBlocksCev.farBound` (`prop:far`). The LPR degree
  of `lem:nlsparse`(a), the taper and the exponent `κ₁` are chosen in the proof.
* **`nlbeta_corFar_c_53h`**: the same in the form `P2HypCorFarNoise2` of `nlbeta_c_eta0_paper_K_53c`/`_J_53c`.
* **`nlbeta_c_paper_53h`**: **`prop:nlbeta`(c), nuisance at `η₀`, general family with a `(τ, β)` jet, unconditional**:
  `nlbeta_c_eta0_paper_K_53c` with `cor:far`(c) discharged.
* **`nlbeta_c_paper_J_53h`**: general jets, `nlbeta_c_eta0_paper_J_53c` with `cor:far`(c) discharged (inputs:
  `NlBetaAss_52m`, `QuNearF3w`, ass:infoeps `NlBetaInfoEps_52u`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The witness of the far part: jet vector `w = −4e_τ + (2/Lₙ)e_β`, `u = (w/Δ, 0)`. -/
def farWit_53h (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) : Fin (q + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => ((-4 : ℝ) • (Pi.single P.iτ 1 : Fin q → ℝ) +
    (2 / L n) • (Pi.single P.iβ 1 : Fin q → ℝ)) i / Δ n (Fin.castSucc i)) 0

lemma farWit_cpt_53h (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (n : ℕ) (hL : L n ≠ 0) :
    P.cpt L Δ n (WithLp.toLp 2 (P.farWit_53h L Δ n)) = P.ϑ0 + (2 / L n) • (Pi.single P.iβ 1 : Fin q → ℝ) := by
  have hw : (fun a => jetΔ Δ n a * (WithLp.toLp 2 (P.farWit_53h L Δ n)) (Fin.castSucc a)) =
      (-4 : ℝ) • (Pi.single P.iτ 1 : Fin q → ℝ) + (2 / L n) • (Pi.single P.iβ 1 : Fin q → ℝ) := by
    funext a
    have h0 := (hΔ n (Fin.castSucc a)).ne'
    show Δ n (Fin.castSucc a) * P.farWit_53h L Δ n (Fin.castSucc a) = _
    simp only [farWit_53h, Fin.snoc_castSucc]
    field_simp
  show P.ϑ0 + uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n)
    (fun a => jetΔ Δ n a * (WithLp.toLp 2 (P.farWit_53h L Δ n)) (Fin.castSucc a)) = _
  rw [hw, uncentreCLM_apply]
  ext a
  have hτβ := P.τβ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases ha : a = P.iτ
  · subst ha
    simp only [if_neg hτβ, if_true, if_neg hτβ.symm]
    field_simp
    ring
  · by_cases hb : a = P.iβ
    · subst hb; simp [ha, hτβ.symm]
    · simp [ha, hb]

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

/-- **The far part of `Θ × S` is eventually nonempty.** -/
theorem NlBetaAss_52m.far_nonempty_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (L : ℕ → ℝ) (hLt : Tendsto L atTop atTop) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (σ0sq : ℝ) {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) :
    ∀ᶠ n in atTop, (P.AfG_53h L Δ σ0sq Θ S n).Nonempty := by
  have hΘ : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 h.mem_int
  have ht : Tendsto (fun n => P.ϑ0 + (2 / L n) • (Pi.single P.iβ 1 : Fin q → ℝ)) atTop (𝓝 P.ϑ0) := by
    have h0 : Tendsto (fun n => 2 / L n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hLt).const_mul 2
    have := (h0.smul_const (Pi.single P.iβ 1 : Fin q → ℝ)).const_add P.ϑ0
    simpa using this
  filter_upwards [ht.eventually hΘ, hLt.eventually (eventually_gt_atTop 0)] with n hn hLn
  refine ⟨(P.farWit_53h L Δ n, P.η0), rfl, ?_, ?_, ?_⟩
  · rw [rawG_init_53h, P.farWit_cpt_53h L Δ hΔ n hLn.ne']; exact hn
  · rw [rawG_last_53h]
    simp only [farWit_53h, Fin.snoc_last, mul_zero, zero_div, Real.exp_zero, mul_one]
    exact mem_of_mem_nhds hS
  · have h0 := (hΔ n (Fin.castSucc P.iβ)).ne'
    show 2 / L n ≤ |Δ n (Fin.castSucc P.iβ) * P.farWit_53h L Δ n (Fin.castSucc P.iβ)|
    simp only [farWit_53h, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg P.τβ.symm, if_true, mul_zero, zero_add, mul_one]
    rw [mul_div_cancel₀ _ h0, abs_of_pos (by positivity)]

set_option maxHeartbeats 4000000 in
/-- **`cor:far`(c) for the general family** (nuisance at `η₀`; any positive norming `Δ`, any atoms). -/
theorem NlBetaAss_52m.corFar_c_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (A : P2Atoms (q + 1) r K) :
    P2FarBound ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A)
      (P2far ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0}) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hdβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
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
    (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0}
  have hfar : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ P.AfG_53h L Δ σ0sq Θ S' n := by
    rintro n p ⟨hU, hβ, hη⟩
    obtain ⟨hU1, hU2⟩ := hU
    refine ⟨hη, ?_, ⟨?_, ?_⟩, hβ⟩
    · rw [rawG_init_53h, P.cpt_toLp_52m]; exact hU1
    · rw [rawG_last_53h]
      convert hU2 using 3
      simp only [nc]
      ring
    · rw [rawG_last_53h]; exact Set.mem_Ioi.2 (by positivity)
  have hPS : ∀ n, ∀ p ∈ (fun θ : (Fin (q + 1) → ℝ) × P2Vec r => P.rawG_53h L Δ σ0sq n θ.1) ''
      P.AfG_53h L Δ σ0sq Θ S' n,
      Fin.init p ∈ Θ' ∧ 0 ≤ p (Fin.last q) ∧ p (Fin.last q) ≤ σ0sq * Real.exp κ0 := by
    rintro n _ ⟨θ, hθ, rfl⟩
    exact ⟨h.sub hθ.2.1, (hθ.2.2.1.2 : (0 : ℝ) < _).le, (hSb _ hθ.2.2.1).2⟩
  have hFR2 := h.hFR2_seq_53h hd L K xd Δ hΔ σ0sq hσ hL hK hCh hfill' (by positivity) hPS hκ₁ hχ hne _ hLχ h1
    hsupp c0 hrr hχK hDc m hβm hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd)
    (GaussianLean.halfSpaceLike_lex hd)
  have hblocks := h.blocksEv_53h hd L K xd Δ hΔ σ0sq hσ hL hK hslo hSb far hfar
    (h.far_nonempty_53h L hLt Δ hΔ σ0sq hS') hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd) hFR2
  exact hblocks.farBound A hLt hd hdβ (affK_hN hβ0 L K hL hK)

/-- **`cor:far`(c) in the form of `nlbeta_c_eta0_paper_K_53c`/`_J_53c`** (`P2HypCorFarNoise2` on the concrete
general-family model `modelG_52m`, natural norming; the design atoms play no role). -/
theorem nlbeta_corFar_c_53h (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (κ Cs : ℝ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ)
    (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)) :
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} :=
  fun _ _ => h.corFar_c_53h hd L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hLn hK hS hSκ hD₂ hCh
    hfill _

/-- **`prop:nlbeta`(c), nuisance at `η₀`, for a general family with a `(τ, β)` jet, unconditional**
(`nlbeta_c_eta0_paper_K_53c` with `cor:far`(c) discharged by `nlbeta_corFar_c_53h`): under `ass:nlbeta`
(`NlBetaAss_52m`), `ass:F`(iii) at every point of `Θ'` (`QuNearF3w`), `Lₙ = log N_n`, locations in a bounded set and a
quasi-uniform design (fill distance `O(Kₙ^{-1/d})` on a set with nonempty interior, LPR degree `m` of
`prop:nlorders`), every maximiser of the likelihood over `Uₙ × {η₀}` (`Uₙ` the image of `Θ × S`) satisfies
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem nlbeta_c_paper_53h (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh →
      M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_K_53c L K xd D2ℓ σ0sq hσ h hF3 h2 hS hSκ hLn hK
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes => ?_⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD Ds hD₂ m hmd hβm hm hCh hfill
    (nlbeta_corFar_c_53h L K xd D2ℓ σ0sq hσ h hd hLn hK hS hSκ hD₂ hCh hfill κ Cs A0 wN Cn Ds) hb hdes

/-- **`prop:nlbeta`(c), nuisance at `η₀`, general jets**: `nlbeta_c_eta0_paper_J_53c` with `cor:far`(c)
discharged; the remaining input beyond `NlBetaAss_52m`, `QuNearF3w` and the design is ass:infoeps
(`NlBetaInfoEps_52u`). -/
theorem nlbeta_c_paper_J_53h (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh →
      M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_J_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes => ?_⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hm hCh hfill
    (nlbeta_corFar_c_53h L K xd D2ℓ σ0sq hσ h hd hLn hK hS hSκ hD₂ hCh hfill κ Cs A0 wN Cn Ds) hb hdes

end NlBetaFamily

end MLEJets.NlBeta
