import MLEJets.Bridge.NlBetaFarHFR2Ev_54b
import MLEJets.Bridge.NlBetaFarPaper_53h
import MLEJets.Bridge.NlBetaJointHFar_53v

/-!
# (FarH) for a general `NlBetaFamily`, and `prop:nlbeta`(c) jointly over `H` with no named input

Paper: `supp/tool_far.tex` (`prop:far`, `cor:far`(c), `sec:far-brackets`), `supp/part2.tex` l.538 (ML over
`Θ × H₁ × S`, `H₁ = H` compact), l.572–574 (`prop:nlbeta`(c)), for the general family under the second package
extension `NlBetaAssH2_53o` (`ass:nlbeta` + `ass:scorebounds` on `Θ' × H'`).

* `NlBetaAss_52m.far_nonemptyH_54b`: the far part of `Θ × S × H` is eventually nonempty;
* **`NlBetaAssH2_53o.corFar_cH_54b`**: **`cor:far`(c) on `{|β − β₀| ≥ 2/Lₙ} × H`** for the concrete noisy model with
  ANY positive norming and ANY atoms: `blocksEvH_54b` (FR1 with `η`-cells, FR3 from `sep` at every `η ∈ H`, `δ'`)
  + `hFR2_seqH_54b` (FR2 from `lem:nlsparse`(a), class constants uniform over `Θ' × H'`) +
  `P2FarBlocksCev.farBound` (`prop:far`);
* **`nlbeta_FarH_54b`**: (FarH), in the form of the input of `nlbeta_c_jointH_paper_53v` (`modelG_52m`, natural
  norming);
* **`nlbeta_c_jointH_paper_54b`**: **`prop:nlbeta`(c) with joint maximisation over the raw `Θ × H × S`, general
  family, no named input**: `nlbeta_c_jointH_paper_53v` with (FarH) discharged.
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

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- **The far part of `Θ × S × H` is eventually nonempty** (`η₀ ∈ H`). -/
theorem NlBetaAss_52m.far_nonemptyH_54b (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (L : ℕ → ℝ) (hLt : Tendsto L atTop atTop) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (σ0sq : ℝ) {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) :
    ∀ᶠ n in atTop, (P.AfGH_54b L Δ σ0sq Θ S H n).Nonempty := by
  filter_upwards [h.far_nonempty_53h L hLt Δ hΔ σ0sq hS] with n hn
  obtain ⟨θ, hθ1, hθ2, hθ3, hθ4⟩ := hn
  exact ⟨θ, by rw [hθ1]; exact h.η0mem, hθ2, hθ3, hθ4⟩

set_option maxHeartbeats 4000000 in
/-- **`cor:far`(c) on `{|β − β₀| ≥ 2/Lₙ} × H` for the general family** (any positive norming `Δ`, any atoms), under
`NlBetaAssH2_53o`, on designs with fill distance `O(Kₙ^{-1/d})` on a set with nonempty interior. -/
theorem NlBetaAssH2_53o.corFar_cH_54b (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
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
  exact hblocks.farBound A hLt hd hdβ (affK_hN hβ0 L K hL hK)

/-- **(FarH) for a general family**: `cor:far`(c) on `{|β − β₀| ≥ 2/Lₙ} × H` for the concrete general-family model
`modelG_52m` (natural norming), in the form of the input of `nlbeta_c_jointH_paper_53v`. -/
theorem nlbeta_FarH_54b (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (κ Cs : ℝ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) :
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    P2FarBound M (P2far M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H) :=
  h.corFar_cH_54b hd L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hLn hK hS hSκ hD₂ hCh hfill _

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), joint maximisation over the compact `H`, general family, no named input.**
`nlbeta_c_jointH_paper_53v` with (FarH) discharged by `nlbeta_FarH_54b`. Under the package `NlBetaAssH2_53o`,
`QuNearF3w`, ass:infoeps, locations in a bounded set and a quasi-uniform design, every exact joint maximiser over
the raw `Θ × H × S` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. -/
theorem nlbeta_c_jointH_paper_54b (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_jointH_paper_53v D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill M U
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh hfill
    (nlbeta_FarH_54b L K xd σ0sq hσ h hd hLn hK hS hSκ hD₂ hCh hfill κ Cs A0 wN Cn)

end NlBetaFamily

end MLEJets.NlBeta
