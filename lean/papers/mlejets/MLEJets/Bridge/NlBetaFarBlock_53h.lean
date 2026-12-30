import MLEJets.Bridge.NlBetaFarFR1_53h

/-!
# `cor:far`(c) for a general `NlBetaFamily`: `FarBlockData` at one `n`

Paper: `supp/tool_far.tex`, proof of `cor:far`(c) at one sample size ((FR1), (FR2), (FR3)), for the general family
of `prop:nlbeta` under `ass:nlbeta`, nuisance at `η₀`.

* (FR1): `NlBetaAss_52m.farFR1_53h`;
* (FR3): the separation of the centre values `x_k(Q) = log(f_{c_Q}/f₀)(sk)` on the lattice band
  (`far_lattice_paper`, the Riemann-sum form of `lem:far-lattice`) from `ass:nlbeta`(iii) (`sep`, the band integral)
  and the `ω`-Lipschitz bracket `|∇_ω(ℓ − ℓ₀)| ≤ 2C(1+|ω|)⁻¹` (`gradω`): `NlBetaAss_52m.sep_lattice_53h`;
* `δ'` (`deltaPrime_fplus`);
* (FR2) is the input `GenFR2_53h` (normalized bounds of the statistic at the truth, at the signal part of every
  upper bracket `f⁺_p = f_pe^{C₄ρX}` and at its noise part), as for the affine example (`AffFR2`).

* `f0G_53h`, `fplusG_53h`, `GenFR2_53h`, `noisyCov_Sig_zero_53h`;
* **`NlBetaAss_52m.blockData_53h`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The truth `f₀ = exp ℓ(ϑ₀, η₀)`. -/
def f0G_53h (ω : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (P.ℓ P.ϑ0 P.η0 ω)

/-- The upper bracket `f⁺_p = f_p e^{tX}`, `X(ω) = 1 + log(1+|ω|)` (`t = C₄ρ`). -/
def fplusG_53h (t : ℝ) (p : Fin (q + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.fG_53h p ω * Real.exp (t * (1 + Real.log (1 + ‖ω‖)))

/-- **(FR2) for the general family at one `n`**, as normalized bounds of the statistic `X_k = ∑ᵢw_{k,i}Yᵢ` on every
`S ⊆ 𝒦 = bandIdx d s K^f H`: under the truth (nominal `c_Nf₀(sk)`, bound `ε + ε'`), under the signal part of the
upper bracket of every centre `p ∈ P` (nominal `c_Nf⁺_p(sk)`, bound `ε`) and its noise part `(p_e + ρ)I`
(normalized by `c_Nf₀`, bound `ε'`). -/
def GenFR2_53h (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
    (Pset : Set (Fin (q + 1) → ℝ)) (t ρ sp Kf : ℝ) (Hs : Set (EuclideanSpace ℝ (Fin d)))
    (w : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ) : Prop :=
  ∀ p ∈ Pset, ∀ S ⊆ bandIdx d sp Kf Hs,
    ‖nrmDiag (nomOn (fun k => cN * P.f0G_53h (lcPt d sp k)) S) *
        (rowsOn w S * @id (Matrix (Fin (K n)) (Fin (K n)) ℝ)
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n 0 P.η0) * (rowsOn w S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * P.f0G_53h (lcPt d sp k)) S) - 1‖ ≤ ε + ε' ∧
    ‖nrmDiag (nomOn (fun k => cN * P.fplusG_53h t p (lcPt d sp k)) S) *
        (rowsOn w S * specCov volume (xd n) (P.fplusG_53h t p) * (rowsOn w S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * P.fplusG_53h t p (lcPt d sp k)) S) - 1‖ ≤ ε ∧
    ‖nrmDiag (nomOn (fun k => cN * P.f0G_53h (lcPt d sp k)) S) *
        (rowsOn w S * ((p (Fin.last q) + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (rowsOn w S)ᵀ) *
        nrmDiag (nomOn (fun k => cN * P.f0G_53h (lcPt d sp k)) S)‖ ≤ ε'

lemma cpt_zero_53h (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) : P.cpt L Δ n 0 = P.ϑ0 := by
  unfold cpt
  have : (fun i : Fin q => (0 : P2Vec (q + 1)) (Fin.castSucc i)) = 0 := by funext i; rfl
  rw [this, cmap]
  have h0 : (fun a => P1ScoreFamily.jetΔ Δ n a * (0 : Fin q → ℝ) a) = 0 := by funext a; simp
  rw [h0, map_zero, add_zero]

/-- **The truth in raw form**: `Σₙ(0, η₀) = Σ[f₀] + σ₀²I`. -/
theorem noisyCov_Sig_zero_53h (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n 0 P.η0)
      (specCov volume (xd n) P.f0G_53h + σ0sq • 1) := by
  rw [P.noisyCov_Sig_eq_53h L K xd Δ hΔ σ0sq hσ n 0, rawG_last_53h]
  congr 2
  · funext ω
    simp only [fG_53h, f0G_53h, rawG_init_53h]
    congr 2
    exact P.cpt_zero_53h L Δ n
  · simp

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

/-- **(FR3) on the lattice band from `ass:nlbeta`(iii)**: constants `C₀, c, C, c', C'` of `far_lattice_paper` and a
threshold `K_s` of `sep`; for every half-space `H`, `K ≥ max(1, K_s)`, `0 < s ≤ K/C₀`, `√d s ≤ K/4`, and every
`ϑ ∈ Θ` with `1/log K ≤ |β − β₀|`:
`c'·2#𝒦·(c_s min{(β−β₀)², 1} − C'(s/K + (8C/K)s)) ≤ ∑_{m∈𝒦} min{(ℓ(ϑ) − ℓ₀)(sm)², 1}`. -/
theorem NlBetaAss_52m.sep_lattice_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 0 < d) :
    ∃ C₀ cs Cb c' C' Ks : ℝ, 0 < C₀ ∧ 0 < cs ∧ 0 < Cb ∧ 0 < c' ∧ 0 ≤ C' ∧
      ∀ (Hs : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)), HalfSpaceLike Hs u →
      ∀ (Kf s : ℝ), 1 ≤ Kf → Ks ≤ Kf → 0 < s → s ≤ Kf / C₀ → √d * s ≤ Kf / 4 →
      cs * Kf ^ d / s ^ d ≤ 2 * ((bandIdx d s Kf Hs).card : ℝ) ∧
      ∀ θ ∈ Θ, 1 / Real.log Kf ≤ |θ P.iβ - P.β0| →
        c' * (2 * ((bandIdx d s Kf Hs).card : ℝ)) *
            (c * min ((θ P.iβ - P.β0) ^ 2) 1 - C' * (s / Kf + 8 * C / Kf * s)) ≤
          ∑ m ∈ bandIdx d s Kf Hs, min ((P.ℓ θ P.η0 (lcPt d s m) - P.ℓ P.ϑ0 P.η0 (lcPt d s m)) ^ 2) 1 := by
  obtain ⟨C₀, cs, Cb, c', C', hC₀, hcs, hCb, hc', hC', HL⟩ := far_lattice_paper (d := d) hd
  obtain ⟨Ks, hKs⟩ := eventually_atTop.1 h.sep
  refine ⟨C₀, cs, Cb, c', C', Ks, hC₀, hcs, hCb, hc', hC', fun Hs u hH Kf s hK hKs' hs hsK hsd => ?_⟩
  obtain ⟨h1, -, h3⟩ := HL Hs u hH Kf s hK hs hsK
  refine ⟨h1, fun θ hθ hβ => ?_⟩
  have hC := h.C_nonneg_52m
  have hK0 : 0 < Kf := by linarith
  have hη := h.η0_mem'_53h
  have hθ' : θ ∈ Θ' := h.sub hθ
  set x : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω with hxdef
  have hsd0 : 0 ≤ √(d : ℝ) * s := by positivity
  have hderiv : ∀ ω ∈ Metric.cthickening (√d * s) (closedAnnulus (Kf / 2) Kf : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivAt x (fderiv ℝ x ω) ω ∧ ‖fderiv ℝ x ω‖ ≤ 8 * C / Kf := by
    intro ω hω
    obtain ⟨G1, hG1, hG1n⟩ := h.gradω θ hθ' P.η0 hη ω
    obtain ⟨G0, hG0, hG0n⟩ := h.gradω P.ϑ0 h.ϑ0_mem_52m P.η0 hη ω
    have hx : HasFDerivAt x (G1 - G0) ω := hG1.sub hG0
    rw [hx.fderiv]
    refine ⟨hx, ?_⟩
    have hn := norm_ge_of_mem_cthickening hsd0 hω
    have hn4 : Kf / 4 ≤ ‖ω‖ := by linarith
    have hinv : (1 + ‖ω‖)⁻¹ ≤ 4 / Kf := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      linarith
    calc ‖G1 - G0‖ ≤ ‖G1‖ + ‖G0‖ := norm_sub_le _ _
      _ ≤ C * (1 + ‖ω‖)⁻¹ + C * (1 + ‖ω‖)⁻¹ := add_le_add hG1n hG0n
      _ ≤ C * (4 / Kf) + C * (4 / Kf) := by gcongr
      _ = 8 * C / Kf := by ring
  have hev : ∀ ω, x (-ω) = x ω := fun ω => by simp only [hxdef, P.even]
  have hmain := h3 (8 * C / Kf) x (fun ω => fderiv ℝ x ω) (by positivity) hev hderiv
  -- the band integral from `sep`
  have hsep := hKs Kf hKs' θ hθ P.η0 h.η0mem hβ 0
  simp only [sub_zero] at hsep
  have hset : ({ω : EuclideanSpace ℝ (Fin d) | Kf / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ Kf}) = closedAnnulus (Kf / 2) Kf := rfl
  rw [hset] at hsep
  have hKd : Kf ^ (-(d : ℝ)) = 1 / Kf ^ d := by
    rw [Real.rpow_neg hK0.le, Real.rpow_natCast, one_div]
  rw [hKd, one_div_mul_eq_div] at hsep
  have hm0 : 0 ≤ c' * (2 * ((bandIdx d s Kf Hs).card : ℝ)) := by positivity
  refine le_trans ?_ hmain
  refine mul_le_mul_of_nonneg_left ?_ hm0
  linarith

set_option maxHeartbeats 1600000 in
/-- **`FarBlockData` for the general family at one `n`**: (FR1) (`farFR1_53h`), (FR3) (`sep_lattice_53h`, constants
fixed first) and `δ'` (`deltaPrime_fplus`) proved; the input is (FR2) (`GenFR2_53h`) on the raw centres. Output:
`δ = C'ρ log n'`, `δ' = 3C₄ρ log n'`, `𝒦 = bandIdx d s K^f H`, `𝒩 ≤ (4R/ρ+2)^{q+1}`, `c_sK^d/s^d ≤ 2#𝒦`. -/
theorem NlBetaAss_52m.blockData_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d) :
    ∃ C₀s cs c' Cs Ks : ℝ, 0 < C₀s ∧ 0 < cs ∧ 0 < c' ∧ 0 ≤ Cs ∧
    ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
    (Θfar : Set ((Fin (q + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty) {R σlo : ℝ} (hR0 : 0 ≤ R)
    (hΘ : ∀ θ ∈ Θfar, θ.2 = P.η0 ∧ Fin.init (P.rawG_53h L Δ σ0sq n θ.1) ∈ Θ ∧
      ∀ i, |P.rawG_53h L Δ σ0sq n θ.1 i| ≤ R)
    (hσl : ∀ θ ∈ Θfar, σlo ≤ P.rawG_53h L Δ σ0sq n θ.1 (Fin.last q))
    {ρ s : ℝ} (hρ : 0 < ρ) (hρ1 : C4G_53h q C * ρ ≤ 1) (hρs : C4G_53h q C * ρ ≤ 2 * βlo - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * C4G_53h q C * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo) (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (C * Real.exp 1 * d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) /
      (C' * σlo) ≤ n')
    (Hs : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike Hs u)
    (Kf sp : ℝ) (hKf1 : 1 ≤ Kf) (hKfs : Ks ≤ Kf) (hsp : 0 < sp) (hspK : sp ≤ Kf / C₀s) (hspd : √d * sp ≤ Kf / 4)
    (hKfn : Kf ≤ n')
    {bβ : ℝ} (hbβ0 : 0 ≤ bβ) (hbβK : 1 / Real.log Kf ≤ bβ)
    (hbβ : ∀ θ ∈ Θfar, bβ ≤ |Fin.init (P.rawG_53h L Δ σ0sq n θ.1) P.iβ - P.β0|)
    {c₀ Lb : ℝ} (hc₀ : c₀ / Lb ^ 2 ≤ c' * (c * min (bβ ^ 2) 1 - Cs * (sp / Kf + 8 * C / Kf * sp)))
    (w : (Fin d → ℤ) → Fin (K n) → ℂ) {cN ε ε' : ℝ} (hcN : 0 < cN) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε')
    (hε : ε + ε' ≤ 1 / 20)
    (hFR2 : P.GenFR2_53h L K xd Δ hΔ σ0sq hσ n
      ((fun θ : (Fin (q + 1) → ℝ) × P2Vec r => P.rawG_53h L Δ σ0sq n θ.1) '' Θfar)
      (C4G_53h q C * ρ) ρ sp Kf Hs w cN ε ε'),
    ∃ B : FarBlockData ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1) → ℤ) (Fin d → ℤ) c₀
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n 0 P.η0)
        (fun θ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      B.δ = C' * ρ * Real.log n' ∧ B.δ' = 3 * C4G_53h q C * ρ * Real.log n' ∧ B.ε = ε ∧ B.ε' = ε' ∧
      B.L = Lb ∧ B.K = bandIdx d sp Kf Hs ∧ (B.s.card : ℝ) ≤ (4 * R / ρ + 2) ^ (q + 1) ∧
      cs * Kf ^ d / sp ^ d ≤ 2 * (B.K.card : ℝ) := by
  have hd0 : 0 < d := hd
  obtain ⟨C₀s, cs, Cb, c', Cs, Ks, hC₀s, hcs, hCb, hc', hCs, HS⟩ := h.sep_lattice_53h hd0
  refine ⟨C₀s, cs, c', Cs, Ks, hC₀s, hcs, hc', hCs, fun L K xd Δ hΔ σ0sq hσ n Θfar hne R σlo hR0 hΘ hσl ρ s hρ
    hρ1 hρs hs n' C₂ C' Cρ hn hnn hC₂ hσlo hρσ hρn hC' hC'σ hexp hnK Hs u hH Kf sp hKf1 hKfs hsp hspK hspd
    hKfn bβ hbβ0 hbβK hbβ c₀ Lb hc₀ w cN ε ε' hcN h0 h0' hε hFR2 => ?_⟩
  have hC := h.C_nonneg_52m
  set φ : (Fin (q + 1) → ℝ) × P2Vec r → Fin (q + 1) → ℝ := fun θ => P.rawG_53h L Δ σ0sq n θ.1
  obtain ⟨A, hAδ, hAcard, cc, hcS, hSp⟩ := h.farFR1_53h hd L K xd Δ hΔ σ0sq hσ n Θfar hne hR0
    (fun θ hθ => ⟨(hΘ θ hθ).1, h.sub (hΘ θ hθ).2.1, (hΘ θ hθ).2.2⟩) hσl hρ hρ1 hρs hs hn hnn hC₂ hσlo hρσ hρn hC'
    hC'σ hexp hnK
  obtain ⟨hcnt, hsepL⟩ := HS Hs u hH Kf sp hKf1 hKfs hsp hspK hspd
  set t : ℝ := C4G_53h q C * ρ with htdef
  have ht0 : 0 ≤ t := mul_nonneg (C4G_nonneg_53h hC) hρ.le
  have hf0 : ∀ ω, 0 < P.f0G_53h ω := fun ω => Real.exp_pos _
  have hfp : ∀ p ω, 0 < P.fplusG_53h t p ω := fun p ω => mul_pos (P.fG_pos_53h p ω) (Real.exp_pos _)
  set Kb := bandIdx d sp Kf Hs
  set D₀ : (Fin d → ℤ) → ℝ := fun k => cN * P.f0G_53h (lcPt d sp k)
  set Dg : (Fin (q + 1) → ℤ) → (Fin d → ℤ) → ℝ := fun Q k => cN * P.fplusG_53h t (cc Q) (lcPt d sp k)
  set Ssig : (Fin (q + 1) → ℤ) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun Q =>
    specCov volume (xd n) (P.fplusG_53h t (cc Q))
  set Sn : (Fin (q + 1) → ℤ) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun Q => (cc Q (Fin.last q) + ρ) • 1
  set xc : (Fin (q + 1) → ℤ) → (Fin d → ℤ) → ℝ := fun Q k =>
    Real.log (P.fG_53h (cc Q) (lcPt d sp k) / P.f0G_53h (lcPt d sp k))
  have hcprop : ∀ Q, σlo ≤ cc Q (Fin.last q) ∧ Fin.init (cc Q) ∈ Θ ∧ bβ ≤ |Fin.init (cc Q) P.iβ - P.β0| :=
    fun Q => by
      obtain ⟨θ, hθ, hθc⟩ := hcS Q
      rw [← hθc]
      exact ⟨hσl θ hθ, (hΘ θ hθ).2.1, hbβ θ hθ⟩
  have hS₀ : ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n 0 P.η0).IsHermitian :=
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig_pd n 0 P.η0).isHermitian
  have hSsig : ∀ Q, (Ssig Q).IsHermitian := fun Q => by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Ssig]
    exact specCov_symm _ _
  have hSn : ∀ Q, (Sn Q).PosSemidef := fun Q => by
    have : 0 ≤ cc Q (Fin.last q) + ρ := by linarith [(hcprop Q).1]
    exact Matrix.PosSemidef.one.smul this
  have hsplit : ∀ Q, Ssig Q + Sn Q = A.Sp Q := fun Q => by
    rw [hSp Q]; rfl
  have hN : ∀ Q, ∀ S ⊆ Kb,
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * @id (Matrix (Fin (K n)) (Fin (K n)) ℝ)
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.farCov.Sig n 0 P.η0) * (rowsOn w S)ᵀ) *
          nrmDiag (nomOn D₀ S) - 1‖ ≤ ε + ε' ∧
      ‖nrmDiag (nomOn (Dg Q) S) * (rowsOn w S * Ssig Q * (rowsOn w S)ᵀ) * nrmDiag (nomOn (Dg Q) S) - 1‖ ≤ ε ∧
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * Sn Q * (rowsOn w S)ᵀ) * nrmDiag (nomOn D₀ S)‖ ≤ ε' :=
    fun Q S hS => hFR2 (cc Q) (hcS Q) S hS
  have hδ' : ∀ Q ∈ A.s, ∀ k ∈ Kb, |Real.log (Dg Q k / D₀ k) - xc Q k| ≤ 3 * C4G_53h q C * ρ * Real.log n' := by
    intro Q _ k hk
    have hmem := (mem_bandIdx hsp k).1 hk
    have hkn : ‖lcPt d sp k‖ ≤ n' := hmem.1.2.trans hKfn
    have hC4 : 0 ≤ C4G_53h q C * ρ := ht0
    exact deltaPrime_fplus hcN hC4 (by rw [hnn]; exact hn) (hf0 _) (P.fG_pos_53h (cc Q) _) hkn
  have hsep : ∀ Q ∈ A.s, c₀ * (2 * Kb.card) / Lb ^ 2 ≤ ∑ k ∈ Kb, min (xc Q k ^ 2) 1 := by
    intro Q _
    obtain ⟨hσQ, hθQ, hbQ⟩ := hcprop Q
    have hx : ∀ k, xc Q k = P.ℓ (Fin.init (cc Q)) P.η0 (lcPt d sp k) - P.ℓ P.ϑ0 P.η0 (lcPt d sp k) := fun k => by
      simp only [xc, fG_53h, f0G_53h]
      rw [← Real.exp_sub, Real.log_exp]
    simp only [hx]
    refine le_trans ?_ (hsepL _ hθQ (hbβK.trans hbQ))
    have hm0 : 0 ≤ 2 * (Kb.card : ℝ) := by positivity
    have hmin : min (bβ ^ 2) 1 ≤ min ((Fin.init (cc Q) P.iβ - P.β0) ^ 2) 1 := by
      refine min_le_min_right _ ?_
      rw [← sq_abs (Fin.init (cc Q) P.iβ - P.β0)]
      exact pow_le_pow_left₀ hbβ0 hbQ 2
    have hX : c₀ / Lb ^ 2 ≤ c' * (c * min ((Fin.init (cc Q) P.iβ - P.β0) ^ 2) 1 -
        Cs * (sp / Kf + 8 * C / Kf * sp)) := by
      refine hc₀.trans (mul_le_mul_of_nonneg_left ?_ hc'.le)
      have := mul_le_mul_of_nonneg_left hmin h.c_pos.le
      linarith
    calc c₀ * (2 * Kb.card) / Lb ^ 2 = 2 * (Kb.card : ℝ) * (c₀ / Lb ^ 2) := by ring
      _ ≤ 2 * (Kb.card : ℝ) * (c' * (c * min ((Fin.init (cc Q) P.iβ - P.β0) ^ 2) 1 -
          Cs * (sp / Kf + 8 * C / Kf * sp))) := mul_le_mul_of_nonneg_left hX hm0
      _ = _ := by ring
  obtain ⟨B, hBs, hBδ, hBδ', hBε, hBε', hBL, hBK⟩ := farBlockData_of_rows (c₀ := c₀) A Ssig Sn hsplit hS₀ hSsig
    hSn w Kb (D₀ := D₀) (Dg := Dg) (fun k => mul_pos hcN (hf0 _)) (fun Q k => mul_pos hcN (hfp _ _)) h0 h0' hε
    hN xc hδ' hsep
  refine ⟨B, hBδ.trans hAδ, hBδ', hBε, hBε', hBL, hBK, ?_, ?_⟩
  · rw [hBs]; exact hAcard
  · rw [hBK]; exact hcnt

end NlBetaFamily

end MLEJets.NlBeta
