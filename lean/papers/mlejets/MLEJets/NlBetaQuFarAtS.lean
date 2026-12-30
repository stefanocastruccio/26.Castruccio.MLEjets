import MLEJets.NlBetaQuFar
import MLEJets.QuFarFR1W

/-!
# `prop:qumle`, far region: the block data of `cor:far`(b) at one sample size, smoothed brackets

As `MLEJets/NlBetaQuFarAt.lean` with the bracket weight `X̃ = 2 + ½log(1+|ω|²)` (`brS`, `farFR1_sepW`), so that
(FR2) is asked at differentiable upper brackets; `δ' = 4C₄ρ log n` (`deltaPrime_fplusS`).

Paper: `supp/tool_far.tex`, proof of `cor:far`(b): cover by cubes of side `ρ = 𝓛^{-κ₃}`, (FR1) by
`lem:far-brackets`(i),(iii) (separation of `ass:quasi`), (FR2) by `lem:nlsparse`(b), (FR3) by `lem:far-lattice` and
`eq:far-bandK` at the scale `K = n^{1/d}𝓛^{-κ₁}`.

* **`quFar_blockData_at`**: there are constants (depending only on `d`, `β₊`) such that at every `n` satisfying the
  numerical side conditions listed in the statement, there is a `FarBlockData` for the covariances of `p1CovC` on the
  far set `Afₙ` with `L = 𝓛`, `δ = C'ρ log n`, `δ' = 3C₄ρ log n`, `ε = εₙ`, `ε' = 0`, `𝒦 = sℤ^d ∩ B ∩ H`,
  `c₀ = c'c_b/2`, `𝒩 ≤ (4R/ρ+2)^{q+r}` and `cK^d/s^d ≤ 2#𝒦`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Matrix MLEJets.QuFar MLEJets.FarBlocks
open MLEJets.Bridge GaussianLean.Skeleton
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)


/-- `δ'` for the smoothed upper bracket `f_Qe^{aX̃}`: `|log(D_g(k)/D₀(k)) - x_k(Q)| = aX̃(k) ≤ 4a log n` for
`|k| ≤ n`, `n ≥ 3`. -/
theorem deltaPrime_fplusS {c a n : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hn : 3 ≤ n) {f₀ fQ : E → ℝ} {k : E}
    (hf₀ : 0 < f₀ k) (hfQ : 0 < fQ k) (hk : ‖k‖ ≤ n) :
    |Real.log (c * (fQ k * Real.exp (a * brS k)) / (c * f₀ k)) - Real.log (fQ k / f₀ k)| ≤
      4 * a * Real.log n := by
  have e : c * (fQ k * Real.exp (a * brS k)) / (c * f₀ k) = fQ k / f₀ k * Real.exp (a * brS k) := by
    field_simp
  rw [e, Real.log_mul (div_pos hfQ hf₀).ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg ha (brS_nonneg k))]
  have hn0 : 0 < n := by linarith
  have h1 : Real.log (1 + ‖k‖) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hn0.ne']; exact Real.log_le_log (by positivity) (by linarith)
  have h3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hl3 : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hl2 := Real.log_two_lt_d9
  have hb : brS k ≤ 4 * Real.log n := by
    have := brS_le k; norm_num at hl2; linarith
  calc a * brS k ≤ a * (4 * Real.log n) := mul_le_mul_of_nonneg_left hb ha
    _ = 4 * a * Real.log n := by ring

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

set_option maxHeartbeats 2000000 in
/-- **The block data of `cor:far`(b) at one `n`** (see the module docstring). -/
theorem quFar_blockData_atS (hd : 1 ≤ d) (βp : ℝ) (hβp : 0 ≤ 2 * βp + 1) :
    ∃ cW > (0 : ℝ), ∃ C₀l c c' C' : ℝ, 0 < C₀l ∧ 0 < c ∧ 0 < c' ∧ 0 ≤ C' ∧
    ∀ (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n))
      (Δ : ℕ → Fin q → ℝ) {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
      (hN : P.QuNearF Θc H w₀ RΘ CF BH) {βm cP CP Mη G cb K₀ : ℝ}
      {Lω : (Fin q → ℝ) → P2Vec r → E → (E →L[ℝ] ℝ)}
      (hF : P.QuFarF Θc Θn H H₁ βm βp cP CP Mη G cb K₀ Lω) (hMη : 0 ≤ Mη) (hG : 0 ≤ G)
      {a₀ κ₁ κ₃ Lχ : ℝ} {Hs : Set E} {u₀ : E} (hHs : HalfSpaceLike Hs u₀) {ε : ℕ → ℝ}
      {R : ℝ} (hR : 0 ≤ R) {b : ℕ → ℝ}
      (hSR : ∀ n, ∀ p ∈ P.farRaw Θn H₁ (b n), ∀ i, |p i| ≤ R)
      {cs Cl : ℝ} (n : ℕ)
      (hsep : ∀ j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
      (hS0 : (P.farRaw Θn H₁ (b n)).Nonempty)
      (hn3 : 3 ≤ (Kd n : ℝ)) (hΛ1 : 1 ≤ Lf d Kd n)
      (ha1 : (q * (CF + 2) / 2 + Mη * r / 2) * Lf d Kd n ^ (-κ₃) ≤ 1)
      (has : (q * (CF + 2) / 2 + Mη * r / 2) * Lf d Kd n ^ (-κ₃) ≤ βm - d / 2)
      (ha₀ : (q * (CF + 2) / 2 + Mη * r / 2) * Lf d Kd n ^ (-κ₃) ≤ a₀)
      (hκ₃ : 0 ≤ κ₃) (hCl0 : 0 ≤ Cl)
      (hϱ : 0 < cs)
      (hCl : (Kd n : ℝ) ^ (-Cl) ≤ cW * (cP * Real.exp (-2)) *
        (min (cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) 1) ^ (2 * ((2 * βp + 1) / 2) - d))
      (hnK : 2 * (CP * Real.exp 2 * d * volume.real (Metric.ball (0 : E) 1) / (βm + d / 2 - d)) /
        max (4 * (q * (CF + 2) / 2 + Mη * r / 2) * ((3 + κ₃ + Cl) / (βm - d / 2) + 3)) 2 ≤ (Kd n : ℝ))
      (hFR2 : ∃ (w : (Fin d → ℤ) → Fin (Kd n) → ℂ) (cN : ℝ), 0 < cN ∧
        ∀ S ⊆ bandIdx d (sF Lχ (Lf d Kd n)) (KF κ₁ (Lf d Kd n)) Hs,
          ‖nrmCov w S (fun k => cN * P.f0 (lcPt d (sF Lχ (Lf d Kd n)) k)) (specCov volume (x n) P.f0) - 1‖ ≤
            ε n ∧
          ∀ θ ∈ Θc, ∀ η ∈ H, ∀ a : ℝ, 0 ≤ a → a ≤ a₀ →
            ‖nrmCov w S (fun k => cN * (Real.exp (P.ℓ θ η (lcPt d (sF Lχ (Lf d Kd n)) k)) *
                Real.exp (a * brS (lcPt d (sF Lχ (Lf d Kd n)) k))))
              (specCov volume (x n) (fun ω => Real.exp (P.ℓ θ η ω) * Real.exp (a * brS ω))) - 1‖ ≤ ε n)
      (hε0 : 0 ≤ ε n) (hε20 : ε n ≤ 1 / 20)
      (hK1 : 1 ≤ KF κ₁ (Lf d Kd n)) (hs0 : 0 < sF Lχ (Lf d Kd n))
      (hsK : sF Lχ (Lf d Kd n) ≤ KF κ₁ (Lf d Kd n) / C₀l)
      (hsd : Real.sqrt d * sF Lχ (Lf d Kd n) ≤ KF κ₁ (Lf d Kd n) / 2)
      (hK₀ : K₀ ≤ KF κ₁ (Lf d Kd n)) (hKn : KF κ₁ (Lf d Kd n) ≤ (Kd n : ℝ))
      (hblog : 1 / Real.log (KF κ₁ (Lf d Kd n)) ≤ b n) (hbΛ : 1 / Lf d Kd n ≤ b n)
      (herr : C' * (sF Lχ (Lf d Kd n) / KF κ₁ (Lf d Kd n) +
        4 * (2 * G) / KF κ₁ (Lf d Kd n) * sF Lχ (Lf d Kd n)) ≤ cb / (2 * Lf d Kd n ^ 2)),
    ∃ B : FarBlockData ((Fin q → ℝ) × P2Vec r) (Fin (q + r) → ℤ) (Fin d → ℤ) (c' * cb / 2)
      (((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n 0
        ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).η₀)
      (fun θ => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n θ.1 θ.2)
      (P.farSet L Δ Θn H₁ b n),
      B.L = Lf d Kd n ∧
      B.δ = max (4 * (q * (CF + 2) / 2 + Mη * r / 2) * ((3 + κ₃ + Cl) / (βm - d / 2) + 3)) 2 *
        Lf d Kd n ^ (-κ₃) * Real.log (Kd n) ∧
      B.δ' = 4 * (q * (CF + 2) / 2 + Mη * r / 2) * Lf d Kd n ^ (-κ₃) * Real.log (Kd n) ∧
      B.ε = ε n ∧ B.ε' = 0 ∧
      (B.s.card : ℝ) ≤ (4 * R / Lf d Kd n ^ (-κ₃) + 2) ^ (q + r) ∧
      c * KF κ₁ (Lf d Kd n) ^ d / sF Lχ (Lf d Kd n) ^ d ≤ 2 * (B.K.card : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨cW, hcW, hFR1⟩ := farFR1_sepW (d := d) (s₁ := 2 * βp) hβp
  obtain ⟨C₀l, c, C, c', C', hC₀l, hc, hC, hc', hC', hsepG⟩ := far_sep_grad (d := d) (by omega)
  refine ⟨cW, hcW, C₀l, c, c', C', hC₀l, hc, hc', hC', ?_⟩
  intro L Kd x hx Δ Θc Θn H H₁ w₀ RΘ CF BH hN βm cP CP Mη G cb K₀ Lω hF hMη hG a₀ κ₁ κ₃ Lχ Hs u₀ hHs ε R hR b
    hSR cs Cl n hsep hS0 hn3 hΛ1 ha1 has ha₀ hκ₃ hCl0 hϱ hCl hnK hFR2 hε0 hε20 hK1 hs0 hsK hsd hK₀ hKn hblog hbΛ herr
  set Λ := Lf d Kd n with hΛ
  set Kn : ℝ := (Kd n : ℝ) with hKn'
  set C₄ := q * (CF + 2) / 2 + Mη * r / 2 with hC₄
  set ρ := Λ ^ (-κ₃) with hρdef
  set a := C₄ * ρ with hadef
  set s := sF Lχ Λ with hsdef
  set K := KF κ₁ Λ with hKdef
  set C₂ := (3 + κ₃ + Cl) / (βm - d / 2) with hC₂
  set C'' := max (4 * C₄ * (C₂ + 3)) 2 with hC''
  have hCF := hN.CF_nonneg
  have hC₄0 : 0 ≤ C₄ := by positivity
  have hΛ0 : 0 < Λ := by linarith
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hΛ0 _
  have ha0 : 0 ≤ a := mul_nonneg hC₄0 hρ0.le
  have hβd : 0 < βm - d / 2 := by have := hF.βlo; linarith
  have hKn0 : 0 < Kn := by linarith
  have hΛKn : Λ ≤ Kn := by
    have h1 : Real.log Kn ≤ Kn - 1 := Real.log_le_sub_one_of_pos hKn0
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog0 : 0 ≤ Real.log Kn := Real.log_nonneg (by linarith)
    calc Λ = Real.log Kn / d := rfl
      _ ≤ Real.log Kn := div_le_self hlog0 hd1
      _ ≤ Kn := by linarith
  -- the cover and (FR1)
  set S := P.farRaw Θn H₁ (b n) with hSdef
  have hSc : ∀ p ∈ S, rawθ p ∈ Θc ∧ rawη p ∈ H := fun p hp => ⟨hF.sub hp.1, hF.sub1 hp.2.2⟩
  have hbr : ∀ p ∈ S, ∀ c ∈ S, ‖p - c‖ ≤ ρ / 2 → ∀ ω,
      |Real.log (P.rawF p ω) - Real.log (P.rawF c ω)| ≤ a * brS ω := fun p hp c hc hpc ω =>
    (P.bracket_bound hN hMη hF.nuis (hSc p hp).1 (hSc p hp).2 (hSc c hc).1 (hSc c hc).2 hρ0.le hpc ω).trans
      (mul_le_mul_of_nonneg_left (brW_le_brS ω) ha0)
  have hflo : ∀ c ∈ S, ∀ ω, cP * (1 + ‖ω‖) ^ (-(2 * βp)) ≤ P.rawF c ω := by
    intro c hc ω
    obtain ⟨h1, h2⟩ := hSc c hc
    refine le_trans ?_ (hF.lo _ h1 _ h2 ω)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_)
      hF.cP_pos.le
    linarith [(hF.βrange _ h1).2]
  have hCP : 0 ≤ CP := by
    have h := (Real.exp_pos _).le.trans (hF.hi _ hN.mem0 _ hN.η0mem 0)
    have : 0 < (1 + ‖(0 : E)‖) ^ (-(2 * P.ϑ0 P.iβ)) := by positivity
    exact nonneg_of_mul_nonneg_left h this
  have hfhi : ∀ c ∈ S, ∀ ω, P.rawF c ω ≤ CP * (1 + ‖ω‖) ^ (-(2 * βm)) := by
    intro c hc ω
    obtain ⟨h1, h2⟩ := hSc c hc
    refine (hF.hi _ h1 _ h2 ω).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_) hCP
    linarith [(hF.βrange _ h1).1]
  set ϱ := min (cs * Kn ^ (-(1 / (d : ℝ)))) 1 with hϱdef
  have hϱ0 : 0 < ϱ := lt_min (by positivity) one_pos
  have hsepϱ : ∀ j k, j ≠ k → ϱ ≤ dist (x n j) (x n k) := fun j k hjk =>
    (min_le_left _ _).trans (hsep j k hjk)
  have hρn : Kn ^ (-κ₃) ≤ ρ := Real.rpow_le_rpow_of_nonpos hΛ0 hΛKn (by linarith)
  have hC'a : 4 * (a / ρ) * (C₂ + 3) ≤ C'' := by
    rw [hadef, mul_div_assoc, div_self hρ0.ne', mul_one]; exact le_max_left _ _
  have hexp : 2 + κ₃ + Cl ≤ C₂ * ((βm + d / 2) - d) := by
    rw [hC₂, show (βm + d / 2) - d = βm - d / 2 by ring, div_mul_cancel₀ _ hβd.ne']; linarith
  obtain ⟨A, hAδ, hAcard, cen, hcS, hSm, hSp⟩ := hFR1 (x n) (hx n) continuous_brS brS_nonneg brS_le (f := P.rawF) (fun p ω => Real.exp_pos _)
    P.rawF_integrable hS0 hR (hSR n) hρ0 ha0 ha1 hbr hF.cP_pos hCP hflo hfhi
    (s₀ := 2 * βm) (s := βm + d / 2) (by linarith) (by linarith) hϱ0 (min_le_right _ _) hsepϱ
    (n := Kn) (C₂ := C₂) (C' := C'') (Cρ := κ₃) (Cl := Cl) hn3 rfl
    (div_nonneg (by linarith) hβd.le) hρn hC'a (le_max_right _ _) hexp hnK hCl
    (P.rawφ L Δ n) (P.farSet L Δ Θn H₁ b n) (fun θ hθ => P.rawφ_mem_farRaw L Δ b n hθ)
    (fun θ => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n θ.1 θ.2)
    (fun θ _ => by
      show specCov volume (x n) ((P.p1CovC L Kd x Δ).F n θ.1 θ.2) = _
      rw [P.rawF_φ])
  -- (FR2)
  obtain ⟨w, cN, hcN, hw⟩ := hFR2
  set fp : (Fin (q + r) → ℤ) → E → ℝ := fun k ω => P.rawF (cen k) ω * Real.exp (a * brS ω) with hfp
  have hS₀ : ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n 0
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).η₀ = specCov volume (x n) P.f0 := by
    show specCov volume (x n) ((P.p1CovC L Kd x Δ).F n 0 (P.p1CovC L Kd x Δ).η0) = specCov volume (x n) P.f0
    rw [(P.p1CovC L Kd x Δ).F_zero n]; rfl
  obtain ⟨Sig0, hSig0⟩ : ∃ M : Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ,
      M = ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n 0
        ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).η₀ := ⟨_, rfl⟩
  have hS₀' : Sig0 = specCov volume (x n) P.f0 := hSig0.trans hS₀
  set D₀ : (Fin d → ℤ) → ℝ := fun k => cN * P.f0 (lcPt d s k) with hD₀
  set Dg : (Fin (q + r) → ℤ) → (Fin d → ℤ) → ℝ := fun Q k => cN * fp Q (lcPt d s k) with hDg
  set xc : (Fin (q + r) → ℤ) → (Fin d → ℤ) → ℝ := fun Q k =>
    Real.log (P.rawF (cen Q) (lcPt d s k) / P.f0 (lcPt d s k)) with hxc
  set Kset := bandIdx d s K Hs with hKset
  have hNorm : ∀ Q, ∀ S' ⊆ Kset,
      ‖nrmDiag (nomOn D₀ S') * (rowsOn w S' * Sig0 * (rowsOn w S')ᵀ) *
          nrmDiag (nomOn D₀ S') - 1‖ ≤ ε n + 0 ∧
      ‖nrmDiag (nomOn (Dg Q) S') * (rowsOn w S' * A.Sp Q * (rowsOn w S')ᵀ) * nrmDiag (nomOn (Dg Q) S') - 1‖ ≤
        ε n ∧
      ‖nrmDiag (nomOn D₀ S') * (rowsOn w S' * (0 : Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ) * (rowsOn w S')ᵀ) *
        nrmDiag (nomOn D₀ S')‖ ≤ 0 := by
    intro Q S' hS'
    obtain ⟨h1, h2⟩ := hw S' hS'
    refine ⟨?_, ?_, by simp⟩
    · rw [add_zero, hS₀']; exact h1
    · rw [hSp Q]
      have h3 := h2 (rawθ (cen Q)) (hSc _ (hcS Q)).1 (rawη (cen Q)) (hSc _ (hcS Q)).2 a ha0 (by linarith)
      exact h3
  have hD₀ : ∀ k, 0 < D₀ k := fun k => mul_pos hcN ((P.p1CovC L Kd x Δ).f0_pos _)
  have hDg : ∀ Q k, 0 < Dg Q k := fun Q k => mul_pos hcN (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  -- (FR1)/(FR3): `δ'`
  have hkK : ∀ k ∈ Kset, ‖lcPt d s k‖ ≤ Kn := fun k hk =>
    (((mem_bandIdx hs0 k).1 hk).1.2).trans hKn
  have hδ' : ∀ Q ∈ A.s, ∀ k ∈ Kset, |Real.log (Dg Q k / D₀ k) - xc Q k| ≤ 4 * C₄ * ρ * Real.log Kn := by
    intro Q _ k hk
    have := deltaPrime_fplusS hcN (mul_nonneg hC₄0 hρ0.le) hn3 (f₀ := P.f0) (fQ := P.rawF (cen Q))
      ((P.p1CovC L Kd x Δ).f0_pos _) (Real.exp_pos _) (hkK k hk)
    rw [show 4 * C₄ * ρ * Real.log Kn = 4 * (C₄ * ρ) * Real.log Kn by ring]
    exact this
  -- (FR3)
  have hsepQ : ∀ Q ∈ A.s, (c' * cb / 2) * (2 * Kset.card) / Λ ^ 2 ≤ ∑ k ∈ Kset, min (xc Q k ^ 2) 1 := by
    intro Q _
    obtain ⟨hθQ, hbQ, hηQ⟩ := hcS Q
    have hθc := hF.sub hθQ
    have hηc := hF.sub1 hηQ
    obtain ⟨-, -, hlat⟩ := hsepG Hs u₀ hHs K s hK1 hs0 hsK hsd
    set xf : E → ℝ := fun ω => P.ℓ (rawθ (cen Q)) (rawη (cen Q)) ω - P.ℓ P.ϑ0 P.η0 ω with hxf
    have hxev : ∀ ω, xf (-ω) = xf ω := fun ω => by simp only [hxf, P.even]
    have hxm : Measurable xf := (P.meas _ _).sub (P.meas _ _)
    have hxd : ∀ ω, ω ≠ 0 → HasFDerivAt xf (Lω (rawθ (cen Q)) (rawη (cen Q)) ω - Lω P.ϑ0 P.η0 ω) ω ∧
        ‖Lω (rawθ (cen Q)) (rawη (cen Q)) ω - Lω P.ϑ0 P.η0 ω‖ ≤ (2 * G) * (1 + ‖ω‖)⁻¹ := by
      intro ω hω
      obtain ⟨h1, h2⟩ := hF.grad _ hθc _ hηc ω hω
      obtain ⟨h3, h4⟩ := hF.grad _ hN.mem0 _ hN.η0mem ω hω
      refine ⟨h1.sub h3, (norm_sub_le _ _).trans (by linarith)⟩
    have hL := hlat (2 * G) xf _ (by positivity) hxev hxm hxd
    have hband := hF.band _ hθQ _ hηQ K hK₀ (hblog.trans hbQ) 0
    simp only [sub_zero] at hband
    have hmin : 1 / Λ ^ 2 ≤ min ((rawθ (cen Q) P.iβ - P.β0) ^ 2) 1 := by
      refine le_min ?_ ?_
      · have h1 : 1 / Λ ≤ |rawθ (cen Q) P.iβ - P.β0| := hbΛ.trans hbQ
        have h0 : 0 ≤ 1 / Λ := by positivity
        calc 1 / Λ ^ 2 = (1 / Λ) ^ 2 := by ring
          _ ≤ |rawθ (cen Q) P.iβ - P.β0| ^ 2 := pow_le_pow_left₀ h0 h1 2
          _ = (rawθ (cen Q) P.iβ - P.β0) ^ 2 := sq_abs _
      · rw [div_le_one (by positivity)]; nlinarith
    have hI : cb / Λ ^ 2 ≤ (∫ ω in closedAnnulus (K / 2) K, min (xf ω ^ 2) 1) / K ^ d := by
      refine le_trans ?_ hband
      calc cb / Λ ^ 2 = cb * (1 / Λ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin hF.cb_pos.le
    have hm0 : 0 ≤ 2 * (Kset.card : ℝ) := by positivity
    have hsum : ∑ m ∈ Kset, min (xf (lcPt d s m) ^ 2) 1 = ∑ k ∈ Kset, min (xc Q k ^ 2) 1 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hxc, hxf, rawF, f0]
      rw [← Real.exp_sub, Real.log_exp]
    rw [← hsum]
    refine le_trans ?_ hL
    have hdiff : cb / (2 * Λ ^ 2) ≤ (∫ ω in closedAnnulus (K / 2) K, min (xf ω ^ 2) 1) / K ^ d -
        C' * (s / K + 4 * (2 * G) / K * s) := by
      have : cb / Λ ^ 2 = cb / (2 * Λ ^ 2) + cb / (2 * Λ ^ 2) := by field_simp; ring
      linarith
    calc c' * cb / 2 * (2 * (Kset.card : ℝ)) / Λ ^ 2 = c' * (2 * (Kset.card : ℝ)) * (cb / (2 * Λ ^ 2)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hc'.le hm0)
  have hS0sym : Sig0.IsHermitian := by
    rw [hS₀', Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact specCov_symm _ _
  have hSpsym : ∀ Q, (A.Sp Q).IsHermitian := fun Q => by
    rw [hSp Q, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact specCov_symm _ _
  have hε1 : ε n + 0 ≤ 1 / 20 := by linarith
  have hZ : ∀ Q : Fin (q + r) → ℤ, (A.Sp Q + (0 : Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ)) = A.Sp Q :=
    fun Q => add_zero _
  rw [← hSig0]
  obtain ⟨B, hBs, hBδ, hBδ', hBε, hBε', hBL, hBK⟩ := farBlockData_of_rows (S₀ := Sig0) A A.Sp
    (fun _ => (0 : Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ)) hZ hS0sym hSpsym
    (fun Q => PosSemidef.zero) w Kset hD₀ hDg hε0 le_rfl hε1 hNorm xc hδ' hsepQ
  have hlat := (hsepG Hs u₀ hHs K s hK1 hs0 hsK hsd).1
  refine ⟨B, hBL, by rw [hBδ, hAδ], by rw [hBδ'], hBε, hBε', by rw [hBs]; exact hAcard, by rw [hBK]; exact hlat⟩

end NlBetaFamily

end MLEJets.NlBeta
