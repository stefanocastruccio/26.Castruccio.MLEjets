import MLEJets.NlBetaQuFarSeq
import MLEJets.Bridge.P1CorVerifyDQumlePaper

/-!
# `prop:qumle`, far region: `cor:far`(b) along the sequence for the noiseless model

* **`quFar_blocks`**: from the paper's hypotheses of the far region (`QuNearF` for the log-score bounds, `QuFarF` for
  `ass:nlbeta`(i),(iii)), the quasi-uniform design (`n` points, separation `c_sn^{-1/d}`), `|Lₙ − (1/d)log n| ≤ B_L`,
  `Θₙ ⊇ ball(ϑ₀,ρ)`, `H₁ ≠ ∅`, `C₀ > 1`, and the named input `QuFR2` (`lem:nlsparse`(b)) with `εₙ ≤ C𝓛^{-1-η}`:
  a `FarBlockData` on the far set `Afₙ` at **every** `n` (`farBlockData_crude` at the finitely many small `n`), with the
  budget of `prop:far` eventually, `κₙ → ∞`, `log 𝒩ₙ = o(κₙ)` and `κₙ ≥ cn(log n)^{-C}` (`cor_far_budget_b`, with
  `κ₃ = (κ₁+2)d + 4`).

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

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The raw far points are bounded: `|p_i| ≤ ∑|ϑ₀ₐ| + R_Θ + R_H`. -/
lemma farRaw_bdd {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w₀ RΘ CF BH) (hsub : Θn ⊆ Θc) (hsub1 : H₁ ⊆ H) {RH : ℝ}
    (hRH : ∀ η ∈ H, ‖η‖ ≤ RH) (b : ℝ) :
    ∀ p ∈ P.farRaw Θn H₁ b, ∀ i, |p i| ≤ (∑ a, |P.ϑ0 a|) + RΘ + max RH 0 := by
  intro p hp i
  obtain ⟨h1, -, h3⟩ := hp
  have hR0 := hN.R_nonneg
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hθ : rawθ p j = p (Fin.castAdd r j) := rfl
    rw [← hθ]
    have hb := hN.bdd _ (hsub h1)
    have h2 : |rawθ p j - P.ϑ0 j| ≤ ∑ a, |rawθ p a - P.ϑ0 a| :=
      Finset.single_le_sum (f := fun a => |rawθ p a - P.ϑ0 a|) (fun a _ => abs_nonneg _) (Finset.mem_univ j)
    have h3' : |P.ϑ0 j| ≤ ∑ a, |P.ϑ0 a| :=
      Finset.single_le_sum (f := fun a => |P.ϑ0 a|) (fun a _ => abs_nonneg _) (Finset.mem_univ j)
    have := abs_sub_abs_le_abs_sub (rawθ p j) (P.ϑ0 j)
    have := le_max_right RH 0
    linarith
  · have hη : (rawη p) j = p (Fin.natAdd q j) := rfl
    rw [← hη]
    have h4 : |(rawη p) j| ≤ ‖rawη p‖ := by
      have := PiLp.norm_apply_le (rawη p) j
      rwa [Real.norm_eq_abs] at this
    have h5 := hRH _ (hsub1 h3)
    have h6 : 0 ≤ ∑ a, |P.ϑ0 a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    have := le_max_left RH 0
    linarith

/-- The type of the far-region block data at `n` (covariances of `p1CovC`, far set `Afₙ`). -/
abbrev QuFarT (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n))
    (Δ : ℕ → Fin q → ℝ) (Θn : Set (Fin q → ℝ)) (H₁ : Set (P2Vec r)) (b : ℕ → ℝ) (c₀ : ℝ) (n : ℕ) : Type :=
  FarBlockData ((Fin q → ℝ) × P2Vec r) (Fin (q + r) → ℤ) (Fin d → ℤ) c₀
    (((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n 0
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).η₀)
    (fun θ => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n θ.1 θ.2)
    (P.farSet L Δ Θn H₁ b n)

set_option maxHeartbeats 4000000 in
/-- **`cor:far`(b) for the noiseless model of `prop:qumle`** (see the module docstring). -/
theorem quFar_blocks (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n)
    {cs : ℝ} (hcs : 0 < cs) (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w₀ RΘ CF BH) {βm βp cP CP Mη G cb K₀ : ℝ}
    {Lω : (Fin q → ℝ) → P2Vec r → E → (E →L[ℝ] ℝ)}
    (hF : P.QuFarF Θc Θn H H₁ βm βp cP CP Mη G cb K₀ Lω) (hMη : 0 ≤ Mη) (hG : 0 ≤ G)
    (hHc : IsCompact H) {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {C0 : ℝ} (hC0 : 1 < C0)
    {a₀ κ₁ Lχ : ℝ} (ha₀ : 0 < a₀) (hκ₁ : 0 ≤ κ₁) (hLχ : 0 < Lχ) {Hs : Set E} {u₀ : E}
    (hHs : HalfSpaceLike Hs u₀) {ε : ℕ → ℝ} (hFR2 : P.QuFR2 Kd x Θc H a₀ κ₁ Lχ Hs ε)
    {Cε η' : ℝ} (hη' : 0 < η') (hεr : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ Cε * Lf d Kd n ^ (-1 - η')) :
    ∃ c₀ : ℝ, ∃ B : ∀ n, FarBlockData ((Fin q → ℝ) × P2Vec r) (Fin (q + r) → ℤ) (Fin d → ℤ) c₀
      (((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n 0
        ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).η₀)
      (fun θ => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Sig n θ.1 θ.2)
      (P.farSet L Δ Θn H₁ (cutP C0 L) n),
      (∀ᶠ n in atTop, (B n).budget) ∧ Tendsto (fun n => (B n).kap) atTop atTop ∧
      Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0) ∧
      ∃ c Cr : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * Kd n * Real.log (Kd n) ^ (-Cr) ≤ (B n).kap := by
  have hβ0 := hF.βrange _ hN.mem0
  have hβm : (d : ℝ) / 2 < βm := by have := hF.βlo; linarith
  have hβp : βm ≤ βp := hβ0.1.trans hβ0.2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨cW, hcW, C₀l, c, c', C', hC₀l, hc, hc', hC', hAt⟩ := P.quFar_blockData_at hd βp (by linarith)
  set κ₃ : ℝ := (κ₁ + 2) * d + 4 with hκ₃
  have hκ₃0 : 0 < κ₃ := by positivity
  set Cl : ℝ := (2 * βp + 1 - d) / d + 1 with hCl
  have hCl0 : 0 ≤ Cl := by have : 0 ≤ (2 * βp + 1 - d) / d := div_nonneg (by linarith) hd0.le; linarith
  set C₄ : ℝ := q * (CF + 2) / 2 + Mη * r / 2 with hC₄
  have hCF := hN.CF_nonneg
  have hC₄0 : 0 ≤ C₄ := by positivity
  obtain ⟨RH, hRH⟩ := hHc.isBounded.exists_norm_le
  set R : ℝ := (∑ a, |P.ϑ0 a|) + RΘ + max RH 0 with hR
  have hR0 : 0 ≤ R := by
    have := hN.R_nonneg; have := le_max_right RH 0
    have : 0 ≤ ∑ a, |P.ϑ0 a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith
  have hSR : ∀ n, ∀ p ∈ P.farRaw Θn H₁ (cutP C0 L n), ∀ i, |p i| ≤ R := fun n =>
    P.farRaw_bdd hN hF.sub hF.sub1 hRH _
  set Λ : ℕ → ℝ := fun n => Lf d Kd n with hΛ
  have hΛt : Tendsto Λ atTop atTop := lf_tendsto hd hK
  set C'' : ℝ := max (8 * C₄ * ((3 + κ₃ + Cl) / (βm - d / 2) + 1)) 2 with hC''
  -- the eventual numerical conditions
  have hΛ1 : ∀ᶠ n in atTop, 1 ≤ Λ n := hΛt.eventually_ge_atTop 1
  have hn3 : ∀ᶠ n in atTop, (3 : ℝ) ≤ Kd n := hK.eventually_ge_atTop 3
  have hρt : Tendsto (fun n => Λ n ^ (-κ₃)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hκ₃0).comp hΛt
  have ha : ∀ᶠ n in atTop, C₄ * Λ n ^ (-κ₃) ≤ min (min 1 (βm - d / 2)) a₀ := by
    have h := hρt.const_mul C₄; rw [mul_zero] at h
    exact h.eventually (Iic_mem_nhds (lt_min (lt_min one_pos (by linarith)) ha₀))
  have he : 0 ≤ 2 * ((2 * βp + 1) / 2) - (d : ℝ) := by linarith
  have hcc : 0 < cW * (cP * Real.exp (-1)) := mul_pos hcW (mul_pos hF.cP_pos (Real.exp_pos _))
  have hClev : ∀ᶠ n in atTop, (Kd n : ℝ) ^ (-Cl) ≤ cW * (cP * Real.exp (-1)) *
      (min (cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) 1) ^ (2 * ((2 * βp + 1) / 2) - d) := by
    filter_upwards [hK.eventually_ge_atTop
      (1 / (cW * (cP * Real.exp (-1)) * min cs 1 ^ (2 * ((2 * βp + 1) / 2) - (d : ℝ))))] with n h1
    have h := cl_bound hcc hcs hd0 he (by exact_mod_cast hK1 n) h1
    have e : -Cl = -((2 * ((2 * βp + 1) / 2) - (d : ℝ)) / d + 1) := by rw [hCl]; ring
    rw [e]; exact h
  have hnK : ∀ᶠ n in atTop, 2 * (CP * Real.exp 1 * d * volume.real (Metric.ball (0 : E) 1) / (βm + d / 2 - d)) /
      C'' ≤ (Kd n : ℝ) := hK.eventually_ge_atTop _
  have hεt : Tendsto (fun n => Cε * Λ n ^ (-1 - η')) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 + η')).comp hΛt).const_mul Cε
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp]; congr 2; ring
  have hε20 : ∀ᶠ n in atTop, ε n ≤ 1 / 20 := by
    filter_upwards [hεr, hεt.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))] with n h1 h2
    exact h1.2.trans h2
  have hKt : Tendsto (fun n => KF κ₁ (Λ n)) atTop atTop := (KF_tendsto κ₁).comp hΛt
  have hKge : ∀ᶠ n in atTop, max 1 K₀ ≤ KF κ₁ (Λ n) := hKt.eventually_ge_atTop _
  have hsKt : Tendsto (fun n => Λ n ^ 2 * (sF Lχ (Λ n) / KF κ₁ (Λ n))) atTop (𝓝 0) :=
    (sF_div_KF_tendsto hLχ).comp hΛt
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  set m₁ : ℝ := min (min (1 / C₀l) (1 / (2 * Real.sqrt d + 1))) (cb / (2 * (C' * (1 + 8 * G) + 1))) with hm₁
  have hm₁0 : 0 < m₁ := lt_min (lt_min (by positivity) (by positivity)) (div_pos hF.cb_pos (by positivity))
  have hsK : ∀ᶠ n in atTop, Λ n ^ 2 * (sF Lχ (Λ n) / KF κ₁ (Λ n)) ≤ m₁ := hsKt.eventually (Iic_mem_nhds hm₁0)
  have hgap : ∀ᶠ n in atTop, Λ n + (BL + 1) ≤ C0 * (Λ n - κ₁ * Real.log (Λ n)) :=
    hΛt.eventually (log_gap hC0 hκ₁)
  have hLge : ∀ n, Λ n - BL ≤ L n := fun n => by
    have := (abs_le.1 (hL n)).1; simp only [hΛ, Lf]; linarith
  have hLle : ∀ n, L n ≤ Λ n + BL := fun n => by
    have := (abs_le.1 (hL n)).2; simp only [hΛ, Lf]; linarith
  have hLt : Tendsto L atTop atTop :=
    tendsto_atTop_mono hLge (tendsto_atTop_add_const_right _ (-BL) hΛt |>.congr fun n => by ring)
  have hcut : Tendsto (cutP C0 L) atTop (𝓝 0) := by
    have hmax : Tendsto (fun n => max (L n) 1) atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hLt
    exact tendsto_const_nhds.div_atTop hmax
  have hcutρ : ∀ᶠ n in atTop, cutP C0 L n ≤ ρ / 2 := hcut.eventually (Iic_mem_nhds (half_pos hρ))
  -- the properties of the block data at large `n`
  set Props : ∀ n, P.QuFarT L Kd x hx Δ Θn H₁ (cutP C0 L) (c' * cb / 2) n → Prop := fun n B' =>
    B'.L = Λ n ∧ B'.δ = C'' * Λ n ^ (-κ₃) * Real.log (Kd n) ∧
      B'.δ' = 3 * C₄ * Λ n ^ (-κ₃) * Real.log (Kd n) ∧ B'.ε = ε n ∧ B'.ε' = 0 ∧
      (B'.s.card : ℝ) ≤ (4 * R / Λ n ^ (-κ₃) + 2) ^ (q + r) ∧
      c * KF κ₁ (Λ n) ^ d / sF Lχ (Λ n) ^ d ≤ 2 * (B'.K.card : ℝ) with hProps
  have hgood : ∀ᶠ n in atTop, ∃ B' : P.QuFarT L Kd x hx Δ Θn H₁ (cutP C0 L) (c' * cb / 2) n, Props n B' := by
    filter_upwards [hΛ1, hn3, ha, hClev, hnK, hFR2, hεr, hε20, hKge, hsK, hgap, hcutρ] with n h1 h3 ha' hcl hnk
      hfr2 hε hε20' hkg hsk hgp hcr
    have hΛ0 : 0 < Λ n := by linarith
    have hK0 : 0 < KF κ₁ (Λ n) := KF_pos hΛ0
    have hs0 : 0 < sF Lχ (Λ n) := sF_pos hLχ h1
    have hsK1 : sF Lχ (Λ n) / KF κ₁ (Λ n) ≤ m₁ := by
      have : sF Lχ (Λ n) / KF κ₁ (Λ n) ≤ Λ n ^ 2 * (sF Lχ (Λ n) / KF κ₁ (Λ n)) := by
        have h0 : 0 ≤ sF Lχ (Λ n) / KF κ₁ (Λ n) := by positivity
        have h2 : (1 : ℝ) ≤ Λ n ^ 2 := one_le_pow₀ h1
        calc sF Lχ (Λ n) / KF κ₁ (Λ n) = 1 * (sF Lχ (Λ n) / KF κ₁ (Λ n)) := (one_mul _).symm
          _ ≤ Λ n ^ 2 * (sF Lχ (Λ n) / KF κ₁ (Λ n)) := mul_le_mul_of_nonneg_right h2 h0
      exact this.trans hsk
    have hsKC : sF Lχ (Λ n) ≤ KF κ₁ (Λ n) / C₀l := by
      have h := hsK1.trans ((min_le_left _ _).trans (min_le_left _ _))
      rw [div_le_iff₀ hK0] at h; rw [le_div_iff₀ hC₀l]; nlinarith [one_div_mul_cancel hC₀l.ne']
    have hsd : Real.sqrt d * sF Lχ (Λ n) ≤ KF κ₁ (Λ n) / 2 := by
      have h := hsK1.trans ((min_le_left _ _).trans (min_le_right _ _))
      rw [div_le_iff₀ hK0] at h
      have h2 : Real.sqrt d * (1 / (2 * Real.sqrt d + 1) * KF κ₁ (Λ n)) ≤ KF κ₁ (Λ n) / 2 := by
        rw [div_mul_eq_mul_div, one_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      calc Real.sqrt d * sF Lχ (Λ n) ≤ Real.sqrt d * (1 / (2 * Real.sqrt d + 1) * KF κ₁ (Λ n)) :=
            mul_le_mul_of_nonneg_left h hsq.le
        _ ≤ _ := h2
    have herr : C' * (sF Lχ (Λ n) / KF κ₁ (Λ n) + 4 * (2 * G) / KF κ₁ (Λ n) * sF Lχ (Λ n)) ≤
        cb / (2 * Λ n ^ 2) := by
      have h := hsk.trans (min_le_right _ _)
      have e : C' * (sF Lχ (Λ n) / KF κ₁ (Λ n) + 4 * (2 * G) / KF κ₁ (Λ n) * sF Lχ (Λ n)) =
          C' * (1 + 8 * G) * (sF Lχ (Λ n) / KF κ₁ (Λ n)) := by field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      have hA : 0 ≤ C' * (1 + 8 * G) := by positivity
      have hx0 : 0 ≤ Λ n ^ 2 * (sF Lχ (Λ n) / KF κ₁ (Λ n)) := by positivity
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have hKn : KF κ₁ (Λ n) ≤ (Kd n : ℝ) := by
      have hK0' : (0 : ℝ) < Kd n := by linarith
      have hlog : 0 ≤ Real.log (Kd n) := Real.log_nonneg (by linarith)
      have e1 : Real.exp (Λ n) ≤ (Kd n : ℝ) := by
        calc Real.exp (Λ n) ≤ Real.exp (Real.log (Kd n)) :=
              Real.exp_le_exp.2 (div_le_self hlog (by exact_mod_cast hd))
          _ = Kd n := Real.exp_log hK0'
      have e2 : 1 ≤ Λ n ^ κ₁ := Real.one_le_rpow h1 hκ₁
      calc KF κ₁ (Λ n) = (Λ n ^ κ₁)⁻¹ * Real.exp (Λ n) := rfl
        _ ≤ 1 * Real.exp (Λ n) := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ e2) (Real.exp_pos _).le
        _ ≤ Kd n := by rw [one_mul]; exact e1
    have hlogK : Real.log (KF κ₁ (Λ n)) = Λ n - κ₁ * Real.log (Λ n) := by
      rw [KF, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_rpow hΛ0, Real.log_exp]
      ring
    have hmaxL : max (L n) 1 ≤ Λ n + (BL + 1) := by
      refine max_le (by linarith [hLle n]) ?_
      have : 0 ≤ BL := (abs_nonneg _).trans (hL n)
      linarith
    have hlK0 : 0 < Real.log (KF κ₁ (Λ n)) := by
      rw [hlogK]
      have : 0 < Λ n + (BL + 1) := by have : 0 ≤ BL := (abs_nonneg _).trans (hL n); linarith
      have h' : 0 < C0 * (Λ n - κ₁ * Real.log (Λ n)) := by linarith
      exact pos_of_mul_pos_right h' (by linarith)
    have hmax0 : 0 < max (L n) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hblog : 1 / Real.log (KF κ₁ (Λ n)) ≤ cutP C0 L n := by
      rw [cutP, div_le_div_iff₀ hlK0 hmax0, one_mul, hlogK]; linarith
    have hbΛ : 1 / Λ n ≤ cutP C0 L n := by
      rw [cutP, div_le_div_iff₀ hΛ0 hmax0, one_mul]
      have : 0 ≤ κ₁ * Real.log (Λ n) := mul_nonneg hκ₁ (Real.log_nonneg h1)
      nlinarith
    -- a far point
    have hS0 : (P.farRaw Θn H₁ (cutP C0 L n)).Nonempty := by
      set θ₁ : Fin q → ℝ := P.ϑ0 + (ρ / 2) • Pi.single P.iβ 1 with hθ₁
      refine ⟨Fin.append θ₁ (fun j => η₁ j), ?_, ?_, ?_⟩
      · have e : rawθ (Fin.append θ₁ (fun j => η₁ j)) = θ₁ := by funext i; simp [rawθ, Fin.append_left]
        rw [e]; refine hΘn0 ?_
        rw [mem_ball, dist_eq_norm, hθ₁, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hρ)]
        have : ‖(Pi.single P.iβ (1 : ℝ) : Fin q → ℝ)‖ ≤ 1 := by
          refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
          by_cases h : i = P.iβ
          · subst h; simp
          · simp [h]
        nlinarith
      · have e : rawθ (Fin.append θ₁ (fun j => η₁ j)) P.iβ = P.β0 + ρ / 2 := by
          simp [rawθ, Fin.append_left, hθ₁, P.β0_eq]
        rw [e, add_sub_cancel_left, abs_of_pos (half_pos hρ)]; exact hcr
      · have e : rawη (Fin.append θ₁ (fun j => η₁ j)) = η₁ := by simp only [rawη, Fin.append_right]
        rw [e]; exact hη₁
    have ha1 : C₄ * Λ n ^ (-κ₃) ≤ 1 := ha'.trans ((min_le_left _ _).trans (min_le_left _ _))
    have has : C₄ * Λ n ^ (-κ₃) ≤ βm - d / 2 := ha'.trans ((min_le_left _ _).trans (min_le_right _ _))
    have ha0' : C₄ * Λ n ^ (-κ₃) ≤ a₀ := ha'.trans (min_le_right _ _)
    exact hAt L Kd x hx Δ hN hF hMη hG hHs hR0 hSR n (hsep n) hS0 h3 h1 ha1 has ha0' hκ₃0.le hCl0 hcs hcl hnk
      hfr2 hε.1 hε20' ((le_max_left _ _).trans hkg) hs0 hsKC hsd ((le_max_right _ _).trans hkg) hKn hblog hbΛ
      herr
  -- the block data at every `n` (trivial ones where the construction is not available)
  have hex : ∀ n, ∃ B' : P.QuFarT L Kd x hx Δ Θn H₁ (cutP C0 L) (c' * cb / 2) n,
      (∃ B'' : P.QuFarT L Kd x hx Δ Θn H₁ (cutP C0 L) (c' * cb / 2) n, Props n B'') → Props n B' := by
    intro n
    by_cases h : ∃ B'' : P.QuFarT L Kd x hx Δ Θn H₁ (cutP C0 L) (c' * cb / 2) n, Props n B''
    · obtain ⟨B'', hB''⟩ := h; exact ⟨B'', fun _ => hB''⟩
    · obtain ⟨lam, Lam, hlam, hLam, hb⟩ := P.farSet_eig hd L Kd x hx Δ hF (by linarith : (0 : ℝ) ≤ βp) hcs
        (cutP C0 L) n (hK1 n) (hsep n)
      exact ⟨farBlockData_crude (c' * cb / 2) _ _ _ (0 : Fin (q + r) → ℤ) hlam hLam (fun θ hθ => (hb θ hθ).1)
        (fun θ hθ => (hb θ hθ).2) 1, fun h' => absurd h' h⟩
  choose B hB using hex
  have hPB : ∀ᶠ n in atTop, Props n (B n) ∧ (0 ≤ ε n ∧ ε n ≤ Cε * Lf d Kd n ^ (-1 - η')) ∧ 1 ≤ Λ n := by
    filter_upwards [hgood, hεr, hΛ1] with n h h' h''
    exact ⟨hB n h, h', h''⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hPB
  have hc₀ : 0 < c' * cb / 2 := by have := hF.cb_pos; positivity
  set cm : ℝ := c * (Lχ / (4 * Real.pi)) ^ d with hcm
  have hcm0 : 0 < cm := by positivity
  set CN : ℝ := (4 * R + 2) ^ (q + r) with hCN
  have hCN1 : 1 ≤ CN := one_le_pow₀ (by linarith)
  have hm : ∀ n, n₀ ≤ n → cm * (Kd n : ℝ) * Λ n ^ (-((κ₁ + 2) * d)) ≤ 2 * ((B n).K.card : ℝ) := by
    intro n hn
    obtain ⟨⟨-, -, -, -, -, -, h7⟩, -, h1⟩ := hn₀ n hn
    have hKe : Real.exp (d * Λ n) = (Kd n : ℝ) := by
      simp only [hΛ, Lf]; rw [mul_div_cancel₀ _ hd0.ne', Real.exp_log (by exact_mod_cast hK1 n)]
    have h := KF_div_sF_pow_ge (κ₁ := κ₁) hLχ h1 hKe
    calc cm * (Kd n : ℝ) * Λ n ^ (-((κ₁ + 2) * d))
        = c * ((Lχ / (4 * Real.pi)) ^ d * (Kd n : ℝ) * Λ n ^ (-((κ₁ + 2) * d))) := by rw [hcm]; ring
      _ ≤ c * (KF κ₁ (Λ n) ^ d / sF Lχ (Λ n) ^ d) := mul_le_mul_of_nonneg_left h hc.le
      _ = c * KF κ₁ (Λ n) ^ d / sF Lχ (Λ n) ^ d := by ring
      _ ≤ _ := h7
  obtain ⟨hb1, hb2, hb3⟩ := cor_far_budget_b (L := fun k => Λ (k + n₀)) (n := fun k => (Kd (k + n₀) : ℝ))
    (m := fun k => 2 * ((B (k + n₀)).K.card : ℝ)) (δ := fun k => (B (k + n₀)).δ)
    (δ' := fun k => (B (k + n₀)).δ') (εb := fun k => (B (k + n₀)).ε + (B (k + n₀)).ε')
    (N := fun k => CN * Λ (k + n₀) ^ (κ₃ * ((q + r : ℕ) : ℝ))) ((tendsto_add_atTop_iff_nat n₀).2 hΛt) hd
    (κ₁ := κ₁) (κ₃ := κ₃) (η := 2 * η') (cm := cm) (C' := C'') (Cδ := 3 * C₄) (Cε := Cε ^ 2) (CN := CN)
    (cA := cA) (CA := CA) (c₀ := c' * cb / 2) hcm0 (le_trans (by norm_num) (le_max_right _ _)) (by positivity)
    (sq_nonneg _) hCN1 cA_pos (by norm_num [CA]) hc₀ (by linarith) hκ₁ (by rw [hκ₃]; linarith)
    (fun k => by
      simp only [hΛ, Lf]; rw [mul_div_cancel₀ _ hd0.ne', Real.exp_log (by exact_mod_cast hK1 (k + n₀))])
    (fun k => hm (k + n₀) (Nat.le_add_left _ _))
    (fun k => (hn₀ (k + n₀) (Nat.le_add_left _ _)).1.2.1)
    (fun k => (hn₀ (k + n₀) (Nat.le_add_left _ _)).1.2.2.1)
    (fun k => by
      obtain ⟨⟨-, -, -, h4, h5, -, -⟩, ⟨hε0, hε1⟩, h1⟩ := hn₀ (k + n₀) (Nat.le_add_left _ _)
      rw [h4, h5, add_zero]
      have hΛ0 : 0 < Λ (k + n₀) := by linarith
      have e : (Lf d Kd (k + n₀) ^ (-1 - η')) ^ 2 = Λ (k + n₀) ^ (-2 - 2 * η') := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]; congr 1; push_cast; ring
      calc ε (k + n₀) ^ 2 ≤ (Cε * Lf d Kd (k + n₀) ^ (-1 - η')) ^ 2 := pow_le_pow_left₀ hε0 hε1 2
        _ = Cε ^ 2 * Λ (k + n₀) ^ (-2 - 2 * η') := by rw [mul_pow, e])
    (fun k => rfl)
  have hkap : ∀ n, n₀ ≤ n → (B n).kap = cA * (c' * cb / 2) * (2 * ((B n).K.card : ℝ)) / Λ n ^ 2 := by
    intro n hn
    obtain ⟨⟨hL', -⟩, -⟩ := hn₀ n hn
    rw [FarBlockData.kap, hL']
  have hkapt : Tendsto (fun n => (B n).kap) atTop atTop := by
    refine (tendsto_add_atTop_iff_nat n₀).1 (hb2.congr fun k => ?_)
    rw [hkap (k + n₀) (Nat.le_add_left _ _)]
  refine ⟨c' * cb / 2, B, ?_, hkapt, ?_, ?_⟩
  · -- the budget
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hb1
    refine eventually_atTop.2 ⟨k₁ + n₀, fun n hn => ?_⟩
    have h := hk₁ (n - n₀) (by omega)
    rw [Nat.sub_add_cancel (by omega : n₀ ≤ n)] at h
    unfold FarBlockData.budget
    rw [hkap n (by omega)]
    exact h
  · -- `log 𝒩ₙ = o(κₙ)`
    have hpos := hkapt.eventually_gt_atTop 0
    have hN3 : Tendsto (fun n => Real.log (CN * Λ n ^ (κ₃ * ((q + r : ℕ) : ℝ))) / (B n).kap) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat n₀).1 (hb3.congr fun k => ?_)
      rw [hkap (k + n₀) (Nat.le_add_left _ _)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN3 ?_ ?_
    · filter_upwards [hpos] with n hn
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (B n).hs.card_pos)) hn.le
    · filter_upwards [hpos, eventually_ge_atTop n₀] with n hn hn'
      obtain ⟨⟨-, -, -, -, -, h6, -⟩, -, h1⟩ := hn₀ n hn'
      have hΛ0 : 0 < Λ n := by linarith
      refine div_le_div_of_nonneg_right ?_ hn.le
      have hc1 : (0 : ℝ) < (B n).s.card := by exact_mod_cast (B n).hs.card_pos
      refine Real.log_le_log hc1 (h6.trans ?_)
      have hp1 : 1 ≤ Λ n ^ κ₃ := Real.one_le_rpow h1 hκ₃0.le
      have e1 : 4 * R / Λ n ^ (-κ₃) = 4 * R * Λ n ^ κ₃ := by
        rw [Real.rpow_neg hΛ0.le, div_inv_eq_mul]
      have e2 : CN * Λ n ^ (κ₃ * ((q + r : ℕ) : ℝ)) = ((4 * R + 2) * Λ n ^ κ₃) ^ (q + r) := by
        rw [hCN, mul_pow, Real.rpow_mul hΛ0.le, Real.rpow_natCast]
      rw [e1, e2]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  · -- `κₙ ≥ cn(log n)^{-C}`
    refine ⟨cA * (c' * cb / 2) * cm * (d : ℝ) ^ ((κ₁ + 2) * d + 2), (κ₁ + 2) * d + 2,
      by have := cA_pos; positivity, ?_⟩
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨-, -, h1⟩ := hn₀ n hn
    have hΛ0 : 0 < Λ n := by linarith
    rw [hkap n hn]
    have hlog0 : 0 ≤ Real.log (Kd n) := Real.log_nonneg (by exact_mod_cast hK1 n)
    have eΛ : Λ n ^ (-((κ₁ + 2) * d + 2)) = Real.log (Kd n) ^ (-((κ₁ + 2) * d + 2)) *
        (d : ℝ) ^ ((κ₁ + 2) * d + 2) := by
      simp only [hΛ, Lf]
      rw [Real.div_rpow hlog0 hd0.le, Real.rpow_neg hd0.le, div_inv_eq_mul]
    have e2 : Λ n ^ (-((κ₁ + 2) * d)) / Λ n ^ 2 = Λ n ^ (-((κ₁ + 2) * d + 2)) := by
      rw [show -((κ₁ + 2) * d + 2) = -((κ₁ + 2) * d) - 2 by ring, Real.rpow_sub hΛ0, Real.rpow_two]
    have h := hm n hn
    have hcA := cA_pos
    have key : cm * (Kd n : ℝ) * Λ n ^ (-((κ₁ + 2) * d)) / Λ n ^ 2 =
        cm * (Kd n : ℝ) * (Real.log (Kd n) ^ (-((κ₁ + 2) * d + 2)) * (d : ℝ) ^ ((κ₁ + 2) * d + 2)) := by
      rw [mul_div_assoc, e2, eΛ]
    calc cA * (c' * cb / 2) * cm * (d : ℝ) ^ ((κ₁ + 2) * d + 2) * (Kd n : ℝ) *
          Real.log (Kd n) ^ (-((κ₁ + 2) * d + 2))
        = cA * (c' * cb / 2) * (cm * (Kd n : ℝ) * Λ n ^ (-((κ₁ + 2) * d)) / Λ n ^ 2) := by rw [key]; ring
      _ ≤ cA * (c' * cb / 2) * (2 * ((B n).K.card : ℝ) / Λ n ^ 2) := by gcongr
      _ = cA * (c' * cb / 2) * (2 * ((B n).K.card : ℝ)) / Λ n ^ 2 := by ring


end NlBetaFamily

end MLEJets.NlBeta
