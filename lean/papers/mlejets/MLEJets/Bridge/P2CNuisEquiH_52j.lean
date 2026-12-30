import MLEJets.Bridge.P2CNuisJointH_52j
import MLEJets.Bridge.ChaosEquiC151o

/-!
# Towards (LipH): equicontinuity of the chaos field over a compact convex nuisance set

`supp/tool_lik.tex` l.317–320 (Step 3 of `thm:lk-main`(d)): the uniform nuisance remainder over `{‖u‖ ≤ T} × H`
follows from its pointwise convergence (`affModelK_nuisRem_pt_52c`) and an equicontinuity bound; the paper uses the
stochastic Lipschitz bound (lem:lk-sup on `∇𝒱`), the `δ`-net argument only needs asymptotic equicontinuity in
probability (51o, `covNuisRemEqui_of_chaos_kl`), which splits into the chaos field `𝒱ₙ` and the deterministic `𝒦ₙ`.

* `affChaosDer_bound_52j`: `tr(∂ᵢN)² ≤ C` on `P2near(1, L, 4, box) × H` in the affine coordinates of `H`;
* **`affModelK_chaosEqui_52j`** (`d ≤ 3`): the chaos field `𝒱ₙ` of the (c) model is asymptotically equicontinuous in
  probability on `{‖u‖ ≤ T} × H` (`chaosEqui_of_C1`, lem:lk-sup on cells).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open AsymptoticStats (dirMat MatC1On MatDerivWithin)
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 8000000 in
/-- **`tr(∂ᵢN)² ≤ C` on `P2near(1, L, 4, box) × H`**, `η = Lp + η₀`, every coordinate direction (`d ≤ 3`). -/
theorem affChaosDer_bound_52j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (B : Fin (2 + 1) → ℝ)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) {rH : ℕ}
    (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r) :
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ Cder : ℝ, ∀ᶠ n in atTop, ∀ z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH),
      WithLp.toLp 2 z.1 ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      Lp z.2 + η0 ∈ H → ∀ i,
      (dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
          (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (stdBasis (2 + 1) rH i) *
        dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
          (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (stdBasis (2 + 1) rH i)).trace ≤
        Cder := by
  intro Cv
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := Wq.pos
    linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  have hh0 : 0 < Wq.h := Wq.pos
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  obtain ⟨Ka, hKa⟩ := hHc.exists_bound_of_continuousOn (hDac.mono hHO)
  obtain ⟨c, C', hc, hbr⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    B halo hah haB
  obtain ⟨C₃, hC₃, hU⟩ := affModelK_hderU_near4H_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn B halo haB (haB η0 hη0)
  obtain ⟨Ce, hCe, hE⟩ := affModelK_hderEta_core_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s L K xd σ0sq hσ hL hD hxD hK A0
    w Cn (B 0) halo haB (haB η0 hη0)
  have hψ : (fun p => Lp p + Cv.η₀) 0 = Cv.η₀ := by simp
  set Cder := c⁻¹ ^ 4 * (2 * C₃ + 2 * (Ce * (Ka * ‖Lp‖) ^ 2)) with hCder
  refine ⟨Cder, ?_⟩
  filter_upwards [hbr, hU, hE, hLt.eventually_gt_atTop (4 / Wq.h)] with n hbn hUn hEn hLn z hz1 hz2
  have hL0 : 0 < L n := lt_trans (by positivity) hLn
  set η := Lp z.2 + η0 with hη
  have hηH : η ∈ H := hz2
  have hzh : -Wq.h ≤ Δ n 1 * z.1 1 := by
    have hb : |Δ n 1 * z.1 1| < 4 / L n := hz1.2
    have h4 : 4 / L n < Wq.h := by
      rw [div_lt_iff₀ hL0]; rw [div_lt_iff₀ hh0] at hLn; linarith
    linarith [(abs_lt.1 hb).1]
  have hgen : ∀ (v : Fin (2 + 1) → ℝ) (h : EuclideanSpace ℝ (Fin rH)), v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 →
      ‖h‖ ≤ 1 → (dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
        (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (v, h) *
        dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
        (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (v, h)).trace ≤ Cder := by
    intro v h hv hh
    have hDs : (dirMat (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h))ᵀ =
        dirMat (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) := by
      ext i l
      exact congrArg (fun T : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)) →L[ℝ] ℝ => T (v, h))
        (congrArg (fun T => ContinuousLinearMap.comp T _)
          (affSigDer_symm_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n l i _))
    set Au := specCov volume (C.x n) (fun ω => C.F n (WithLp.toLp 2 z.1) η ω *
        (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2)))) +
      (Δ n 2 * v 2 * Real.exp (Δ n 2 * z.1 2 / σ0sq)) • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ) with hAu
    set t := Da η (Lp h) with ht
    set Ae := specCov volume (C.x n) (fun ω => -(Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 z.1) 1) * t /
        (a η + ‖ω‖ ^ 2)) * C.F n (WithLp.toLp 2 z.1) η ω) with hAe
    have heq : dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) =
        Au + Ae := affSigDerP_dirMat_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ Da Lp n z hzh v h
    have hb1 := trace_dirMat_chaosDer_le_52j Cv (fun p => Lp p + Cv.η₀) hψ n
      (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z (v, h) hc (hbn z.1 hz1 η hηH) hDs
    have hb2 : (dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
        (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (v, h) *
        dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
        (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (v, h)).trace ≤
        c⁻¹ ^ 4 * ((C.Sig n 0 C.η0)⁻¹ *
          dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) *
          (C.Sig n 0 C.η0)⁻¹ *
          dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h)).trace := hb1
    rw [heq] at hb2
    refine hb2.trans ?_
    have hAus : Auᵀ = Au := by
      rw [hAu, Matrix.transpose_add, specCov_symm]
      simp
    have hAes : Aeᵀ = Ae := specCov_symm _ _
    set Wm : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := Cv.wh n Cv.η₀ with hWm
    have hwh : Wm * C.Sig n 0 C.η0 * Wmᵀ = 1 := Cv.wh_whiten n Cv.η₀
    have hsplit := trace_inv_add_sq_le_52j hwh hAus hAes
    have hUb : ((C.Sig n 0 C.η0)⁻¹ * Au * (C.Sig n 0 C.η0)⁻¹ * Au).trace ≤ C₃ :=
      (hUn (WithLp.toLp 2 z.1) hz1 η hηH v).trans (by nlinarith)
    have ht2 : t ^ 2 ≤ (Ka * ‖Lp‖) ^ 2 := by
      have h1 : |t| ≤ Ka * ‖Lp‖ := by
        rw [← Real.norm_eq_abs, ht]
        calc ‖Da η (Lp h)‖ ≤ ‖Da η‖ * ‖Lp h‖ := (Da η).le_opNorm _
          _ ≤ Ka * (‖Lp‖ * ‖h‖) := mul_le_mul (hKa η hηH) (Lp.le_opNorm h) (norm_nonneg _)
              ((norm_nonneg _).trans (hKa η hηH))
          _ ≤ Ka * (‖Lp‖ * 1) := by
              have hKa0 : 0 ≤ Ka := (norm_nonneg _).trans (hKa η hηH)
              gcongr
          _ = Ka * ‖Lp‖ := by ring
      have := pow_le_pow_left₀ (abs_nonneg t) h1 2
      rwa [sq_abs] at this
    have hEb : ((C.Sig n 0 C.η0)⁻¹ * Ae * (C.Sig n 0 C.η0)⁻¹ * Ae).trace ≤ Ce * (Ka * ‖Lp‖) ^ 2 :=
      (hEn (WithLp.toLp 2 z.1) (hz1.1 0) hz1.2 η hηH t).trans (mul_le_mul_of_nonneg_left ht2 hCe)
    have hc4 : 0 ≤ c⁻¹ ^ 4 := by positivity
    calc c⁻¹ ^ 4 * ((C.Sig n 0 C.η0)⁻¹ * (Au + Ae) * (C.Sig n 0 C.η0)⁻¹ * (Au + Ae)).trace
        ≤ c⁻¹ ^ 4 * (2 * ((C.Sig n 0 C.η0)⁻¹ * Au * (C.Sig n 0 C.η0)⁻¹ * Au).trace +
            2 * ((C.Sig n 0 C.η0)⁻¹ * Ae * (C.Sig n 0 C.η0)⁻¹ * Ae).trace) :=
          mul_le_mul_of_nonneg_left hsplit hc4
      _ ≤ Cder := by
          rw [hCder]
          refine mul_le_mul_of_nonneg_left ?_ hc4
          linarith
  intro i
  rcases i with k | k
  · rw [stdBasis_inl]
    refine hgen _ _ ?_ (by simp)
    fin_cases k <;> simp
  · rw [stdBasis_inr]
    exact hgen _ _ (by simp) (by simp)

set_option maxHeartbeats 8000000 in
/-- **Asymptotic equicontinuity in probability of the chaos field `𝒱ₙ` of the (c) model on `{‖u‖ ≤ T} × H`**,
`H` compact convex, `a` `C¹` on an open `O ⊇ H`, `d ≤ 3`, prop:nlorders designs (lem:lk-sup on cells,
`chaosEqui_of_C1`, with the `C¹` data `affChaos_matC1On_52j`, `affChaosDer_bound_52j`). -/
theorem affModelK_chaosEqui_52j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    (T t : ℝ) (ε : ℝ≥0∞) (ht : 0 < t) (hε : 0 < ε) :
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ProbabilityTheory.multivariateGaussian 0 (Cv.Sig n 0 Cv.η₀)
      {y | ∃ w ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
        ∃ w' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
          dist w w' < δ ∧ t ≤ |chaosV Cv n w.1 w.2 y - chaosV Cv n w'.1 w'.2 y|} ≤ ε := by
  intro Cv
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := Wq.pos
    linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  have hh0 : 0 < Wq.h := Wq.pos
  set B : Fin (2 + 1) → ℝ := fun _ => 2 with hB
  set 𝒰 : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
    P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ B) n} with h𝒰
  -- the balls
  have hΔ0 := affNat_natΔ_tendsto_zero a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  obtain ⟨hLpos, hΔL⟩ := affFamily_slab a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  have h𝒰b : ∀ T', ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ⊆ 𝒰 n := by
    intro T'
    set T'' := |T'| + 1 with hT''
    have hT''0 : 0 < T'' := by positivity
    have hs1 : ∀ b, ∀ᶠ n in atTop, |Δ n b| * T'' < 2 := fun b => by
      have := ((hΔ0 b).abs.mul_const T'').eventually (gt_mem_nhds (show |(0 : ℝ)| * T'' < 2 by simp))
      exact this
    have hs2 : ∀ᶠ n in atTop, |Δ n 1 * L n| * T'' < 4 :=
      (hΔL.abs.mul_const T'').eventually (gt_mem_nhds (show |(0 : ℝ)| * T'' < 4 by simp))
    filter_upwards [eventually_all.2 hs1, hs2, hLpos] with n hn1 hn2 hLn u hu
    have hu1 : ∀ a, |u a| ≤ T'' := fun a => by
      have h1 := norm_le_pi_norm u a
      have h2 : ‖u‖ ≤ T' := mem_closedBall_zero_iff.1 hu
      rw [Real.norm_eq_abs] at h1
      have := le_abs_self T'
      linarith
    have hle : ∀ a, |Δ n a * u a| ≤ |Δ n a| * T'' := fun a => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu1 a) (abs_nonneg _)
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * u a| ≤ 2
      linarith [hle a, hn1 a]
    · show |Δ n 1 * u 1| < 4 / L n
      rw [lt_div_iff₀ hLn]
      have h3 : |Δ n 1 * u 1| * L n ≤ |Δ n 1 * L n| * T'' := by
        rw [abs_mul, abs_mul, abs_of_pos hLn]
        have h5 := mul_le_mul_of_nonneg_left (hu1 1) (mul_nonneg (abs_nonneg (Δ n 1)) hLn.le)
        nlinarith [h5]
      linarith
  -- the `C¹` data
  obtain ⟨rH, Lp, hAP⟩ := exists_affParam hHcv hHc hη0
  obtain ⟨Cder, hder⟩ := affChaosDer_bound_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
    hfill w Cn B hHc hη0 hHO hDa hDac Lp
  refine chaosEqui_of_C1 (C := Cv) h𝒰b ⟨rH, Lp, fun n => chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
      (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n), Cder, hAP, ?_⟩ T t ε ht hε
  filter_upwards [hder, hLt.eventually_gt_atTop (4 / Wq.h)] with n hdn hLn Kc hKcv hKsub
  have hL0 : 0 < L n := lt_trans (by positivity) hLn
  refine ⟨affChaos_matC1On_52j a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n hO hDa hDac Lp
    (fun z hz => ?_), fun z hz i => hdn z (hKsub hz).1 (hKsub hz).2 i⟩
  obtain ⟨h1, h2⟩ := hKsub hz
  refine ⟨?_, hHO h2⟩
  have hb : |Δ n 1 * z.1 1| < 4 / L n := h1.2
  have h4 : 4 / L n < Wq.h := by
    rw [div_lt_iff₀ hL0]; rw [div_lt_iff₀ hh0] at hLn; linarith
  linarith [(abs_lt.1 hb).1]

end MLEJets.NlBetaW
