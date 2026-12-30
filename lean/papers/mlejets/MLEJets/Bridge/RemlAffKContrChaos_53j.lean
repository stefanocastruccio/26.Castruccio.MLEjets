import MLEJets.Bridge.RemlAffKContrKEqui_53j
import MLEJets.Bridge.P2CNuisEquiH_52j

/-!
# `cor:reml` clause F: equicontinuity of the contrast chaos field over a compact convex `H` (53j)

The 52j argument for the chaos field `𝒱ₙ` (lem:lk-sup on cells, `chaosEqui_of_C1`) redone for the contrast data
`AᵀΣA`:

* **`affContrChaos_matC1On_53j`**: the contrast chaos matrix is `C¹` on the cells, with derivative field
  `chaosDer_52j (AᵀDA)` (`chaosMat_matC1On_of_Sig_52j` on `contrCov`, entries of `AᵀΣA` by `AtSA_apply_53f`);
* **`affContrChaosDer_bound_53j`**: `tr(∂ᵢNᴬ)² ≤ C` on `P2near(4, box) × H` (`trace_dirMat_chaosDer_le_52j` with the
  bracket restricted to `range A`, then `trace_compress_53f` and the full-data bounds of `affChaosDer_bound_52j`);
* **`affK_contr_chaosEqui_53j`**: `CovChaosEqui` of the contrasts of `affCovK` over `H` (`d ≤ 3`).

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
/-- **The contrast chaos matrix is `C¹` on the cells** (as `affChaos_matC1On_52j`). -/
theorem affContrChaos_matC1On_53j (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) {O : Set (P2Vec r)}
    (hO : IsOpen O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ} (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η)
    (hDac : ContinuousOn Da O) {rH : ℕ} (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r)
    {Kc : Set ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH))}
    (hKc : ∀ z ∈ Kc, -Wq.h < (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * z.1 1 ∧
      Lp z.2 + η0 ∈ O)
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) :
    let C := contrCov (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) A hA
    MatC1On Kc (fun z => (C.comp (fun p => Lp p + C.η₀) 0).chaosMat n z.1 z.2)
      (chaosDer_52j C (fun p => Lp p + C.η₀) 0 n
        (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)))
      (fun _ => 0) (fun _ => 0) := by
  intro C
  have hψ : (fun p => Lp p + C.η₀) 0 = C.η₀ := by simp
  have hC1 := fun i l => affSig_C1_52j a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n i l hO hDa hDac
  set Φ : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) → (Fin (2 + 1) → ℝ) × P2Vec r :=
    fun z => (z.1, Lp z.2 + η0) with hΦ
  set Φ' := (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin rH))).prod
      (Lp.comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin rH)))) with hΦ'
  have hΦd : ∀ z, HasFDerivAt Φ Φ' z := fun z =>
    (hasFDerivAt_fst).prodMk ((Lp.hasFDerivAt.comp z hasFDerivAt_snd).add_const η0)
  have hΦc : Continuous Φ := by
    simp only [hΦ]; fun_prop
  have hmaps : ∀ z ∈ Kc, Φ z ∈ {z : (Fin (2 + 1) → ℝ) × P2Vec r |
      -Wq.h < (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * z.1 1 ∧ z.2 ∈ O} :=
    fun z hz => hKc z hz
  have hDf : ∀ z ∈ Kc, ∀ i l, HasFDerivWithinAt (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
      (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 (Lp z.2 + η0) i l)
      (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z i l) Kc z := fun z hz i l =>
    (((hC1 i l).1 (Φ z) (hmaps z hz)).comp z (hΦd z)).hasFDerivWithinAt
  have hDcf : ∀ i l, ContinuousOn (fun z => affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z i l) Kc :=
    fun i l => ((hC1 i l).2.comp hΦc.continuousOn (fun z hz => hmaps z hz)).clm_comp continuousOn_const
  have hDsf : ∀ z i l, affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z i l =
      affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z l i := fun z i l => by
    simp only [affSigDerP_52j]
    exact congrArg (fun T => ContinuousLinearMap.comp T _)
      (affSigDer_symm_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n i l _)
  refine chaosMat_matC1On_of_Sig_52j C (fun p => Lp p + C.η₀) hψ n _ (fun z hz i l => ?_) (fun i l => ?_)
    (fun z hz i l => ?_)
  · have e : (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) => C.Sig n z.1 (Lp z.2 + C.η₀) i l) =
        fun z => ∑ k', ∑ j', (A n j' i * A n k' l) *
          (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 (Lp z.2 + η0) j' k' := by
      funext z
      exact R53f.AtSA_apply_53f (A n) _ i l
    show HasFDerivWithinAt (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) => C.Sig n z.1 (Lp z.2 + C.η₀) i l)
      _ Kc z
    rw [e]
    exact HasFDerivWithinAt.fun_sum fun k' _ => HasFDerivWithinAt.fun_sum fun j' _ =>
      (hDf z hz j' k').const_mul (A n j' i * A n k' l)
  · exact continuousOn_finsetSum _ fun k' _ => continuousOn_finsetSum _ fun j' _ =>
      (hDcf j' k').const_smul (A n j' i * A n k' l)
  · simp only [R53f.contrDer_53f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [hDsf z k' j']; congr 1; ring

set_option maxHeartbeats 8000000 in
/-- **`tr(∂ᵢNᴬ)² ≤ C` on `P2near(1, L, 4, box) × H`** for the contrasts (`d ≤ 3`). -/
theorem affContrChaosDer_bound_53j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r)
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec) :
    let Cv := contrCov (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) A hA
    ∃ Cder : ℝ, ∀ᶠ n in atTop, ∀ z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH),
      WithLp.toLp 2 z.1 ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n →
      Lp z.2 + η0 ∈ H → ∀ i,
      (dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
          (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) z) (stdBasis (2 + 1) rH i) *
        dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
          (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) z) (stdBasis (2 + 1) rH i)).trace ≤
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
        (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) z) (v, h) *
        dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
        (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) z) (v, h)).trace ≤ Cder := by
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
    have hDsA : (dirMat (R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) (v, h))ᵀ =
        dirMat (R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) (v, h) := by
      rw [R53f.dirMat_contrDer_53f, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDs,
        Matrix.mul_assoc]
    have hbrA : ∀ x : Fin (k n) → ℝ, c * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) ≤ x ⬝ᵥ (Cv.Sig n z.1 (Lp z.2 + Cv.η₀) *ᵥ x) ∧
        x ⬝ᵥ (Cv.Sig n z.1 (Lp z.2 + Cv.η₀) *ᵥ x) ≤ C' * (x ⬝ᵥ (Cv.Sig n 0 Cv.η₀ *ᵥ x)) := fun x => by
      exact R53j.contr_bracket_53j _ A hA (hbn z.1 hz1 η hηH) x
    have hb1 := trace_dirMat_chaosDer_le_52j Cv (fun p => Lp p + Cv.η₀) hψ n
      (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) z (v, h) hc
      hbrA hDsA
    have hcomp : ((Cv.Sig n 0 Cv.η₀)⁻¹ * dirMat (R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) (v, h) *
        (Cv.Sig n 0 Cv.η₀)⁻¹ * dirMat (R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) (v, h)).trace ≤
        ((C.Sig n 0 C.η0)⁻¹ *
          dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) *
          (C.Sig n 0 C.η0)⁻¹ *
          dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h)).trace := by
      rw [R53f.dirMat_contrDer_53f]
      exact R53f.trace_compress_53f (R53f.sig_symm_53f (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) n 0 _)
        hDs ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).wh_whiten n _) (Cv.wh_whiten n Cv.η₀)
    have hb2 : (dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
        (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) z) (v, h) *
        dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
        (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)) z) (v, h)).trace ≤
        c⁻¹ ^ 4 * ((C.Sig n 0 C.η0)⁻¹ *
          dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) *
          (C.Sig n 0 C.η0)⁻¹ *
          dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h)).trace :=
      hb1.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))
    rw [heq] at hb2
    refine hb2.trans ?_
    have hAus : Auᵀ = Au := by
      rw [hAu, Matrix.transpose_add, specCov_symm]
      simp
    have hAes : Aeᵀ = Ae := specCov_symm _ _
    set Wm : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).wh n η0 with hWm
    have hwh : Wm * C.Sig n 0 C.η0 * Wmᵀ = 1 := (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).wh_whiten n _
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
/-- **`CovChaosEqui` of the contrasts over a compact convex `H`** (`d ≤ 3`). -/
theorem affK_contr_chaosEqui_53j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    (T t : ℝ) (ε : ℝ≥0∞) (ht : 0 < t) (hε : 0 < ε) :
    let Cv := contrCov (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) A hA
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
  obtain ⟨Cder, hder⟩ := affContrChaosDer_bound_53j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0
    hK hfill w Cn B hHc hη0 hHO hDa hDac Lp A hA
  refine chaosEqui_of_C1 (C := Cv) h𝒰b ⟨rH, Lp, fun n => chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
      (fun z => R53f.contrDer_53f (A n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z)), Cder, hAP, ?_⟩
      T t ε ht hε
  filter_upwards [hder, hLt.eventually_gt_atTop (4 / Wq.h)] with n hdn hLn Kc hKcv hKsub
  have hL0 : 0 < L n := lt_trans (by positivity) hLn
  refine ⟨affContrChaos_matC1On_53j a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n hO hDa hDac Lp
    (fun z hz => ?_) A hA, fun z hz i => hdn z (hKsub hz).1 (hKsub hz).2 i⟩
  obtain ⟨h1, h2⟩ := hKsub hz
  refine ⟨?_, hHO h2⟩
  have hb : |Δ n 1 * z.1 1| < 4 / L n := h1.2
  have h4 : 4 / L n < Wq.h := by
    rw [div_lt_iff₀ hL0]; rw [div_lt_iff₀ hh0] at hLn; linarith
  linarith [(abs_lt.1 hb).1]

end MLEJets.NlBetaW
