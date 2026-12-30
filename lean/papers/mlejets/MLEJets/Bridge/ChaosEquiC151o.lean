import MLEJets.Bridge.MorreyCell51o
import MLEJets.Bridge.ChaosC1NuisL4
import MLEJets.NlBetaQuKEqui51o

/-!
# Equicontinuity of the chaos field from `C¹` data in affine coordinates

`chaosEqui_of_C1`: if, in the affine parametrization `η = Lp + η₀` of `H`, the chaos matrix
`(u,p) ↦ Nₙ(u, Lp + η₀)` is `C¹` on every convex `K ⊆ 𝒰ₙ × H_c` with `tr(∂_{eᵢ}N)² ≤ C_g` (the output of
`L2Rep.chaosC1_nuis_L4`), the whitened chaos field `𝒱ₙ` is asymptotically equicontinuous in probability on
`{‖u‖ ≤ T} × H` (lem:lk-sup on `ρ`-cells, `measure_exists_close_le`, with `s = k + 2`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean Set
open AsymptoticStats (chaosMom dirMat MatC1On whMomConst basisConst)
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

lemma chaosMat_comp' {P : Type*} (C : CovData m q N) (ψ : P → N) {p₀ : P} (hψ : ψ p₀ = C.η₀) (n : ℕ)
    (u : Fin q → ℝ) (p : P) : (C.comp ψ p₀).chaosMat n u p = C.chaosMat n u (ψ p) := by
  simp only [CovData.chaosMat, CovData.Ef, CovData.wh, CovData.comp, hψ]

/-- **Equicontinuity of the chaos field from `C¹` data** (lem:lk-sup on `ρ`-cells). -/
theorem chaosEqui_of_C1 [FiniteDimensional ℝ N] {C : CovData m q N} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hdata : ∃ (rH : ℕ) (L : EuclideanSpace ℝ (Fin rH) →L[ℝ] N)
      (Np' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin rH) → Fin (m n) → Fin (m n) →
        ((Fin q → ℝ) × EuclideanSpace ℝ (Fin rH)) →L[ℝ] ℝ) (Cg : ℝ),
      GaussianLean.AffParam H C.η₀ L ∧ ∀ᶠ n in atTop, ∀ K : Set ((Fin q → ℝ) × EuclideanSpace ℝ (Fin rH)),
        Convex ℝ K → K ⊆ 𝒰 n ×ˢ {p | L p + C.η₀ ∈ H} →
        MatC1On K (fun w => (C.comp (fun p => L p + C.η₀) 0).chaosMat n w.1 w.2) (Np' n) (fun _ => 0) (fun _ => 0) ∧
        ∀ z ∈ K, ∀ i, (dirMat (Np' n z) (stdBasis q rH i) * dirMat (Np' n z) (stdBasis q rH i)).trace ≤ Cg)
    (T t : ℝ) (ε : ℝ≥0∞) (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, multivariateGaussian 0 (C.Sig n 0 C.η₀)
      {y | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H, ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
        dist w w' < δ ∧ t ≤ |chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y|} ≤ ε := by
  classical
  obtain ⟨rH, L, Np', Cg, hL, hev⟩ := hdata
  set E' := (Fin q → ℝ) × EuclideanSpace ℝ (Fin rH)
  set ψ : EuclideanSpace ℝ (Fin rH) → N := fun p => L p + C.η₀ with hψ
  have hψ0 : ψ 0 = C.η₀ := by simp [ψ]
  set Hc : Set (EuclideanSpace ℝ (Fin rH)) := {p | L p + C.η₀ ∈ H} with hHc
  set T' := max T 1 with hT'
  have hT'1 : 1 ≤ T' := le_max_right _ _
  set Kp : Set E' := Metric.closedBall (0 : Fin q → ℝ) T' ×ˢ Hc with hKp
  have hKc : Convex ℝ Kp := (convex_closedBall _ _).prod hL.convex
  have hKk : IsCompact Kp := (isCompact_closedBall _ _).prod hL.compact
  have hKi : (interior Kp).Nonempty := by
    obtain ⟨p0, hp0⟩ := hL.interior_nonempty
    refine ⟨((0 : Fin q → ℝ), p0), ?_⟩
    rw [hKp, interior_prod_eq]
    exact ⟨mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ (by linarith)), hp0⟩
  obtain ⟨Rh, hRh⟩ := hL.compact.isBounded.exists_norm_le
  set R0 := max T' (max Rh 0) with hR0
  have hR00 : 0 ≤ R0 := le_trans (by linarith) (le_max_left _ _)
  have hKR : ∀ x ∈ Kp, ‖x‖ ≤ R0 := fun x hx => by
    rw [Prod.norm_def]
    refine max_le ((mem_closedBall_zero_iff.1 hx.1).trans (le_max_left _ _)) ?_
    exact (hRh _ hx.2).trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨κ0, hκ0, hκ⟩ := (LinearMap.injective_iff_antilipschitz (L : EuclideanSpace ℝ (Fin rH) →ₗ[ℝ] N)).1 hL.inj
  set κ : ℝ := (κ0 : ℝ) with hκdef
  set k : ℕ := Module.finrank ℝ E'
  set s : ℝ := (k : ℝ) + 2 with hs
  have hs1 : 1 < s := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hsk : (k : ℝ) < s := by linarith
  set G := max Cg 0 with hG
  have hG0 : 0 ≤ G := le_max_right _ _
  set bE := stdBasis q rH
  set Cc := 2 ^ (s - 1) * whMomConst s *
    (1 + ENNReal.ofReal (s / (s - k)) ^ s * ENNReal.ofReal (basisConst bE) ^ s *
      (Fintype.card (Fin q ⊕ Fin rH) : ℝ≥0∞) ^ (s - 1)) with hCc
  set a := (Fintype.card (Fin q ⊕ Fin rH) : ℝ) * basisConst bE with ha
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (AsymptoticStats.basisConst_nonneg _)
  -- the bound as a function of `ρ`
  set bnd : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal (((2 * R0 + ρ) / ρ) ^ k) *
    (Cc * (ENNReal.ofReal (Real.sqrt (2 * ((a * (3 * ρ)) ^ 2 * G))) ^ s +
      (Fintype.card (Fin q ⊕ Fin rH) : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (2 * ((6 * ρ) ^ 2 * G))) ^ s) /
      ENNReal.ofReal (t / 2) ^ s) with hbnd
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ bnd ρ ≤ ε := by
    have hs0 : 0 ≤ s := by linarith
    set c1 := Real.sqrt (2 * G) * (a * 3) with hc1
    set c2 := Real.sqrt (2 * G) * 6 with hc2
    have hc10 : 0 ≤ c1 := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hc20 : 0 ≤ c2 := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    set D' := Cc * (ENNReal.ofReal c1 ^ s + (Fintype.card (Fin q ⊕ Fin rH) : ℝ≥0∞) * ENNReal.ofReal c2 ^ s) /
      ENNReal.ofReal (t / 2) ^ s with hD'
    have hCc : Cc ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ (AsymptoticStats.whMomConst_ne_top hs1.le)) ?_
      · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
      · refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩
        refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
        · exact ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top
        · exact ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top
        · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
    have hD'top : D' ≠ ⊤ := by
      refine ENNReal.div_ne_top (ENNReal.mul_ne_top hCc ?_) ?_
      · refine ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top, ?_⟩
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top)
      · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hb : ∀ ρ : ℝ, 0 < ρ → bnd ρ = ENNReal.ofReal ((2 * R0 + ρ) ^ k * ρ ^ 2) * D' := fun ρ hρ0 => by
      have e1 : Real.sqrt (2 * ((a * (3 * ρ)) ^ 2 * G)) = c1 * ρ := by
        rw [show 2 * ((a * (3 * ρ)) ^ 2 * G) = (a * 3 * ρ) ^ 2 * (2 * G) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hc1]; ring
      have e2 : Real.sqrt (2 * ((6 * ρ) ^ 2 * G)) = c2 * ρ := by
        rw [show 2 * ((6 * ρ) ^ 2 * G) = (6 * ρ) ^ 2 * (2 * G) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hc2]; ring
      have e3 : ENNReal.ofReal (((2 * R0 + ρ) / ρ) ^ k) * ENNReal.ofReal ρ ^ s =
          ENNReal.ofReal ((2 * R0 + ρ) ^ k * ρ ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hρ0.le hs0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hs, Real.rpow_add hρ0, Real.rpow_natCast, Real.rpow_two, div_pow]
        field_simp
      simp only [hbnd, e1, e2, ENNReal.ofReal_mul hc10, ENNReal.ofReal_mul hc20,
        ENNReal.mul_rpow_of_nonneg _ _ hs0]
      rw [← e3, hD']
      simp only [div_eq_mul_inv]
      ring
    have hlim : Tendsto (fun ρ : ℝ => ENNReal.ofReal ((2 * R0 + ρ) ^ k * ρ ^ 2) * D') (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ρ : ℝ => (2 * R0 + ρ) ^ k * ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ρ : ℝ => (2 * R0 + ρ) ^ k * ρ ^ 2) (𝓝 0) (𝓝 ((2 * R0 + 0) ^ k * 0 ^ 2)) :=
          ((continuous_const.add continuous_id).pow k |>.mul (continuous_id.pow 2)).tendsto 0
        rw [zero_pow two_ne_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hD'top)
      rwa [ENNReal.ofReal_zero, zero_mul] at h2
    obtain ⟨ρ, hρε, hρ0⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ0, by rw [hb ρ hρ0]; exact hρε.le⟩
  obtain ⟨ρ, hρ0, hρε⟩ := hρ
  refine ⟨ρ / max 1 κ, div_pos hρ0 (lt_of_lt_of_le one_pos (le_max_left _ _)), ?_⟩
  filter_upwards [hev, h𝒰b T'] with n hn hbT
  have hsub : Kp ⊆ 𝒰 n ×ˢ Hc := fun w hw => ⟨hbT hw.1, hw.2⟩
  obtain ⟨hreg, hGb⟩ := hn Kp hKc hsub
  have hmain := measure_exists_close_le bE (C.Sig_pd n 0 C.η₀).posSemidef (C.wh_whiten n C.η₀) hKc hKk hKi hreg
    hG0 (fun x hx i => (hGb x hx i).trans (le_max_left _ _)) hs1 hsk hR00 hKR hρ0 ht
  refine le_trans (measure_mono fun y hy => ?_) (hmain.trans hρε)
  obtain ⟨w, hw, w', hw', hd, htw⟩ := hy
  obtain ⟨p, hp⟩ := hL.onto w.2 hw.2
  obtain ⟨p', hp'⟩ := hL.onto w'.2 hw'.2
  have hT1 : Metric.closedBall (0 : Fin q → ℝ) T ⊆ Metric.closedBall (0 : Fin q → ℝ) T' :=
    Metric.closedBall_subset_closedBall (le_max_left _ _)
  have hpH : p ∈ Hc := show L p + C.η₀ ∈ H by rw [hp]; exact hw.2
  have hp'H : p' ∈ Hc := show L p' + C.η₀ ∈ H by rw [hp']; exact hw'.2
  have hm1 : max 1 κ ≥ 1 := le_max_left _ _
  have hdw : dist w w' * max 1 κ < ρ := by
    rw [lt_div_iff₀ (lt_of_lt_of_le one_pos hm1)] at hd; exact hd
  have hdu : dist w.1 w'.1 ≤ dist w w' := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hdη : dist w.2 w'.2 ≤ dist w w' := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hpp : dist p p' ≤ κ * dist w.2 w'.2 := by
    have h := hκ.le_mul_dist p p'
    have e : dist (L p) (L p') = dist w.2 w'.2 := by
      rw [dist_eq_norm, dist_eq_norm, ← hp, ← hp']
      congr 1; abel
    simpa [e] using h
  refine ⟨(w.1, p), ⟨hT1 hw.1, hpH⟩, (w'.1, p'), ⟨hT1 hw'.1, hp'H⟩, ?_, ?_⟩
  · rw [← dist_eq_norm, Prod.dist_eq]
    have hd0 := dist_nonneg (x := w) (y := w')
    refine max_le ?_ ?_
    · have : dist w w' ≤ dist w w' * max 1 κ := le_mul_of_one_le_right hd0 hm1
      linarith
    · have h1 : κ * dist w.2 w'.2 ≤ max 1 κ * dist w w' :=
        mul_le_mul (le_max_right _ _) hdη dist_nonneg (le_trans zero_le_one hm1)
      nlinarith
  · have e1 : (C.comp ψ 0).chaosMat n w.1 p = C.chaosMat n w.1 w.2 := by
      rw [chaosMat_comp' C ψ hψ0]; simp only [ψ, hp]
    have e2 : (C.comp ψ 0).chaosMat n w'.1 p' = C.chaosMat n w'.1 w'.2 := by
      rw [chaosMat_comp' C ψ hψ0]; simp only [ψ, hp']
    simp only [e1, e2]
    exact htw

end MLEJets.Bridge
