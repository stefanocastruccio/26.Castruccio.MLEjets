import MLEJets.Bridge.LkFieldHyps_56e
import MLEJets.DeriveSupReg

/-!
# (d1), (d3) and the equicontinuity of `η ↦ Lₙ(η)` for the field

From `LkLocal_56e` and `LkGlobal_56e`:
* `LkGlobal_56e.equicont`: `η ↦ Lₙ(0,η)` is asymptotically equicontinuous in `P₀`-probability on `H` (the part of
  `thm:lk-main`(d3) used by `thm:lk-field`(iv)); `H` may have empty interior (affine parametrization of its hull);
* `LkGlobal_56e.klM_lower`: Step 1 of (d);
* `LkGlobal_56e.d13`: (d3) (expansion on compacts) and (d1).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK GaussianLean.L2Compression MLEJets.DeriveSup Set
open AsymptoticStats (ConvP BddP AsymEquicontInProb MatC1On dirMat UnifQuadApproxOn)
open scoped ENNReal InnerProductSpace

/-! ### The representation in a new nuisance parameter -/

section Comp

variable {q : ℕ} {N P : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- `R` with `r_{u,ψ(p)}` in place of `r_{u,η}`. -/
def compRep_56e (ψ : P → N) (p₀ : P) (h : ψ p₀ = R.η₀) : L2Rep q P m X where
  ν := R.ν
  φ := R.φ
  ortho := R.ortho
  η₀ := p₀
  r n u p := R.r n u (ψ p)
  r_zero n x := by rw [h]; exact R.r_zero n x
  Dr n u p := R.Dr n u (ψ p)
  D2r n a u p := R.D2r n a u (ψ p)
  M := R.M
  ρ := R.ρ

variable {R}

lemma hN1on_comp_56e {w : ℝ → ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (L : P →L[ℝ] N) (η₀ : N)
    (h : L 0 + η₀ = R.η₀) (hN : R.HN1on w 𝒰 H) :
    (compRep_56e R (fun p => L p + η₀) 0 h).HN1on w 𝒰 {p | L p + η₀ ∈ H} := by
  obtain ⟨Cn, hev⟩ := hN
  refine ⟨Cn * ‖L‖, hev.mono fun n hn u hu x => ?_⟩
  obtain ⟨T, hT⟩ := hn u hu x
  refine ⟨fun p => (T (L p + η₀)).comp L, fun p hp => ⟨?_, ?_⟩⟩
  · have hg : HasFDerivWithinAt (fun p => L p + η₀) L {p | L p + η₀ ∈ H} p :=
      (L.hasFDerivAt.add_const η₀).hasFDerivWithinAt
    exact (hT _ hp).1.comp p hg fun p hp => hp
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right (hT _ hp).2 (norm_nonneg L)
    calc _ ≤ _ := this
      _ = _ := by show _ = Cn * ‖L‖ * w (R.ρ n x); ring

lemma hC1on_comp_56e {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (L : P →L[ℝ] N) (η₀ : N)
    (h : L 0 + η₀ = R.η₀) (hC : R.HC1on 𝒰 H) :
    (compRep_56e R (fun p => L p + η₀) 0 h).HC1on 𝒰 {p | L p + η₀ ∈ H} := by
  refine hC.mono fun n hn => ?_
  obtain ⟨Dj, B, h1, h2, h3, h4⟩ := hn
  set G : (Fin q → ℝ) × P →L[ℝ] (Fin q → ℝ) × N :=
    (ContinuousLinearMap.fst ℝ (Fin q → ℝ) P).prod (L.comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) P))
  set g : (Fin q → ℝ) × P → (Fin q → ℝ) × N := fun x => (x.1, L x.2 + η₀) with hgdef
  have hg : ∀ x, HasFDerivAt g G x := hasFDerivAt_affProd L η₀
  have hgc : Continuous g := continuous_fst.prodMk ((L.continuous.comp continuous_snd).add continuous_const)
  have hm : MapsTo g (𝒰 n ×ˢ {p | L p + η₀ ∈ H}) (𝒰 n ×ˢ H) := fun w hw => ⟨hw.1, hw.2⟩
  refine ⟨fun w x => (Dj (g w) x).comp G, |B| * ‖G‖, fun x w hw => ?_, fun x => ?_, fun w hw => ?_, fun x w hw => ?_⟩
  · exact (h1 x _ (hm hw)).comp w (hg w).hasFDerivWithinAt hm
  · exact ((ContinuousLinearMap.compL ℝ ((Fin q → ℝ) × P) ((Fin q → ℝ) × N) ℝ).flip G).continuous.comp_continuousOn
      ((h2 x).comp hgc.continuousOn hm)
  · exact ((ContinuousLinearMap.compL ℝ ((Fin q → ℝ) × P) ((Fin q → ℝ) × N) ℝ).flip
      G).continuous.comp_aestronglyMeasurable (h3 _ (hm hw))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((h4 x _ (hm hw)).trans (le_abs_self _)) (norm_nonneg _))

end Comp

variable {q r : ℕ} {X : Type*} [MeasurableSpace X] {D : P3CovData q r} {R : L2Rep q (P3Vec r) D.N X}
  {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} {𝒰 U : ℕ → Set (P3Vec q)} {H H₁ : Set (P3Vec r)}

/-- **Asymptotic equicontinuity of `η ↦ Lₙ(0,η)` on `H`** under `P₀`, on any sample space carrying the data. -/
theorem LkGlobal_56e.equicont (h : LkLocal_56e D R V) (hG : LkGlobal_56e D R 𝒰 U H H₁) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (y : ∀ n, Ω → Fin (D.N n) → ℝ) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = D.law n 0 D.η0) :
    AsymEquicontInProb (Ω := fun _ => Ω) (fun _ => μ) (fun n η ω => dataL_56e D n 0 η (y n ω)) H := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := hG.F1
  obtain ⟨w, C₀, d', Lη, h5, hw, hreg, hbdd, hN1, hE, hC1, hmix, hder⟩ := hG.symb
  set C := D.covData with hC
  obtain ⟨k, L, hL⟩ := exists_affParam hG.H_convex hG.H_compact hG.η0_mem
  set ψ : EuclideanSpace ℝ (Fin k) → P3Vec r := fun p => L p + D.η0 with hψdef
  have hψ0 : ψ 0 = D.η0 := by simp [hψdef]
  have hR0 : L 0 + D.η0 = R.η₀ := by rw [h.base]; exact hψ0
  set H' : Set (EuclideanSpace ℝ (Fin k)) := {p | L p + D.η0 ∈ H}
  set R' := compRep_56e R (fun p => L p + D.η0) 0 hR0
  set C' := C.comp ψ 0
  have hW' : R'.WhitensCov C'.Sig V := by
    intro n
    refine ⟨(h.whitens n).1, ?_, fun u p => (h.whitens n).2.2 u (ψ p)⟩
    have h2 := (h.whitens n).2.1
    show V n * (V n)ᵀ = C.Sig n 0 (ψ 0)
    rw [h2, hψ0, h.base]
  have h0H' : (0 : EuclideanSpace ℝ (Fin k)) ∈ H' := by show ψ 0 ∈ H; rw [hψ0]; exact hG.η0_mem
  obtain ⟨Nη', kη', Cg, Ck, hC1', hbd⟩ := etaC1_l2 (C := C') (R := R') (V := V) hW' rfl (𝒰 := preQ_56e 𝒰) (H := H')
    ((ball_toLp_preimage hG.calU_ball 1).mono fun n hn => hn (Metric.mem_closedBall_self zero_le_one))
    hL.compact hL.convex hL.interior_nonempty h0H' hc₁ (C₁ := C₁)
    (hF1.mono fun n hn u hu p hp => hn u hu (ψ p) hp) (C₀ := C₀) (d' := d') h5 hw hreg
    (hbdd.mono fun n hn u hu p hp => hn u hu (ψ p) hp) (hN1on_comp_56e L D.η0 hR0 hN1)
    (hC1on_comp_56e L D.η0 hR0 hC1)
  set s : ℝ := (k : ℝ) + 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set bE := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis with hbE
  have hb1 : ∀ i, ‖bE i‖ = 1 := fun i => by simp [hbE]
  set Cm : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * |Cg|)) ^ s + ENNReal.ofReal |Ck| ^ s with hCm
  have hCm : Cm ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top⟩
  have hbd' : ∀ᶠ n in atTop, ∀ η ∈ H', ∀ i,
      AsymptoticStats.chaosMom s (dirMat (Nη' n η) (bE i)) (kη' n η (bE i)) ≤ Cm := by
    filter_upwards [hbd] with n hn η hη i
    obtain ⟨h1, h2⟩ := hn η hη (bE i)
    rw [hb1, one_pow, mul_one] at h1
    rw [hb1, mul_one] at h2
    refine add_le_add (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)) hs0)
      (ENNReal.rpow_le_rpow ?_ hs0)
    · nlinarith [le_abs_self Cg]
    · rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (h2.trans (le_abs_self _))
  have hlaw' : ∀ n, μ.map (fun ω => (WithLp.toLp 2 (y n ω) : EuclideanSpace ℝ (Fin (D.N n)))) =
      multivariateGaussian 0 (C'.Sig n 0 C'.η₀) := by
    intro n
    have e : (fun ω => (WithLp.toLp 2 (y n ω) : EuclideanSpace ℝ (Fin (D.N n)))) = WithLp.toLp 2 ∘ y n := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_toLp 2 _).measurable.aemeasurable (hy n), hlaw n]
    have e2 : C'.Sig n 0 C'.η₀ = D.Sig n 0 D.η0 := by
      show D.Sig n (WithLp.toLp 2 0) (ψ 0) = _
      rw [hψ0, WithLp.toLp_zero]
    rw [e2]
    show ((multivariateGaussian 0 (D.Sig n 0 D.η0)).map WithLp.ofLp).map (WithLp.toLp 2) = _
    rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
    exact Measure.map_id
  have key := AsymptoticStats.asymEquicontInProb_whitenedQuad (P := fun _ => μ) (k := D.N)
    (y := fun n ω => WithLp.toLp 2 (y n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hy n))
    (Sg := fun n => C'.Sig n 0 C'.η₀) (B := fun n => C'.wh n C'.η₀) hlaw'
    (fun n => (C'.Sig_pd n 0 C'.η₀).posSemidef) (fun n => C'.wh_whiten n C'.η₀) volume bE hL.convex
    hL.compact hL.interior_nonempty hC1' (s := s) (by rw [hs]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    (by rw [hs, finrank_euclideanSpace_fin]; linarith) hCm hbd'
  -- back to `H`
  have hanti : ∃ K : ℝ, 0 < K ∧ ∀ p p' : EuclideanSpace ℝ (Fin k), dist p p' ≤ K * dist (ψ p) (ψ p') := by
    obtain ⟨K, hK0, hK⟩ := (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] P3Vec r).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hL.inj)
    refine ⟨K, hK0, fun p p' => ?_⟩
    have := hK.le_mul_dist p p'
    simpa [hψdef] using this
  obtain ⟨K, hK0, hK⟩ := hanti
  intro ε hε γ hγ
  obtain ⟨δ, hδ, hev⟩ := key ε hε γ hγ
  refine ⟨δ / K, by positivity, hev.mono fun n hn => le_trans (measure_mono ?_) hn⟩
  rintro ω ⟨η, hη, η', hη', hd, hle⟩
  obtain ⟨p, rfl⟩ := hL.onto η hη
  obtain ⟨p', rfl⟩ := hL.onto η' hη'
  have hval : ∀ p, dataL_56e D n 0 (L p + D.η0) (y n ω) =
      1 / 2 * (quadForm ((C'.wh n C'.η₀)ᵀ * C'.chaosMat n 0 p * C'.wh n C'.η₀) (WithLp.toLp 2 (y n ω)) -
        (C'.chaosMat n 0 p).trace) + -C'.klM n 0 p := by
    intro p
    have e1 : dataL_56e D n 0 (L p + D.η0) (y n ω) = C.logLik n 0 (ψ p) (WithLp.toLp 2 (y n ω)) :=
      (D.isCovModel_toModel (P3Atoms.triv q r D.N)).logLikY_eq n 0 (ψ p) (WithLp.toLp 2 (y n ω))
    rw [e1, ← C.comp_logLik ψ hψ0 (p₀ := 0), C'.logLik_eq_chaos_sub_kl, sub_eq_add_neg]
  refine ⟨p, hη, p', hη', ?_, ?_⟩
  · calc dist p p' ≤ K * dist (ψ p) (ψ p') := hK p p'
      _ < K * (δ / K) := mul_lt_mul_of_pos_left hd hK0
      _ = δ := by field_simp
  · beta_reduce at hle; rw [hval, hval] at hle; exact hle

lemma trace_sq_nonneg_56e {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : Sᵀ = S) : 0 ≤ (S * S).trace := by
  nth_rewrite 1 [← hS]
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- **Step 1 of (d)**: 𝒦ₙ(u,η) ≥ c|u|² - C` on `Uₙ × H`. -/
theorem LkGlobal_56e.klM_lower (h : LkLocal_56e D R V) (hG : LkGlobal_56e D R 𝒰 U H H₁) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ D.covData.klM n u.ofLp η := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := hG.F1
  obtain ⟨w, C₀, d', Lη, h5, hw, hreg, hbdd, hN1, hE, hC1, hmix, hder⟩ := hG.symb
  obtain ⟨c, CK, hc, hK⟩ := hG.K
  have h0H : R.η₀ ∈ H := h.base ▸ hG.η0_mem
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hG.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ Db + ‖R.η₀‖ := fun η hη => (norm_sub_le _ _).trans (by linarith [hDb η hη])
  have hU : ∀ᶠ n in atTop, preQ_56e U n ⊆ preQ_56e 𝒰 n :=
    hG.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  set C := D.covData with hC
  set b := max C₁ c₁
  have hb0 : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set kl := 1 / (2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2)) with hkl
  have hkl0 : 0 < kl := by positivity
  -- both divergences are at most `const · 𝒦ₙ(u,η₀)`
  have hK' : ∃ c' CK' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ preQ_56e U n, c' * ‖u‖ ^ 2 - CK' ≤ C.klM n u C.η₀ := by
    set a := min 1 (kl * (2 * c₁)) with ha
    have ha0 : 0 < a := lt_min one_pos (by positivity)
    refine ⟨a * c, |CK|, by positivity, ?_⟩
    filter_upwards [hU, hF1, hK] with n hUn hFn hKn u hu
    have hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)).eigenvalues i ∧
        1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)).eigenvalues i ≤ b := fun i =>
      ⟨(hFn u (hUn hu) _ h0H i).1, (hFn u (hUn hu) _ h0H i).2.trans (le_max_left _ _)⟩
    obtain ⟨hQ, hEf⟩ := C.Ef_eq_cj_l2 h.whitens h.base n u R.η₀
    have hηC : R.η₀ = C.η₀ := h.base
    have hlow := klPart_ge_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)) hc₁ hsp
    have e1 : C.klM n u C.η₀ = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := by
      rw [← hηC]; exact C.klM_eq_klPart_l2Mat h.whitens h.base n u R.η₀
    have hEe : C.Ef n u C.η₀ = cj (C.wh n C.η₀ * V n) (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := by
      have h2 := hEf
      rw [show C.Ef n u R.η₀ = C.Ef n u C.η₀ by rw [hηC]] at h2
      exact h2
    have hEh : (C.Ef n u C.η₀).IsHermitian := by
      have := (C.posDef_one_add_Ew n C.η₀ u).isHermitian
      have e : C.Ef n u C.η₀ = (1 + C.Ef n u C.η₀) - 1 := by abel
      rw [e]; exact this.sub isHermitian_one
    have hfw := (C.toReal_klDiv_forward_bounds n u hEh hc₁ (b := b) (by
      revert hEh; rw [hEe]; intro hEh
      exact fun i => eigen_one_add_cj hQ (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)) hEh hsp i)).2
    have htr : (C.Ef n u C.η₀ * C.Ef n u C.η₀).trace =
        (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀) * l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)).trace := by
      rw [hEe, cj_mul hQ, trace_cj hQ]
    set T := (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀) * l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)).trace
    have hT0 : 0 ≤ T := trace_sq_nonneg_56e (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n u R.η₀))
    rw [htr] at hfw
    have hlow' : kl * T ≤ C.klM n u C.η₀ := by rw [e1, hkl, one_div, inv_mul_eq_div]; exact hlow
    have hM0 : 0 ≤ C.klM n u C.η₀ := (mul_nonneg hkl0.le hT0).trans hlow'
    have hn2 := norm_le_norm_toLp u
    have hsq : c * ‖u‖ ^ 2 ≤ c * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn2 2) hc.le
    have hlawS : ∀ v : P3Vec q, ∀ e, D.law n v e = (multivariateGaussian 0 (D.Sig n v e)).map WithLp.ofLp :=
      fun _ _ => rfl
    have hmain : a * (c * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CK) ≤ C.klM n u C.η₀ := by
      rcases hKn _ hu with h1 | h1
      · have hfin : InformationTheory.klDiv (D.law n (WithLp.toLp 2 u) D.η0) (D.law n 0 D.η0) ≠ ⊤ := by
          simp only [hlawS, klDiv_map_ofLp]
          exact AsymptoticStats.klDiv_multivariateGaussian_ne_top _ _ (D.Sig_pd n _ _) (D.Sig_pd n _ _)
        have h2 := le_toReal_of_ofReal_le hfin h1
        simp only [hlawS, klDiv_map_ofLp] at h2
        have h3 := h2.trans hfw
        rcases le_total 0 (c * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CK) with hp | hp
        · calc a * (c * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CK)
              ≤ kl * (2 * c₁) * (c * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CK) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hp
            _ ≤ kl * (2 * c₁) * (1 / 2 * T / c₁) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = kl * T := by field_simp
            _ ≤ _ := hlow'
        · exact (mul_nonpos_of_nonneg_of_nonpos ha0.le hp).trans hM0
      · have h2 := le_toReal_of_ofReal_le (D.kl_law n u).1 h1
        rw [(D.kl_law n u).2] at h2
        have h2' : c * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CK ≤ C.klM n u C.η₀ := h2
        rcases le_total 0 (c * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CK) with hp | hp
        · exact (mul_le_of_le_one_left hp (min_le_left _ _)).trans h2'
        · exact (mul_nonpos_of_nonneg_of_nonpos ha0.le hp).trans hM0
    have ha1 : a ≤ 1 := min_le_left _ _
    have h5 : a * CK ≤ |CK| := (mul_le_mul_of_nonneg_left (le_abs_self CK) ha0.le).trans
      (mul_le_of_le_one_left (abs_nonneg _) ha1)
    have h6 := mul_le_mul_of_nonneg_left hsq ha0.le
    nlinarith
  obtain ⟨c', C₀', hc', hev⟩ := klM_lower_of_l2 h.whitens h.base hU hG.H_convex h0H hD hc₁ hF1 hK' h5 hw hreg hbdd hN1
  obtain ⟨K, hK0, hKu⟩ := exists_sq_norm_toLp_le q
  refine ⟨c' / K ^ 2, C₀', by positivity, hev.mono fun n hn v hv η hη => ?_⟩
  exact kl_lower_euclid (f := fun u => C.klM n u η) hc' hK0 hKu (fun u hu => hn u hu η hη) v hv

/-- **`thm:lk-main`(d3) (expansion on compacts) and (d1)**, on any sample space carrying the data, for `(û,η̂)`
maximising over `Uₙ × H₁` on events of (outer) probability tending to one; the contiguity at one `η₁ ∈ H₁` (which
(i) supplies) is an input. -/
theorem LkGlobal_56e.d13 (h : LkLocal_56e D R V) (hG : LkGlobal_56e D R 𝒰 U H H₁) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (y : ∀ n, Ω → Fin (D.N n) → ℝ) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = D.law n 0 D.η0)
    (hcontig : ∀ η ∈ H₁, P3Contig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0))
    {uh : ℕ → Ω → P3Vec q} {eh : ℕ → Ω → P3Vec r}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁,
      dataL_56e D n u η (y n ω) ≤ dataL_56e D n (uh n ω) (eh n ω) (y n ω))}) atTop (𝓝 0)) :
    (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |dataL_56e D n u η (y n ω) - dataL_56e D n 0 η (y n ω) -
        (inner ℝ u (dataZ_56e D n D.η0 (y n ω)) - P3qf (infoN_56e D n D.η0) u / 2)|}) atTop (𝓝 0)) ∧
    TendstoInMeasure μ (fun n ω => uh n ω - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (y n ω))) atTop 0 := by
  set C := D.covData with hC
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := hG.F1
  obtain ⟨w, C₀, d', Lη, h5, hw, hreg, hbdd, hN1, hE, hC1, hmix, hder⟩ := hG.symb
  obtain ⟨c, K, hc0, hev⟩ := h.eig
  have hη0 : C.η₀ ∈ H := hG.η0_mem
  have hEig : EigBdd (fun n => infoN_56e D n D.η0) := MLEJets.MeanE.eigBdd_of_euclid hc0 hev
  obtain ⟨η₁, hη₁⟩ := hG.H1_ne
  obtain ⟨r', L, H₁', Hc, s, M', cc, hH₁, hs⟩ := lkSupMatWithin_l2 (C := C) h.whitens h.base covData_isDeriv_56e
    h.localM.1 (𝒰 := preQ_56e 𝒰) (fun n => convex_toLp_preimage (hG.calU_convex n))
    (ball_toLp_preimage hG.calU_ball) hG.H_convex hG.H_compact hη0 hG.H1_sub hc₁ hF1 h.localM.2.1 h5 hw hreg hbdd hN1
    hE hC1 hmix hder
  obtain ⟨c', C₀', hc', hk⟩ := hG.klM_lower h
  have ht : TailHSBody C (preQ_56e U) H₁ := lkTailHS_l2 (𝒰 := preQ_56e 𝒰) h.whitens h.base
    (fun n => convex_toLp_preimage (hG.calU_convex n)) (ball_toLp_preimage hG.calU_ball)
    (hG.U_cubes.mono fun n hn => (cubeHull_toLp_subset_p3 (U n)).trans fun x hx => hn hx)
    hG.H_compact hG.H_convex hη0 hG.H1_sub hc₁ hF1 h.localM.2.1 h5 hw hreg hbdd hN1 hE hC1
  have hlaw' : ∀ n, μ.map (fun ω => (WithLp.toLp 2 (y n ω) : EuclideanSpace ℝ (Fin (D.N n)))) =
      multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
    intro n
    have e : (fun ω => (WithLp.toLp 2 (y n ω) : EuclideanSpace ℝ (Fin (D.N n)))) = WithLp.toLp 2 ∘ y n := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_toLp 2 _).measurable.aemeasurable (hy n), hlaw n]
    show ((multivariateGaussian 0 (D.Sig n 0 D.η0)).map WithLp.ofLp).map (WithLp.toLp 2) = _
    rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
    exact Measure.map_id
  have hy' : ∀ n, AEMeasurable (fun ω => (WithLp.toLp 2 (y n ω) : EuclideanSpace ℝ (Fin (D.N n)))) μ := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hy n)
  have hpath : ∀ n, ∀ᵐ ω ∂μ, ∀ u, ∀ η ∈ H₁, dataL_56e D n u η (y n ω) = C.logLik n u.ofLp η (WithLp.toLp 2 (y n ω)) :=
    fun n => ae_of_all _ fun ω u η _ =>
      (D.isCovModel_toModel (P3Atoms.triv q r D.N)).logLikY_eq n u.ofLp η (WithLp.toLp 2 (y n ω))
  have hZ : ∀ n, ∀ᵐ ω ∂μ, (dataZ_56e D n D.η0 (y n ω)).ofLp = C.score n C.η₀ (WithLp.toLp 2 (y n ω)) := fun n =>
    ae_of_all _ fun ω => (covData_score_56e n D.η0 (y n ω)).symm
  have hd3E := unifQuadApproxOn_of_lkSupMatCondWithin_comp C.isCovExper_toExper _ (by simp) hH₁ hs
  have hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c' * ‖u‖ ^ 2 - C₀' ≤ C.klM n u.ofLp η :=
    hk.mono fun n hn u hu η hη => hn u hu η (hG.H1_sub hη)
  have hcg : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁)) (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀)) :=
    contig_of_mapContig (hcontig η₁ hη₁)
  have hin := covPath_inputs_of_far C μ (fun n ω => WithLp.toLp 2 (y n ω)) hy' hlaw' hG.U_ball
    (Lik := fun n u η ω => dataL_56e D n u η (y n ω)) hpath (Z := fun n ω => dataZ_56e D n D.η0 (y n ω)) hZ
    (Γ := fun n => infoN_56e D n D.η0) (fun n => (covData_info_56e n D.η0).symm) hEig hmax hd3E hc' hkl
    (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁ hcg
  have hex := expand_of_covPath_of_far C μ (fun n ω => WithLp.toLp 2 (y n ω)) hy' hlaw' hG.U_ball
    (Lik := fun n u η ω => dataL_56e D n u η (y n ω)) hpath (Z := fun n ω => dataZ_56e D n D.η0 (y n ω)) hZ
    (Γ := fun n => infoN_56e D n D.η0) (fun n => (covData_info_56e n D.η0).symm) hEig hmax hd3E hc' hkl
    (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁ hcg
  refine ⟨fun T ε hε => ?_, hex⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hin.1 T ε hε) (fun _ => zero_le)
    fun n => measure_mono ?_
  rintro ω ⟨u, hu, η, hη, hle⟩
  refine ⟨u.ofLp, (show ‖u.ofLp‖ ≤ ‖u‖ from norm_le_norm_toLp u.ofLp).trans hu, η, hη, ?_⟩
  have e : AsymptoticStats.quadCrit (infoN_56e D n D.η0) (dataZ_56e D n D.η0 (y n ω)).ofLp u.ofLp =
      inner ℝ u (dataZ_56e D n D.η0 (y n ω)) - P3qf (infoN_56e D n D.η0) u / 2 := by
    rw [AsymptoticStats.quadCrit, PiLp.inner_apply, P3qf, dotProduct]
    have : ∀ i, inner ℝ (u i) (dataZ_56e D n D.η0 (y n ω) i) = u.ofLp i * (dataZ_56e D n D.η0 (y n ω)).ofLp i :=
      fun i => by simp [mul_comm]
    simp only [this]
    ring
  rw [e]; exact hle

end MLEJets.Bridge

