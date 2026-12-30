import MLEJets.Bridge.P2CNuisJointHK_52j

/-!
# (KEquiH): the deterministic equicontinuity of `𝒦ₙ` over a compact convex nuisance set

* `R52j.hs2_sub_le_of_deriv_52j` (generic): for a symmetric matrix path with symmetric entrywise derivative,
  `‖F(1) − F(0)‖²_HS ≤ sup_{[0,1]}‖F'‖²_HS` (mean value theorem for `s ↦ tr(X F(s))`, Cauchy–Schwarz);
* **`affEf_hs2_lip_52j`** (`d ≤ 3`): `‖Eₙ(u,η) − Eₙ(u',η')‖²_HS ≤ C dist((u,η),(u',η'))²` on `{‖u‖ ≤ T} × H`
  (mean value along the segment, `H` convex, with the derivative bounds `affModelK_hderU_near4H_52j`,
  `affModelK_hderEta_core_52j`);
* **`affModelK_KEqui_52j`**: (KEquiH), `|𝒦ₙ(w) − 𝒦ₙ(w')| ≤ C dist(w,w')` uniformly on `{‖u‖ ≤ T} × H`
  (`abs_klPart_sub_le`);
* **`affFamilyK_nlbeta_c_jointH_Far_52j`**, **`affFamilyK_nlbeta_c_jointH_Far_eta_52j`**: joint ML over `Θr × H`,
  `H` compact convex, `d ≤ 3`, with (FarH) as the only named input.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R52j

open MeasureTheory Filter Topology Set Metric Matrix

/-- **Mean value inequality in Hilbert–Schmidt norm** for symmetric matrix paths. -/
lemma hs2_sub_le_of_deriv_52j {k : ℕ} (F F' : ℝ → Matrix (Fin k) (Fin k) ℝ) (hFs : ∀ s, (F s)ᵀ = F s)
    (hF's : ∀ s, (F' s)ᵀ = F' s)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun s => F s i j) (F' s i j) s) {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, hs2 (F' s) ≤ M) :
    hs2 (F 1 - F 0) ≤ M := by
  set X := F 1 - F 0 with hXdef
  have hX : Xᵀ = X := by rw [hXdef, Matrix.transpose_sub, hFs, hFs]
  set φ : ℝ → ℝ := fun s => (X * F s).trace with hφ
  have hφe : φ = fun s => ∑ i, ∑ j, X i j * F s j i := by
    funext s; simp [hφ, Matrix.trace, Matrix.mul_apply]
  have hφd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ ((X * F' s).trace) s := fun s hs => by
    have e : (X * F' s).trace = ∑ i, ∑ j, X i j * F' s j i := by simp [Matrix.trace, Matrix.mul_apply]
    rw [hφe, e]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hd s hs j i).const_mul (X i j)
  have hφc : ContinuousOn φ (Icc 0 1) := fun s hs => (hφd s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope φ (fun s => (X * F' s).trace) zero_lt_one hφc
    (fun s hs => hφd s (Ioo_subset_Icc_self hs))
  have hdiff : φ 1 - φ 0 = hs2 X := by
    rw [hs2_of_symm hX]
    simp only [hφ, ← Matrix.trace_sub, ← Matrix.mul_sub, hXdef]
  rw [hdiff, sub_zero, div_one] at hcs
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hCS := abs_trace_mul_le_hs2 hX (hF's c)
  rw [hcs] at hCS
  have hX0 := hs2_nonneg X
  have hM0 : 0 ≤ M := (hs2_nonneg _).trans (hM c hcI)
  have h1 : hs2 X ≤ √(hs2 X) * √M := by
    refine (le_abs_self _).trans (hCS.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM c hcI)) (Real.sqrt_nonneg _)
  have h2 : √(hs2 X) ≤ √M := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (hs2 X)) with h | h
    · rw [← h]; exact Real.sqrt_nonneg _
    · have hsq : √(hs2 X) * √(hs2 X) ≤ √(hs2 X) * √M := by
        rwa [Real.mul_self_sqrt hX0]
      exact le_of_mul_le_mul_left hsq h
  calc hs2 X = √(hs2 X) ^ 2 := (Real.sq_sqrt hX0).symm
    _ ≤ √M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = M := Real.sq_sqrt hM0

end MLEJets.Bridge.R52j

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open AsymptoticStats (dirMat MatC1On MatDerivWithin)
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 8000000 in
/-- **`‖Eₙ(w) − Eₙ(w')‖²_HS ≤ C dist(w,w')²` on `{‖u‖ ≤ T} × H`**, `H` compact convex, `d ≤ 3`. -/
theorem affEf_hs2_lip_52j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) (T : ℝ) :
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
        hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2) ≤ CL * dist z z' ^ 2 := by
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
  set B : Fin (2 + 1) → ℝ := fun _ => 2 with hB
  -- the ball lies in the near region
  have hΔ0 := affNat_natΔ_tendsto_zero a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  obtain ⟨hLpos, hΔL⟩ := affFamily_slab a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  have hball : ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T, WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ B) n := by
    set T'' := |T| + 1 with hT''
    have hT''0 : 0 < T'' := by positivity
    have hs1 : ∀ b, ∀ᶠ n in atTop, |Δ n b| * T'' < 2 := fun b =>
      ((hΔ0 b).abs.mul_const T'').eventually (gt_mem_nhds (show |(0 : ℝ)| * T'' < 2 by simp))
    have hs2' : ∀ᶠ n in atTop, |Δ n 1 * L n| * T'' < 4 :=
      (hΔL.abs.mul_const T'').eventually (gt_mem_nhds (show |(0 : ℝ)| * T'' < 4 by simp))
    filter_upwards [eventually_all.2 hs1, hs2', hLpos] with n hn1 hn2 hLn u hu
    have hu1 : ∀ a, |u a| ≤ T'' := fun a => by
      have h1 := norm_le_pi_norm u a
      have h2 : ‖u‖ ≤ T := mem_closedBall_zero_iff.1 hu
      rw [Real.norm_eq_abs] at h1
      have := le_abs_self T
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
  -- constants
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  obtain ⟨Ka, hKa⟩ := hHc.exists_bound_of_continuousOn (hDac.mono hHO)
  have hKa0 : 0 ≤ Ka := (norm_nonneg _).trans (hKa η0 hη0)
  obtain ⟨C₃, hC₃, hU⟩ := affModelK_hderU_near4H_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn B halo haB (haB η0 hη0)
  obtain ⟨Ce, hCe, hE⟩ := affModelK_hderEta_core_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s L K xd σ0sq hσ hL hD hxD hK A0
    w Cn 2 halo haB (haB η0 hη0)
  set Lp : EuclideanSpace ℝ (Fin r) →L[ℝ] P2Vec r := ContinuousLinearMap.id ℝ (P2Vec r) with hLp
  refine ⟨6 * C₃ + 2 * (Ce * Ka ^ 2), by positivity, ?_⟩
  filter_upwards [hball, hU, hE, hLt.eventually_gt_atTop (4 / Wq.h)] with n hbn hUn hEn hLn z hz z' hz'
  have hL0 : 0 < L n := lt_trans (by positivity) hLn
  have hC1 := fun i l => affSig_C1_52j a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n i l hO hDa hDac
  set v := z.1 - z'.1 with hv
  set hη := z.2 - z'.2 with hhη
  set zs : ℝ → (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin r) := fun t => (z'.1 + t • v, (z'.2 - η0) + t • hη)
    with hzs
  have hzsd : ∀ t, HasDerivAt zs (v, hη) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => z'.1 + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z'.1
    have h2 : HasDerivAt (fun t : ℝ => (z'.2 - η0) + t • hη) hη t := by
      simpa using ((hasDerivAt_id t).smul_const hη).const_add (z'.2 - η0)
    exact h1.prodMk h2
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (zs t).1 ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ∧
      Lp (zs t).2 + η0 ∈ H := fun t ht => by
    refine ⟨(convex_closedBall _ _).add_smul_sub_mem hz'.1 hz.1 ht, ?_⟩
    have e : Lp (zs t).2 + η0 = z'.2 + t • (z.2 - z'.2) := by simp [hzs, hLp]; abel
    rw [e]
    exact hHcv.add_smul_sub_mem hz'.2 hz.2 ht
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, -Wq.h < Δ n 1 * (zs t).1 1 := fun t ht => by
    have hb : |Δ n 1 * (zs t).1 1| < 4 / L n := (hbn _ (hseg t ht).1).2
    have h4 : 4 / L n < Wq.h := by
      rw [div_lt_iff₀ hL0]; rw [div_lt_iff₀ hh0] at hLn; linarith
    linarith [(abs_lt.1 hb).1]
  -- the matrix path
  set F := fun t : ℝ => whLin_52j Cv n (Cv.Sig n (zs t).1 (Lp (zs t).2 + η0)) with hF
  set D' : ℝ → Fin (K n) → Fin (K n) → ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ :=
    fun t => affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n (zs t) with hD'
  set F' := fun t : ℝ => whLin_52j Cv n (dirMat (D' t) (v, hη)) with hF'
  have hWs : ∀ X, Xᵀ = X → (whLin_52j Cv n X)ᵀ = whLin_52j Cv n X := fun X hX => by
    simp only [whLin_52j, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
  have hDs : ∀ t, (dirMat (D' t) (v, hη))ᵀ = dirMat (D' t) (v, hη) := fun t => by
    ext i l
    exact congrArg (fun T : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ => T (v, hη))
      (congrArg (fun T => ContinuousLinearMap.comp T _)
        (affSigDer_symm_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n l i _))
  have hFs : ∀ t, (F t)ᵀ = F t := fun t => hWs _ (Cv.Sig_symm n _ _)
  have hF's : ∀ t, (F' t)ᵀ = F' t := fun t => hWs _ (hDs t)
  -- the derivative of the path
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun t => F t i j) (F' t i j) t := fun t ht i j => by
    have hMD : MatDerivWithin (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin r) =>
        Cv.Sig n z.1 (Lp z.2 + η0)) (D' t) univ (zs t) := fun a b => by
      have hΦd : HasFDerivAt (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin r) => (z.1, Lp z.2 + η0))
          ((ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin r))).prod
            (Lp.comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin r))))) (zs t) :=
        (hasFDerivAt_fst).prodMk ((Lp.hasFDerivAt.comp (zs t) hasFDerivAt_snd).add_const η0)
      have hmem : ((zs t).1, Lp (zs t).2 + η0) ∈ {z : (Fin (2 + 1) → ℝ) × P2Vec r |
          -Wq.h < Δ n 1 * z.1 1 ∧ z.2 ∈ O} := ⟨hreg t ht, hHO (hseg t ht).2⟩
      exact (((hC1 a b).1 _ hmem).comp (zs t) hΦd).hasFDerivWithinAt
    have h1 := (hMD.matLin (whLin_52j Cv n)) i j
    rw [hasFDerivWithinAt_univ] at h1
    have h2 := h1.comp_hasDerivAt t (hzsd t)
    have e : (AsymptoticStats.matLin (whLin_52j Cv n) (D' t) i j) (v, hη) = F' t i j := by
      have := congrArg (fun M : Matrix (Fin (K n)) (Fin (K n)) ℝ => M i j)
        (AsymptoticStats.dirMat_matLin (whLin_52j Cv n) (D' t) (v, hη))
      simpa [AsymptoticStats.dirMat_apply] using this
    rw [e] at h2
    exact h2
  -- the bound on the derivative
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, hs2 (F' t) ≤ (6 * C₃ + 2 * (Ce * Ka ^ 2)) * dist z z' ^ 2 := fun t ht => by
    obtain ⟨hut, hηt⟩ := hseg t ht
    have hzh : -Wq.h ≤ Δ n 1 * (zs t).1 1 := (hreg t ht).le
    set ηt := Lp (zs t).2 + η0 with hηtdef
    set Au := specCov volume (C.x n) (fun ω => C.F n (WithLp.toLp 2 (zs t).1) ηt ω *
        (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a ηt + ‖ω‖ ^ 2)))) +
      (Δ n 2 * v 2 * Real.exp (Δ n 2 * (zs t).1 2 / σ0sq)) • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ) with hAu
    set tt := Da ηt (Lp hη) with htt
    set Ae := specCov volume (C.x n) (fun ω => -(Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 (zs t).1) 1) * tt /
        (a ηt + ‖ω‖ ^ 2)) * C.F n (WithLp.toLp 2 (zs t).1) ηt ω) with hAe
    have heq : dirMat (k := C.K n) (D' t) (v, hη) = Au + Ae :=
      affSigDerP_dirMat_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ Da Lp n (zs t) hzh v hη
    set Wm : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := Cv.wh n Cv.η₀ with hWm
    have hwh : Wm * C.Sig n 0 C.η0 * Wmᵀ = 1 := Cv.wh_whiten n Cv.η₀
    have hAus : Auᵀ = Au := by
      rw [hAu, Matrix.transpose_add, specCov_symm]
      simp
    have hAes : Aeᵀ = Ae := specCov_symm _ _
    have heq' : F' t = Wm * (Au + Ae) * Wmᵀ := by
      rw [← heq]; rfl
    have hF'e : hs2 (F' t) = ((C.Sig n 0 C.η0)⁻¹ * (Au + Ae) * (C.Sig n 0 C.η0)⁻¹ * (Au + Ae)).trace := by
      calc hs2 (F' t) = (F' t * F' t).trace := hs2_of_symm (hF's t)
        _ = (Wm * (Au + Ae) * Wmᵀ * (Wm * (Au + Ae) * Wmᵀ)).trace := by rw [heq']; rfl
        _ = _ := (GaussianLean.trace_whiten₂ hwh).symm
    rw [hF'e]
    refine (trace_inv_add_sq_le_52j hwh hAus hAes).trans ?_
    have hUb := hUn (WithLp.toLp 2 (zs t).1) (hbn _ hut) ηt hηt v
    have hEb := hEn (WithLp.toLp 2 (zs t).1) ((hbn _ hut).1 0) (hbn _ hut).2 ηt hηt tt
    have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 3 * dist z z' ^ 2 := by
      have hd1 : ‖v‖ ≤ dist z z' := by
        rw [hv, ← dist_eq_norm, Prod.dist_eq]
        exact le_max_left _ _
      have hva : ∀ a, v a ^ 2 ≤ dist z z' ^ 2 := fun a => by
        have h1 := (norm_le_pi_norm v a).trans hd1
        rw [Real.norm_eq_abs] at h1
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at this
      linarith [hva 0, hva 1, hva 2]
    have ht2 : tt ^ 2 ≤ Ka ^ 2 * dist z z' ^ 2 := by
      have h1 : |tt| ≤ Ka * dist z z' := by
        rw [← Real.norm_eq_abs, htt]
        have hη' : ‖hη‖ ≤ dist z z' := by
          rw [hhη, ← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
        calc ‖Da ηt (Lp hη)‖ ≤ ‖Da ηt‖ * ‖Lp hη‖ := (Da ηt).le_opNorm _
          _ ≤ Ka * dist z z' := by
              refine mul_le_mul (hKa ηt hηt) ?_ (norm_nonneg _) hKa0
              simpa [hLp] using hη'
      have := pow_le_pow_left₀ (abs_nonneg tt) h1 2
      rw [sq_abs, mul_pow] at this
      exact this
    have e1 : (C₃ * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ≤ C₃ * (3 * dist z z' ^ 2) :=
      mul_le_mul_of_nonneg_left hv2 hC₃
    have e2 : Ce * tt ^ 2 ≤ Ce * (Ka ^ 2 * dist z z' ^ 2) := mul_le_mul_of_nonneg_left ht2 hCe
    nlinarith [hUb, hEb]
  have hmv := hs2_sub_le_of_deriv_52j F F' hFs hF's hder hbd
  have hz1 : (zs 1).1 = z.1 := by simp [hzs, hv]
  have hz2 : Lp (zs 1).2 + η0 = z.2 := by simp [hzs, hLp, hhη]
  have hz1' : (zs 0).1 = z'.1 := by simp [hzs]
  have hz2' : Lp (zs 0).2 + η0 = z'.2 := by simp [hzs, hLp]
  have hF1 : F 1 = whLin_52j Cv n (Cv.Sig n z.1 z.2) := by
    show whLin_52j Cv n (Cv.Sig n (zs 1).1 (Lp (zs 1).2 + η0)) = _
    rw [hz1, hz2]
  have hF0 : F 0 = whLin_52j Cv n (Cv.Sig n z'.1 z'.2) := by
    show whLin_52j Cv n (Cv.Sig n (zs 0).1 (Lp (zs 0).2 + η0)) = _
    rw [hz1', hz2']
  have hEf : ∀ u η, Cv.Ef n u η = whLin_52j Cv n (Cv.Sig n u η) - 1 := fun u η => rfl
  have hE : Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2 = F 1 - F 0 := by
    rw [hF1, hF0, hEf, hEf]
    abel
  rw [hE]
  exact hmv

set_option maxHeartbeats 8000000 in
/-- **(KEquiH) for the (c) model, `d ≤ 3`, no named input**: the Kullback–Leibler part `𝒦ₙ` is uniformly
equicontinuous on `{‖u‖ ≤ T} × H`, `H` compact convex, `a` `C¹` near `H` (`abs_klPart_sub_le` with the Loewner
bracket and `affEf_hs2_lip_52j`). -/
theorem affModelK_KEqui_52j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    let Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∀ (T t : ℝ), 0 < t → ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H, dist z z' < δ →
        |Cv.klM n z.1 z.2 - Cv.klM n z'.1 z'.2| < t := by
  intro Cv T t ht
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  set T' := |T| with hT'
  have hT'0 : 0 ≤ T' := abs_nonneg T
  have hsubB : Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Metric.closedBall 0 T' :=
    Metric.closedBall_subset_closedBall (le_abs_self T)
  obtain ⟨CL, hCL0, hCL⟩ := affEf_hs2_lip_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
    hfill w Cn hHc hHcv hη0 hO hHO hDa hDac T'
  -- the bracket on the ball
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := Wq.pos
    linarith
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  set B : Fin (2 + 1) → ℝ := fun _ => 2 with hB
  obtain ⟨c, C', hc, hbr⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    B halo hah haB
  have hΔ0 := affNat_natΔ_tendsto_zero a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  obtain ⟨hLpos, hΔL⟩ := affFamily_slab a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  have hball : ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T', WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ B) n := by
    set T'' := |T'| + 1 with hT''
    have hT''0 : 0 < T'' := by positivity
    have hs1 : ∀ b, ∀ᶠ n in atTop, |Δ n b| * T'' < 2 := fun b =>
      ((hΔ0 b).abs.mul_const T'').eventually (gt_mem_nhds (show |(0 : ℝ)| * T'' < 2 by simp))
    have hs2' : ∀ᶠ n in atTop, |Δ n 1 * L n| * T'' < 4 :=
      (hΔL.abs.mul_const T'').eventually (gt_mem_nhds (show |(0 : ℝ)| * T'' < 4 by simp))
    filter_upwards [eventually_all.2 hs1, hs2', hLpos] with n hn1 hn2 hLn u hu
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
  -- the size of the set
  obtain ⟨R, hR⟩ := hHc.isBounded.exists_norm_le
  set Rd := max T' (R + ‖η0‖) with hRd
  have hRd0 : 0 ≤ Rd := hT'0.trans (le_max_left _ _)
  set S := CL * Rd ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set Kc := 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt CL with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨t / (Kc + 1), div_pos ht (by linarith), ?_⟩
  filter_upwards [hCL, hbr, hball] with n hCLn hbn hbn' z hz z' hz' hd
  have hzB : z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H := ⟨hsubB hz.1, hz.2⟩
  have hz'B : z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H := ⟨hsubB hz'.1, hz'.2⟩
  have h0B : ((0 : Fin (2 + 1) → ℝ), η0) ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H :=
    ⟨Metric.mem_closedBall_self hT'0, hη0⟩
  have hEf0 : Cv.Ef n 0 η0 = 0 := by
    show Cv.wh n Cv.η₀ * Cv.Sig n 0 Cv.η₀ * (Cv.wh n Cv.η₀)ᵀ - 1 = 0
    rw [Cv.wh_whiten, sub_self]
  have hdist0 : ∀ y ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H, dist y ((0 : Fin (2 + 1) → ℝ), η0) ≤ Rd :=
    fun y hy => by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [dist_zero_right]; exact (mem_closedBall_zero_iff.1 hy.1).trans (le_max_left _ _)
      · rw [dist_eq_norm]
        have h1 := norm_sub_le y.2 η0
        have h2 := hR _ hy.2
        have h3 : R + ‖η0‖ ≤ Rd := le_max_right _ _
        show ‖y.2 - η0‖ ≤ Rd
        linarith
  have hSz : ∀ y ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H, hs2 (Cv.Ef n y.1 y.2) ≤ S := fun y hy => by
    have h := hCLn y hy _ h0B
    rw [show ((0 : Fin (2 + 1) → ℝ), η0).1 = 0 from rfl, show ((0 : Fin (2 + 1) → ℝ), η0).2 = η0 from rfl,
      hEf0, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hCL0)
    exact pow_le_pow_left₀ dist_nonneg (hdist0 y hy) 2
  have hherm : ∀ y : (Fin (2 + 1) → ℝ) × P2Vec r, (Cv.Ef n y.1 y.2).IsHermitian := fun y => by
    have h := Cv.St_symm n y.1 y.2
    rw [Cv.St_eq] at h
    have : (Cv.Ef n y.1 y.2)ᵀ = Cv.Ef n y.1 y.2 := by
      have h2 := congrArg (fun X => X - 1) h
      simpa [Matrix.transpose_add] using h2
    exact this
  have heig : ∀ y ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T' ×ˢ H, ∀ i, c ≤ 1 + (hherm y).eigenvalues i :=
    fun y hy i => (GaussianLean.eigenvalues_one_add_mem_of_quad' (hherm y)
      (St_quad_bracket_52j Cv n y.1 y.2 (hbn y.1 (hbn' y.1 hy.1) y.2 hy.2)) i).1
  have hkl := abs_klPart_sub_le (hherm z') (hherm z) hc (heig z' hz'B) (heig z hzB) (hSz z' hz'B) (hSz z hzB)
  rw [← CovData.klM_eq_klPart, ← CovData.klM_eq_klPart] at hkl
  have hlip := hCLn z hzB z' hz'B
  have hsq : Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) ≤ Real.sqrt CL * dist z z' := by
    calc Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) ≤ Real.sqrt (CL * dist z z' ^ 2) :=
          Real.sqrt_le_sqrt hlip
      _ = Real.sqrt CL * dist z z' := by
          rw [Real.sqrt_mul hCL0, Real.sqrt_sq dist_nonneg]
  have hdd : dist z z' * (Kc + 1) < t := by rwa [lt_div_iff₀ (by linarith)] at hd
  calc |Cv.klM n z.1 z.2 - Cv.klM n z'.1 z'.2|
      ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt (hs2 (Cv.Ef n z.1 z.2 - Cv.Ef n z'.1 z'.2)) := hkl
    _ ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * (Real.sqrt CL * dist z z') :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Kc * dist z z' := by rw [hKc]; ring
    _ ≤ dist z z' * (Kc + 1) := by nlinarith [dist_nonneg (x := z) (y := z')]
    _ < t := hdd

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), joint ML over `Θr × H`, `H` compact convex, `d ≤ 3`, with (ChH), (LipH) (as the equicontinuity
that the paper's Step 3 uses) and (KH), (d3H) all proved**: existence of a stage-statistic joint maximiser and
efficiency of every joint maximiser under `P₀`. Only named input: (FarH) (`cor:far`(c) on `{|β−β₀| ≥ 2/L} × H`). -/
theorem affFamilyK_nlbeta_c_jointH_Far_52j (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    -- (FarH)
    P2FarBound M (P2far M 1 L 2 U H) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro M U hfar
  exact affFamilyK_nlbeta_c_jointH_FarK_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
    hfill hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hHcv hη0 hO hHO hDa hDac hfar
    (affModelK_KEqui_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hHc hHcv
      hη0 hO hHO hDa hDac)

set_option maxHeartbeats 4000000 in
/-- **`affFamilyK_nlbeta_c_jointH_Far_52j` under EVERY `P_{ϑ₀,η}`** (stage-statistic maximisers). Only named
input: (FarH). -/
theorem affFamilyK_nlbeta_c_jointH_Far_eta_52j (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    P2FarBound M (P2far M 1 L 2 U H) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh → ∀ η, M.Expand uh η := by
  intro M U hfar
  exact affFamilyK_nlbeta_c_jointH_FarK_eta_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD hx A0
    hK hfill hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hHcv hη0 hO hHO hDa hDac hfar
    (affModelK_KEqui_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hHc hHcv
      hη0 hO hHO hDa hDac)

end MLEJets.NlBetaW
