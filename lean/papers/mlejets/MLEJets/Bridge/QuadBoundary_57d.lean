import Mathlib
import MLEJets.Bridge.CorQuadBDesignINl_53k
import MLEJets.Bridge.StratInfoReindex_53i
import MLEJets.Bridge.StratDesign_53i
import MLEJets.DesignsConcrete
import MLEJets.QuadProp

/-!
# `prop:quad`(c), last sentence: the information of a boundary coordinate next to coordinates of lower order

* `p2effInfo_eq_57d`: `inf_{w_J = 1} wᵀIw = 1/(I⁻¹)_{JJ}` for `I ≻ 0`;
* `boundaryScoreAss_57d`: `gd-ass:boundary` (score part) for the family from `ass:nlnondeg` and `|ω|^{d/2}s_J → 1`;
* **`effInfo_boundary_57d`**: `I^eff_n(θ_J)/log n → κ_J = |D̄||S^{d-1}|/{2d(2π)^d}` under `ass:design`;
* **`effInfo_boundary_along_57d`**: the same for designs along any countably generated filter (design (II)).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.QuadR57d

open GaussianLean MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily MLEJets.StratInfoR53i MLEJets.QuadCoupR53e
open GaussianLean.Skeleton (P2effInfo)

section Alg

variable {q : ℕ}

/-- **`inf_{w_J = 1} wᵀIw = 1/(I⁻¹)_{JJ}`** for a positive definite `I`. -/
theorem p2effInfo_eq_57d {I : Matrix (Fin q) (Fin q) ℝ} (hI : I.PosDef) (J : Fin q) :
    P2effInfo I J = 1 / I⁻¹ J J := by
  set c := I⁻¹ J J
  have hc : 0 < c := hI.inv.diag_pos
  have hdet : IsUnit I.det := hI.det_pos.ne'.isUnit
  set u : Fin q → ℝ := fun a => I⁻¹ a J
  have hIu : I *ᵥ u = Pi.single J 1 := by
    have h1 : I * I⁻¹ = 1 := Matrix.mul_nonsing_inv I hdet
    funext a
    have := congrFun (congrFun h1 a) J
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mulVec, dotProduct, u, this, Pi.single_apply]
  have hsym : Iᵀ = I := by have := hI.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hpos : ∀ v : Fin q → ℝ, 0 ≤ v ⬝ᵥ (I *ᵥ v) := fun v => by
    simpa using hI.posSemidef.dotProduct_mulVec_nonneg v
  have huJ : u J = c := rfl
  have key : ∀ w : Fin q → ℝ, w J = 1 → 1 / c ≤ w ⬝ᵥ (I *ᵥ w) := fun w hw => by
    have h := hpos (w - c⁻¹ • u)
    have e1 : u ⬝ᵥ (I *ᵥ w) = 1 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hIu]; simp [hw]
    have e2 : w ⬝ᵥ (I *ᵥ u) = 1 := by rw [hIu]; simp [hw]
    have e3 : u ⬝ᵥ (I *ᵥ u) = c := by rw [hIu]; simp [huJ]
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, e1, e2, e3] at h
    simp only [smul_eq_mul] at h
    have : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
    rw [one_div]
    nlinarith
  haveI : Nonempty {w : Fin q → ℝ // w J = 1} := ⟨⟨Pi.single J 1, by simp⟩⟩
  refine le_antisymm ?_ (le_ciInf fun w => key w.1 w.2)
  refine (ciInf_le ⟨1 / c, by rintro _ ⟨w, rfl⟩; exact key w.1 w.2⟩
    ⟨c⁻¹ • u, by simp [huJ, hc.ne']⟩).trans (le_of_eq ?_)
  have e3 : u ⬝ᵥ (I *ᵥ u) = c := by rw [hIu]; simp [huJ]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, e3, smul_eq_mul]
  field_simp

end Alg

variable {d q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`gd-ass:boundary`, score part, from `ass:nlnondeg`** for the family's scores at the truth: `θ_J` has the order
`d/2` with `|ω|^{d/2}s_J → 1`, every other coordinate has an order `< d/2`. -/
theorem boundaryScoreAss_57d (P : P1ScoreFamily q N d) (hd : 0 < d) (J : Fin q) (hγJ : P.γ J = (d : ℝ) / 2)
    (hγa : ∀ a, a ≠ J → P.γ a < (d : ℝ) / 2) (hdiff : ∀ a, Differentiable ℝ (P.sc a)) {Cg : ℝ}
    (hgrad : ∀ a ω, ‖fderiv ℝ (P.sc a) ω‖ ≤ Cg * GaussianLean.R1.wP (P.γ a + 1) ω)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : EuclideanSpace ℝ (Fin d), R ≤ ‖ω‖ → |‖ω‖ ^ ((d : ℝ) / 2) * P.sc J ω - 1| ≤ η)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.sc a ω ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.sc a ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (∑ a, v a * P.sc a ω) ^ 2) :
    Part1Lower.BoundaryScoreAss d q J P.sc P.γ 1 := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have henv : ∀ a ω, |P.sc a ω| ≤ P.Cℓ * GaussianLean.R1.wP (P.γ a) ω := fun a ω => by
    have h := P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem a ω
    simp only [wN, abs_norm] at h
    exact h
  have hblow : ∀ a, a ≠ J → ∃ c > 0, ∀ᶠ K : ℝ in atTop, c * K ^ ((d : ℝ) / 2 - P.γ a) ≤ Part1Lower.bPaper P.sc a K :=
    fun a _ => by
      obtain ⟨cb, hcb, hev⟩ := hbl
      exact Part1Lower.IntR53k.blow_of_hbl_53k hd (hdiff a).continuous (P.γ_nonneg a)
        ⟨cb, hcb, hev.mono fun K hK => hK a⟩
  choose! cb hcb hbev using hblow
  -- `∫_{|ω|≤K}s_a² ≤ 2∫_{1≤|ω|≤K}s_a²` eventually, and `b_a(K) > 0`
  have hhalf : ∀ a, a ≠ J → ∀ᶠ K : ℝ in atTop, 0 < Part1Lower.bPaper P.sc a K ∧
      Part1Lower.bPaper P.sc a K ^ 2 ≤ 2 * ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), P.sc a ω ^ 2 :=
    fun a ha => by
      have hp : 0 < (d : ℝ) / 2 - P.γ a := by linarith [hγa a ha]
      have hcont : Continuous fun ω => P.sc a ω ^ 2 := (hdiff a).continuous.pow 2
      set A := ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) 1, P.sc a ω ^ 2
      have hlimK : Tendsto (fun K : ℝ => (cb a * K ^ ((d : ℝ) / 2 - P.γ a)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp ((tendsto_rpow_atTop hp).const_mul_atTop (hcb a ha))
      filter_upwards [hbev a ha, hlimK.eventually_ge_atTop (2 * A), eventually_ge_atTop 1] with K hK hK2 hK1
      have hKp : 0 < cb a * K ^ ((d : ℝ) / 2 - P.γ a) :=
        mul_pos (hcb a ha) (rpow_pos_of_pos (by linarith) _)
      have hb0 : 0 < Part1Lower.bPaper P.sc a K := hKp.trans_le hK
      refine ⟨hb0, ?_⟩
      have hsq : Part1Lower.bPaper P.sc a K ^ 2 = ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) K, P.sc a ω ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have hI : IntegrableOn (fun ω => P.sc a ω ^ 2) (closedBall (0 : EuclideanSpace ℝ (Fin d)) K) volume :=
        hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ closedBall 0 K :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall hK1)
      have hsplit : ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), P.sc a ω ^ 2 =
          (∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) K, P.sc a ω ^ 2) - A := by
        rw [Part1Lower.IntR53k.closedAnnulus_eq_53k, setIntegral_diff measurableSet_ball hI hsub]
      have h1 : (cb a * K ^ ((d : ℝ) / 2 - P.γ a)) ^ 2 ≤ Part1Lower.bPaper P.sc a K ^ 2 :=
        pow_le_pow_left₀ hKp.le hK 2
      rw [hsplit, ← hsq]
      linarith
  have hall : ∀ᶠ K : ℝ in atTop, ∀ a, a ≠ J → 0 < Part1Lower.bPaper P.sc a K ∧
      Part1Lower.bPaper P.sc a K ^ 2 ≤ 2 * ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), P.sc a ω ^ 2 :=
    Filter.eventually_all.2 fun a => by
      by_cases ha : a = J
      · exact Eventually.of_forall fun _ h => absurd ha h
      · exact (hhalf a ha).mono fun _ h _ => h
  refine
    { diff := hdiff
      bdd := ⟨P.Cℓ, fun a ω => (henv a ω).trans ?_⟩
      γJ := hγJ
      γa := fun a ha => ⟨P.γ_nonneg a, hγa a ha⟩
      grad := ⟨Cg, hgrad⟩
      limJ := fun η hη => ?_
      env := ⟨P.Cℓ, fun a _ ω => henv a ω⟩
      blow := ?_
      gram := ?_ }
  · exact mul_le_of_le_one_right P.Cℓ_nonneg (Part1Lower.wP_le_one (P.γ_nonneg a) ω)
  · obtain ⟨R, hR⟩ := hlim (min 1 (η / 3)) (by positivity)
    refine ⟨R, fun ω hω => ?_⟩
    have h := hR ω hω
    set t := ‖ω‖ ^ ((d : ℝ) / 2) * P.sc J ω
    have e : ‖ω‖ ^ d * P.sc J ω ^ 2 = t ^ 2 := by
      simp only [t]
      rw [mul_pow, ← rpow_natCast (‖ω‖ ^ ((d : ℝ) / 2)) 2, ← rpow_mul (norm_nonneg _), ← rpow_natCast ‖ω‖ d]
      congr 2; push_cast; ring
    rw [e, show t ^ 2 - 1 = (t - 1) * (t + 1) by ring, abs_mul]
    have h1 : |t - 1| ≤ 1 := h.trans (min_le_left _ _)
    have h2 : |t - 1| ≤ η / 3 := h.trans (min_le_right _ _)
    have h3 : |t + 1| ≤ 3 := by rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
    calc |t - 1| * |t + 1| ≤ η / 3 * 3 := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
      _ = η := by ring
  · -- a common constant
    set cm := (∏ a, min 1 (if a = J then 1 else cb a))
    have hf0 : ∀ a, 0 < min 1 (if a = J then 1 else cb a) := fun a => by
      by_cases ha : a = J
      · simp [ha]
      · simp only [ha, if_false]; exact lt_min one_pos (hcb a ha)
    refine ⟨cm, Finset.prod_pos fun a _ => hf0 a, ?_⟩
    have hev : ∀ᶠ K : ℝ in atTop, ∀ a, a ≠ J → cb a * K ^ ((d : ℝ) / 2 - P.γ a) ≤ Part1Lower.bPaper P.sc a K :=
      Filter.eventually_all.2 fun a => by
        by_cases ha : a = J
        · exact Eventually.of_forall fun _ h => absurd ha h
        · exact (hbev a ha).mono fun _ h _ => h
    filter_upwards [hev, eventually_ge_atTop 0] with K hK hK0 a ha
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hK0 _)) (hK a ha)
    have h1 : cm ≤ min 1 (if a = J then 1 else cb a) := by
      simp only [cm]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      exact mul_le_of_le_one_right (hf0 a).le (Finset.prod_le_one₀ (fun i _ => (hf0 i).le) fun i _ => min_le_left _ _)
    exact h1.trans ((min_le_right _ _).trans (by simp [ha]))
  · obtain ⟨lam, hlam, hgev⟩ := hgr
    refine ⟨lam / 2, by positivity, ?_⟩
    filter_upwards [hgev, hall] with K hK hKa x
    set v : Fin q → ℝ := fun a => if h : a ≠ J then x ⟨a, h⟩ / Part1Lower.bPaper P.sc a K else 0
    have hsub : ∀ g : Fin q → ℝ, (g J = 0) → ∑ a, g a = ∑ i : {i : Fin q // i ≠ J}, g i.1 := fun g hg => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J), hg, zero_add]
      exact Finset.sum_subtype _ (fun a => by simp) g
    have hvJ : v J = 0 := by simp [v]
    have hvi : ∀ i : {i : Fin q // i ≠ J}, v i.1 = x i / Part1Lower.bPaper P.sc i.1 K := fun i => by
      simp only [v, dite_eq_left i.2]
    have h1 := hK v
    have e2 : ∀ ω, ∑ a, v a * P.sc a ω = ∑ i : {i : Fin q // i ≠ J}, x i * (P.sc i.1 ω / Part1Lower.bPaper P.sc i.1 K) :=
      fun ω => by
        rw [hsub _ (by rw [hvJ, zero_mul])]
        exact Finset.sum_congr rfl fun i _ => by rw [hvi]; ring
    simp_rw [e2] at h1
    refine le_trans ?_ h1
    rw [hsub _ (by rw [hvJ]; ring), dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hb0, hb2⟩ := hKa i.1 i.2
    rw [hvi, div_pow]
    set Q := ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), P.sc i.1 ω ^ 2
    have h3 : 1 / 2 ≤ Q / Part1Lower.bPaper P.sc i.1 K ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hlam.le (sq_nonneg (x i)))
    calc lam / 2 * (x i * x i) = lam * x i ^ 2 * (1 / 2) := by ring
      _ ≤ _ := h4
      _ = _ := by ring

/-- `κ_J = |D̄||S^{d-1}|/{2d(2π)^d}`, `|S^{d-1}| = d|B₁|`. -/
noncomputable def kappaJ_57d (D : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (volume (closure D)).toReal * (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)) / (2 * d * (2 * π) ^ d)

lemma kappa_form_57d (hd : 0 < d) (D : Set (EuclideanSpace ℝ (Fin d))) :
    (volume (closure D)).toReal / (2 * (2 * π) ^ d) * (1 * Part1Lower.Vd d) / d = kappaJ_57d D := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Part1Lower.Vd_eq_sphere, kappaJ_57d]
  generalize (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) = v
  generalize (volume (closure D)).toReal = w
  field_simp

/-- The information of the family's record with the derivative frozen in the nuisance is `P.Iθ`. -/
lemma info_frozen_57d (P : P1ScoreFamily q N d) {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    ((P.cov (fun n => n) x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
      (fun n u _ ω => P.DrE one n u P.η0 ω)).info n P.η0 = P.Iθ (fun n => n) x hx n := by
  simp only [P1ScoreFamily.Iθ, P1CovData.toCovData, CovData.info, P1CovData.Sig, P1CovData.dSigE, P1ScoreFamily.cov]

set_option maxHeartbeats 4000000 in
/-- **`I^eff_n(θ_J) = κ_J log n{1+o(1)}`** for the family, designs of `n` distinct points of `D` with `ass:design`. -/
theorem effInfo_boundary_57d (P : P1ScoreFamily q N d) (hd : 0 < d) (J : Fin q)
    (hB : Part1Lower.BoundaryScoreAss d q J P.sc P.γ 1)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n j, x n j ∈ D)
    (hdes : Part1Lower.AssDesign D x) :
    Tendsto (fun n : ℕ => P2effInfo (P.Iθ (fun n => n) x hx n) J / Real.log n) atTop (𝓝 (kappaJ_57d D)) := by
  set C := P.cov (fun n => n) x one
  have hpos : ∀ n u η ω, 0 < C.F n u η ω := fun _ _ _ _ => Real.exp_pos _
  have hE : Part1Lower.AssEllipP d C.f0 (P.s / 2) :=
    ⟨by linarith [P.s_gt], fun ω => by simp only [C, cov, P.even], hfd.continuous,
      ⟨P.c0, P.C0, P.c0_pos, fun ω => ⟨by rw [show 2 * (P.s / 2) = P.s by ring]; exact P.lo ω,
        by rw [show 2 * (P.s / 2) = P.s by ring]; exact P.hi ω⟩⟩⟩
  have hDen := Part1Lower.boundaryDensityAss_of_paper hE hfd hlog
  set DrE' : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ) := fun n u _ ω => P.DrE one n u C.η0 ω
  have hDsη : ∀ n (η : N) b ω, DrE' n 0 η ω (Pi.single b 1) = P.sc b ω := fun n _ b ω => P.DrE_one_truth n b ω
  have hdrm : ∀ n η b, Measurable fun ω => DrE' n 0 η ω (Pi.single b 1) := fun n η b => by
    have e : (fun ω => DrE' n 0 η ω (Pi.single b 1)) = P.sc b := funext fun ω => hDsη n η b ω
    rw [e]; exact (hB.diff b).continuous.measurable
  have hdri : ∀ n η b, Integrable fun ω => DrE' n 0 η ω (Pi.single b 1) * C.f0 ω := fun n η b => by
    have e : (fun ω => DrE' n 0 η ω (Pi.single b 1) * C.f0 ω) =
        fun ω => P.sc b ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := funext fun ω => by rw [hDsη n η b ω]; rfl
    rw [e]; exact P.integrable_sc_mul b
  have h := (Part1Lower.designs_ii_boundary_concrete hd J hB one_pos (fun b ω => P.sc_even b ω) C hDen hE.even hx hpos
    hdrm hdri (fun n b ω => hDsη n C.η0 b ω) hD hfr hvol (fun n => rfl) hxD hdes).2
  have hk := kappa_form_57d hd D
  rw [hk] at h
  exact h.congr fun n => congrArg (fun M => P2effInfo M J / Real.log n) (info_frozen_57d P hx n)

/-- **The same along any countably generated filter** (designs `y i` of `n i → ∞` distinct points of `D` with fill
distance `≤ (n i)^{-1/d+o(1)}` on every compact of `D°`). -/
theorem effInfo_boundary_along_57d (P : P1ScoreFamily q N d) (hd : 0 < d) (J : Fin q)
    (hB : Part1Lower.BoundaryScoreAss d q J P.sc P.γ 1)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℕ} (hn : Tendsto n l atTop)
    {y : ∀ i, Fin (n i) → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, Function.Injective (y i)) (hyD : ∀ i j, y i j ∈ D)
    (hfill : AssDesignAlong_53i l D n y) :
    Tendsto (fun i => P2effInfo (designInfo_53i P (y i) (hy i)) J / Real.log (n i)) l (𝓝 (kappaJ_57d D)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hn.comp hns)
  have hu' : Tendsto (ns ∘ φ) atTop l := hns.comp hφ.tendsto_atTop
  obtain ⟨x, hx, hxD, hdes, hxy⟩ := exists_full_design_53i hd hD hfr hvol hy hyD hfill hu' hmono
  have h := effInfo_boundary_57d P hd J hB hfd hlog hD hfr hvol hx hxD hdes
  refine ⟨φ, (h.comp hmono.tendsto_atTop).congr fun k => ?_⟩
  have e := hxy k
  simp only [Function.comp_apply] at e
  simp only [Function.comp_apply, Iθ_eq_designInfo_53i]
  rw [designInfo_congr_53i P e (hx _) (hy (ns (φ k)))]

end MLEJets.QuadR57d
