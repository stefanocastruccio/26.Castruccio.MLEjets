import MLEJets.W.NlBetaAffTailDerK
import MLEJets.Bridge.K2r.W_NlBetaAffDer4
import MLEJets.Bridge.K2r.W_NlBetaAffTailK
import MLEJets.Bridge.K2r.W_NlBetaAffTrUpK

/-! Generated (version 51m): the theorems of `W/NlBetaAffTailDerK.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **The cylinders lie in `P2near(1, L, 4, 2·box)`** eventually (the containment step of
`affCovK_trace_chaosMat_sq_le_cyl`). -/
theorem affCyl_subset_near4_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b)
    (Hc : Set (EuclideanSpace ℝ (Fin 0))) :
    ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) Hc,
      WithLp.toLp 2 z.1 ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b) n := by
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨hΔ0, hΔL⟩ := affNatΔ_small_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hsmall : ∀ b, ∀ᶠ n in atTop, |Δ n b| ≤ B b := fun b =>
    ((hΔ0 b).abs.eventually (gt_mem_nhds (by simpa using hB b))).mono fun n hn => by simpa using hn.le
  filter_upwards [eventually_all.2 hsmall, hΔL, (tendsto_L_of_K hβ0 hL hK).eventually_gt_atTop 0]
    with n hsn hΔLn hLn j z hz
  have hΔ1 : |Δ n 1| ≤ 2 / L n := by rw [le_div_iff₀ hLn]; exact hΔLn
  have h24 : 2 / L n + 2 / L n = 4 / L n := by ring
  have hb : Metric.closedBall (0 : Fin (2 + 1) → ℝ) 1 ⊆ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    intro u hu
    have hu1 : ∀ a, |u a| ≤ 1 := fun a => by
      have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hu) a
      rwa [Real.norm_eq_abs] at this
    have hle : ∀ a, |Δ n a * u a| ≤ |Δ n a| := fun a => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu1 a)
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * u a| ≤ 2 * B a
      linarith [hle a, hsn a, hB a]
    · show |Δ n 1 * u 1| < 4 / L n
      have : 0 < 2 / L n := by positivity
      linarith [hle 1]
  have hh : cubeHull {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 (P2box Δ B) n} ⊆
      {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    rintro x ⟨k, hkx, y, hy, hky⟩
    have hxy := abs_sub_le_one_of_cube hkx hky
    have hle : ∀ a, |Δ n a * x a| ≤ |Δ n a * y a| + |Δ n a| := fun a => by
      have e : Δ n a * x a = Δ n a * y a + Δ n a * (x a - y a) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hxy a)
    have hyb : ∀ a, |Δ n a * y a| ≤ B a := hy.1
    have hyn : |Δ n 1 * y 1| < 2 / L n := hy.2
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * x a| ≤ 2 * B a
      linarith [hle a, hsn a, hyb a]
    · show |Δ n 1 * x 1| < 4 / L n
      linarith [hle 1]
  have hz' := cyl_ctrOf_subset hb hh Hc j hz
  exact hz'.1

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1600000 in
/-- **`hder` for `affNp'`** (the `(c)` input of `affCovK_tailHSBody_of_der`, no named input): on the cylinders around
the lattice centres of `P2near(1, L, 2, box)`, `tr(dirMat(affNp' z)eᵢ)² ≤ C_d` eventually. The cylinders lie in
`P2near(1, L, 4, 2·box)` (`affCyl_subset_near4`), where (F1) holds (`affModelK_hypF1_near`) and
`tr(G⁻¹A_vG⁻¹A_v) ≤ C₃` for unit `v` (`affDerSig_near4`); then `affCovK_dirSandwich_sq_le`. -/
theorem affNp'_hder_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) :
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ,
      ∀ i, (dirMat (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z) (stdBasis (2 + 1) 0 i) *
        dirMat (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z) (stdBasis (2 + 1) 0 i)).trace ≤ Cd := by
  obtain ⟨c1, C1, hc1, hF⟩ := affModelK_hypF1_near a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    (calU := P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b)
    (T0 := 2 * B 0) (T2 := 2 * B 2 / σ0sq) (Eventually.of_forall fun n u hu => ⟨hu 0, by
      rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right (hu 2) hσ.le⟩)
  obtain ⟨C₃, hC₃, hDer⟩ := affDerSig_near4_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    w Cn (B := fun b => 2 * B b)
  have hcyl := affCyl_subset_near4_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB univ
  refine ⟨c1⁻¹ ^ 4 * C₃, ?_⟩
  filter_upwards [hF, hDer, hcyl] with n hFn hDn hcn j z hz i
  rcases i with k | k
  swap
  · exact k.elim0
  have hu := hcn j z hz
  have hu4 : WithLp.toLp 2 z.1 ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L (2 * 2)
      (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b) n :=
    ⟨hu.1, lt_of_lt_of_le hu.2 (by norm_num)⟩
  have hlo := (hFn _ hu4 η0 rfl).1
  rw [dirMat_affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z k]
  have h1 := affCovK_dirSandwich_sq_le a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn (n := n) (u := z.1) hc1
    (fun i => hlo.trans (ciInf_le (Finite.bddBelow_range _) i)) z.2
    (affDerA_symm a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1))
  refine h1.trans ?_
  have h2 := hDn _ hu (Pi.single k 1)
  have hsum : ((Pi.single k (1 : ℝ) : Fin (2 + 1) → ℝ) 0 ^ 2 + (Pi.single k (1 : ℝ) : Fin (2 + 1) → ℝ) 1 ^ 2 +
      (Pi.single k (1 : ℝ) : Fin (2 + 1) → ℝ) 2 ^ 2) = 1 := by
    fin_cases k <;> simp
  rw [hsum, mul_one] at h2
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1600000 in
/-- **`hSigc`: continuity of `affDerA · eₖ` on the cylinders** (no named input): the cylinders lie in
`P2near(1, L, 4, 2·box)` (`affCyl_subset_near4`), where the field part is continuous by `affDerField_contOn`
(`T₀ = 2B₀`, `c = 4/Lₙ`); the noise part is continuous. -/
theorem affDerA_contOn_cyl_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) :
    ∀ᶠ n in atTop, ∀ j, ∀ k i l, ContinuousOn
      (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0) =>
        affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) i l) (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) := by
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hdl : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt; simpa [linkNlBeta] using this
  have hgap : 0 < β0 - d / 2 := by linarith
  set Mx := max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2
  have hM : 0 ≤ Mx := le_max_of_le_right zero_le_two
  have hcyl := affCyl_subset_near4_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB univ
  have hLT := tendsto_L_of_K hβ0 hL hK
  filter_upwards [hcyl, hK.eventually_ge_atTop 1, hLT.eventually_gt_atTop 0,
    hLT.eventually_ge_atTop (4 * Mx / (β0 - d / 2))] with n hcn hK1 hL0 hLδ j k i l
  set U : Set (Fin (2 + 1) → ℝ) := {u | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
    (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b) n}
  have hU : ∀ u ∈ U, |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ 2 * B 0 ∧
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| ≤ 4 / L n := fun u hu => ⟨hu.1 0, hu.2.le⟩
  have hcβ : Mx * (4 / L n) ≤ β0 - d / 2 := by
    rw [div_le_iff₀ hgap] at hLδ
    rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
  have hcL : Mx * (4 / L n) * L n ≤ 8 * Mx := by
    rw [mul_assoc, div_mul_cancel₀ _ hL0.ne']; linarith
  have hf := affDerField_contOn a ha hdm hmβ Wq τ0 η0 hd L K xd hL hD σ0sq hσ n hK1
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * (Pi.single k 1 : Fin (2 + 1) → ℝ) 0)
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * (Pi.single k 1 : Fin (2 + 1) → ℝ) 1) (2 * B 0) (4 / L n) U hU (by positivity)
    hcβ hcL i l
  have hmaps : MapsTo (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0) => z.1) (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) U :=
    fun z hz => hcn j z hz
  have h1 := hf.comp continuousOn_fst hmaps
  simp only [affDerA, Matrix.add_apply, Matrix.smul_apply]
  refine ContinuousOn.add ?_ ?_
  · exact h1
  · refine Continuous.continuousOn ?_
    exact Continuous.smul (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_apply 2).comp continuous_fst)).div_const _))) continuous_const

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, `hder` discharged**: `affFamilyK_nlbeta_c_box_der` with
`Np' := affNp'` and `hder := affNp'_hder`. Still named: `hC1` (`MatC1On` of the chaos matrix on the cylinders with the
derivative field `affNp'`, i.e. that `∂ᵥΣₙ(u) = affDerA u v` and continuity in `u`) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_C1_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hC1 : ∀ᶠ n in atTop, ∀ j, MatC1On (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ)
      (fun z => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).comp
        (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p +
          (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η₀) 0).chaosMat n z.1 z.2)
      (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n) (fun _ => 0) (fun _ => 0))
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨Cd, hder⟩ := affNp'_hder_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB
  exact affFamilyK_nlbeta_c_box_der_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) hC1 hder hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, reduced to `∂Σₙ`**: `affFamilyK_nlbeta_c_box_C1` with `hC1` from
`affNp'_matC1On_of_Sig`. Still named: `hSig` (on the cylinders, `w ↦ Σₙ(w₁)` has entrywise derivative
`∑ₖ(affDerA w₁ eₖ)·dzₖ`), `hSigc` (continuity of `affDerA · eₖ` there) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_Sig_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hSig : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) z)
    (hSigc : ∀ᶠ n in atTop, ∀ j, ∀ k i l, ContinuousOn
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) i l) (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ))
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  refine affFamilyK_nlbeta_c_box_C1_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh ?_ hfar hb hdes
  filter_upwards [hSig, hSigc] with n hn hcn j
  exact affNp'_matC1On_of_Sig a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n _ (hn j) (hcn j)

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, reduced to the derivative of `Σₙ`**: `affFamilyK_nlbeta_c_box_Sig`
with `hSigc := affDerA_contOn_cyl`. Still named: `hSig` (on the cylinders, `w ↦ Σₙ(w₁)` has entrywise derivative
`∑ₖ(affDerA w₁ eₖ)·dzₖ` within the cylinder) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_SigD_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hSig : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) z)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_Sig_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh hSig
    (affDerA_contOn_cyl_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB) hfar hb hdes

end MLEJets.NlBetaW
end
