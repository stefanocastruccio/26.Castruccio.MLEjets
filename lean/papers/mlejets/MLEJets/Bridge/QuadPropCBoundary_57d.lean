import Mathlib
import MLEJets.Bridge.QuadBoundary_57d
import MLEJets.Bridge.CorQuadPaper_53t

/-!
# `prop:quad`(c), last sentence: `I^eff_n(θ_J)V_J → 1/{a eff(χ)}` on both designs

A boundary coordinate `θ_J` (`γ_J = d/2`) next to coordinates of lower order, isotropic basis, `|ω|^{d/2}s_J → 1`.

* `ginv_boundary_57d`: `(G⁻¹)_{JJ} = 1` when `γ_J = d/2`, any jet; `sphNorm_iso_57d`: `‖ẽ_J‖² = |S^{d-1}|` if `ẽ_J ≡ 1`;
* `posDef_of_scaled_57d`: `I ≻ 0` from `ass:info`;
* **`quad_c_boundary_paper_57d`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.QuadR57d

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily MLEJets.StratInfoR53i
open MLEJets.QuadCoupR53e AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y MLEJets.ContPathBridgeR52s
open MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e MLEJets.CorQuadR53q MLEJets.CorQuadR53s
open MLEJets.CorQuadR53t MLEJets.NRateR53s
open GaussianLean.Skeleton (P2effInfo)

variable {d : ℕ}

/-- `(G⁻¹)_{JJ} = 1` for a boundary coordinate of any jet (`G_{jJ} = 1{j = J}`). -/
lemma ginv_boundary_57d {J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {β γR : ℝ} {γ : Fin (J + 1) → ℝ}
    (HC : Microergodic.AssC b e β γ γR) (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0)
    (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2) (hγR : (d : ℝ) / 2 < γR) (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ((GcContBd_52y e γ)⁻¹) j j = 1 := by
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hPD := gcContBd_posDef_53b HV HC.e_even hd hγle HC.e_ne
  set G := GcContBd_52y e γ
  have hcol : G *ᵥ Pi.single j 1 = Pi.single j 1 := by
    funext i
    simp only [mulVec_single_one, Matrix.col_apply, G, GcContBd_52y, hj, or_true, if_true, Pi.single_apply]
  have h1 : G⁻¹ *ᵥ (G *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hPD.det_pos.ne'.isUnit, one_mulVec]
  rw [hcol] at h1
  have := congrFun h1 j
  simpa [mulVec_single_one, Matrix.col_apply] using this

/-- `‖ẽ_J‖² = |S^{d-1}| = d|B₁|` when `ẽ_J ≡ 1` on the sphere. -/
lemma sphNorm_iso_57d {J : ℕ} {e : Fin (J + 1) → Freq d → ℝ} {j : Fin (J + 1)}
    (hiso : ∀ y ∈ sphere (0 : Freq d) 1, e j y / e 0 y = 1) :
    sphNormSq_53e e j = d * (volume : Measure (Freq d)).real (ball 0 1) := by
  unfold sphNormSq_53e
  have : ∀ y : sphere (0 : Freq d) 1, (e j y / e 0 y) ^ 2 = 1 := fun y => by rw [hiso y y.2, one_pow]
  simp only [this, integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast, finrank_euclideanSpace_fin]
  rfl

/-- `I ≻ 0` from positive diagonal entries and a positive lower eigenvalue bound for `diag(I)^{-1/2}I diag(I)^{-1/2}`. -/
lemma posDef_of_scaled_57d {q : ℕ} {I : Matrix (Fin q) (Fin q) ℝ} (hsym : Iᵀ = I) (hpos : ∀ a, 0 < I a a) {c : ℝ}
    (hc : 0 < c) (heig : ∀ x : Fin q → ℝ, c * (x ⬝ᵥ x) ≤
      quad (diagonal (fun a => 1 / √(I a a)) * I * diagonal (fun a => 1 / √(I a a))) x) : I.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsym)
    fun v hv => ?_
  have h := heig (fun a => v a * √(I a a))
  rw [quad_diag_53i] at h
  have e1 : (fun a => 1 / √(I a a) * (v a * √(I a a))) = v := funext fun a => by
    have : √(I a a) ≠ 0 := (Real.sqrt_pos.2 (hpos a)).ne'
    field_simp
  rw [e1] at h
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv (funext hcon)
  have hp : 0 < (fun a => v a * √(I a a)) ⬝ᵥ (fun a => v a * √(I a a)) := by
    simp only [dotProduct]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => mul_self_nonneg (v i * √(I i i))) (Finset.mem_univ a))
    exact mul_self_pos.2 (mul_ne_zero ha (Real.sqrt_pos.2 (hpos a)).ne')
  have : 0 < quad I v := lt_of_lt_of_le (mul_pos hc hp) h
  simpa [quad, star_trivial] using this

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `I_n ≻ 0` eventually on the stratified designs, every realisation (`ass:info`). -/
lemma strat_posDef_57d {q : ℕ} (P : P1ScoreLocal' q N d) (hd : 0 < d)
    {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U)
    (hΘ : Θ ∈ 𝓝 P.θ0)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    (T : ℕ → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ b, Differentiable ℝ fun ω : EuclideanSpace ℝ (Fin d) => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ (fun ω : EuclideanSpace ℝ (Fin d) => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ b + 1) ω)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    ∀ᶠ m in atTop, (designInfo_53i Pe (stratDesign_53i D (h m) (T m)) (stratInj_53i hDb hhpos hT m)).PosDef := by
  intro Pe
  have hNF := nontrivial_freq_53e hd
  set m₀ := stratM0_53t D h
  have hK1 := stratM0_spec_53t hd hDb hfr hvol hh
  set K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
  set x : ∀ m, Fin (K m) → EuclideanSpace ℝ (Fin d) := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
  have hx : ∀ m, Function.Injective (x m) := fun _ =>
    stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
  set M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
    (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
  have hKt : Tendsto K atTop atTop :=
    (tendsto_n_strat_53i hd hDb hfr hvol hh).1.comp (tendsto_add_atTop_nat m₀)
  have hxD : ∀ m k, x m k ∈ D := fun m k =>
    stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos _)) (hT _) k
  obtain ⟨K₂, hK₂, Cf, hCf⟩ := strat_fill_shift_53t hd hDb hfr hvol hh hhpos T hT m₀
  have hslow := slowVar_of_logGrad_53t hfd hlog
  have hinfo : InfoAss M := P.cor_verify_d_info_paper_51r hR hΘc hΘcv hΘU hΘ hd hx hKt hDb hxD hK₂ hCf hγd
    hslow hdiff hgrad hbl hgr D _ _ _ _
  obtain ⟨⟨c₁, hc₁, hdiag⟩, ⟨c₂, hc₂, heig⟩, -⟩ := id hinfo
  have hΓ : ∀ m, M.E.Γ m M.E.η₀ = diagonal (M.Δ m) * M.I m * diagonal (M.Δ m) := fun m =>
    Pe.info_scale K x hx (Pe.Δn K x hx) m Pe.η0
  have hB1 : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hJpos : ∀ m a, 0 < M.Jm m a := fun m a => by
    have hJ := Jm_ge_53i Pe hd a (Pe.γ_nonneg a) K m (hK1 m)
    have hK0 : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK1 m
    exact lt_of_lt_of_le (by positivity) hJ
  have hev : ∀ᶠ m in atTop, (Pe.Iθ K x hx m).PosDef := by
    filter_upwards [hdiag, heig] with m hdm heigm
    have hIpos : ∀ a, 0 < M.I m a a := fun a => lt_of_lt_of_le (mul_pos hc₁ (hJpos m a)) (hdm a)
    refine posDef_of_scaled_57d (Pe.Iθ_isSymm K x hx m) hIpos hc₂ fun v => ?_
    have := heigm v
    rw [hΓ m] at this
    exact this
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨m₁ + m₀, fun m hm => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + m₀ := ⟨m - m₀, by omega⟩
  have := hm₁ m' (by omega)
  rwa [Iθ_eq_designInfo_53i] at this

/-- `I^eff·V → 1/(a eff)` from `I^eff/log n → κ_J` and the variance formula for `γ_J = d/2`, `‖ẽ_J‖² = |S^{d-1}|`. -/
lemma boundary_product_57d {D : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) (hvol : 0 < (volume (closure D)).toReal)
    {eff a : ℝ} (heff : 0 < eff) (ha : 0 < a) {ι : Type*} {l : Filter ι} {I V h : ι → ℝ} {n : ι → ℕ}
    (hI : Tendsto (fun i => I i / Real.log (n i)) l (𝓝 (kappaJ_57d D)))
    (hV : V ~[l] fun i => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
      (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)) * (a * Real.log (1 / h i))))
    (hn : Tendsto n l atTop) (hh : Tendsto h l (𝓝[>] 0)) {Dv : ℝ} (hDv : 0 < Dv)
    (hnh : Tendsto (fun i => h i ^ (-(d : ℝ)) / ((n i : ℝ) / Dv)) l (𝓝 1)) :
    Tendsto (fun i => I i * V i) l (𝓝 (1 / (a * eff))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNF := nontrivial_freq_53e hd
  have hB1 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have he : 0 < (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) := by positivity
  have hnR : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlogn := Real.tendsto_log_atTop.comp hnR
  have hκ : 0 < kappaJ_57d D := by unfold kappaJ_57d; positivity
  have hhpos : ∀ᶠ i in l, 0 < h i := hh self_mem_nhdsWithin
  have hh1 : ∀ᶠ i in l, h i < 1 := (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds one_pos)
  refine MLEJets.Quad.quad_b_theta (n := fun i => (n i : ℝ)) (h := h) hdR hvol heff he ha ?_ hV
    (MLEJets.Quad.log_inv_h_div_log_n hdR hDv hhpos hnR hnh) ?_
  · have hne : ∀ᶠ i in l, kappaJ_57d D * Real.log (n i) ≠ 0 := by
      filter_upwards [hlogn.eventually_gt_atTop 0] with i hi
      exact (mul_pos hκ hi).ne'
    have e : (fun i => (volume (closure D)).toReal * (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)) /
        (2 * d * (2 * π) ^ (d : ℝ)) * Real.log (n i)) = fun i => kappaJ_57d D * Real.log (n i) := by
      funext i; rw [kappaJ_57d, rpow_natCast]
    rw [e, isEquivalent_iff_tendsto_one hne]
    have h1 := hI.div_const (kappaJ_57d D)
    rw [div_self hκ.ne'] at h1
    refine h1.congr fun i => ?_
    simp only [Pi.div_apply]
    rw [div_div, mul_comm (Real.log _)]
  · filter_upwards [hlogn.eventually_gt_atTop 0, hhpos, hh1] with i h1 h2 h3
    exact ⟨h1, Real.log_pos (by rw [lt_div_iff₀ h2]; linarith)⟩

set_option maxHeartbeats 8000000 in
/-- **`prop:quad`(c), last sentence.** Field: the hypotheses of Theorem 3 (`AssC`, `AssAB`, known smoothness); taper
`χ ≢ 0`; `D` bounded, `|∂D| = 0`, `|D̄| > 0`. Family `P` (`ass:ellip`, `ass:scorebounds`), `|∇_ω log f| ≤ Cw₁` at the truth,
`ass:nlnondeg` (`hdiff, hgrad, hbl, hgr`), no nuisance coordinate. The boundary coordinate: `γ_J = d/2` in the basis and in
the family (`bI`), every other jet coordinate of order `< d/2` (the orders are strictly increasing); the basis is isotropic
(`ẽ_J ≡ 1` on the sphere) and `|ω|^{d/2}s_J(ω) → 1`. With the paper's `V_J = κ_χ(G⁻¹)_{JJ}/D_{N,JJ}`, `N = h^{-a}`, any
`a > 0` (in particular `a < a_iid`, `a < a_strat`):
* design (I), almost surely: `I^eff_n(θ_J)V_J → 1/{a eff(χ)}` and `I^eff_n(θ_J)/log n → κ_J`, with
  `I^eff = inf_{w_J=1}wᵀI_nw` (`P2effInfo`), equal to `1/(I_n⁻¹)_{JJ}` whenever `I_n ≻ 0` (last clause);
* design (II), every realisation: `I_n ≻ 0` eventually and `{1/(I_n⁻¹)_{JJ}}V_J → 1/{a eff(χ)}`,
  `{1/(I_n⁻¹)_{JJ}}/log n → κ_J`, `n = #cells`. -/
theorem quad_c_boundary_paper_57d {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    -- design (I): density `ρ`, `ρ ≥ c·vol` on `D`, supported on `D`
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] (hρac : ρ ≪ volume)
    (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c) (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- design (II)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- the family
    {q : ℕ} (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
    (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hdiff : ∀ a, Differentiable ℝ fun ω : EuclideanSpace ℝ (Fin d) => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1))
    (hgrad : ∃ Cg : ℝ, ∀ a (ω : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (fun ω : EuclideanSpace ℝ (Fin d) => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ω‖ ≤ Cg * GaussianLean.R1.wP (P.γ a + 1) ω)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set (EuclideanSpace ℝ (Fin d))), (∑ a, v a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    -- the boundary coordinate, isotropic basis, `|ω|^{d/2}s_J → 1`
    (j : Fin (J + 1)) (hj : γ j = d / 2) (hiso : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, e j y / e 0 y = 1)
    (bI : Fin q) (hγb : P.γ bI = d / 2) (hγa : ∀ a, a ≠ bI → P.γ a < d / 2)
    (hlim : Tendsto (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single bI 1))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1))
    {aI aII : ℝ} (haI0 : 0 < aI) (haII0 : 0 < aII) {VI VII : ℕ → ℝ}
    (hVI : ∀ n : ℕ, VI n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    (hVII : ∀ m, VII m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) j) :
    let eff := MLEJets.TaperEff.effTap volume χ D
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    (∀ᵐ Θ' ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      Tendsto (fun n : ℕ => P2effInfo (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n) bI * VI n) atTop
        (𝓝 (1 / (aI * eff))) ∧
      Tendsto (fun n : ℕ => P2effInfo (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n) bI / Real.log n) atTop
        (𝓝 (kappaJ_57d D))) ∧
    (∀ (T : ℕ → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      let I := fun m => designInfo_53i Pe (stratDesign_53i D (h m) (T m)) (stratInj_53i hDb hhpos hT m)
      (∀ᶠ m in atTop, (I m).PosDef) ∧
      Tendsto (fun m => 1 / (I m)⁻¹ bI bI * VII m) atTop (𝓝 (1 / (aII * eff))) ∧
      Tendsto (fun m => 1 / (I m)⁻¹ bI bI / Real.log (stratCells_53i D (h m)).ncard) atTop (𝓝 (kappaJ_57d D))) ∧
    ∀ I : Matrix (Fin q) (Fin q) ℝ, I.PosDef → P2effInfo I bI = 1 / I⁻¹ bI bI := by
  intro eff Pe
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heff : 0 < eff := effTap_pos_53q hχ hχ0 hfr hvol
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a =>
    funext (P1ScoreLocal'.ret_sc_q P Dr hR a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := fun ω => P1ScoreLocal'.ret_ℓ_truth_q P Dr hR ω
  have hfd' : Differentiable ℝ fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω) := by simp_rw [hℓ]; exact hfd
  have hlog' : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖) := by simp_rw [hℓ]; exact hlog
  have hγd : ∀ a, 2 * P.γ a ≤ d := fun a => by
    by_cases ha : a = bI
    · rw [ha, hγb]; linarith
    · linarith [hγa a ha]
  have hB : Part1Lower.BoundaryScoreAss d q bI Pe.sc Pe.γ 1 := by
    obtain ⟨Cg, hCg⟩ := hgrad
    refine boundaryScoreAss_57d Pe hd bI hγb hγa (fun a => by rw [hsc]; exact hdiff a) (Cg := Cg)
      (fun a ω => by rw [hsc]; exact hCg a ω) (fun η hη => ?_) (by simp_rw [hsc]; exact hbl) (by simp_rw [hsc]; exact hgr)
    have h1 := (Metric.tendsto_nhds.1 hlim η hη)
    rw [← comap_norm_atTop, eventually_comap] at h1
    obtain ⟨R', hR'⟩ := eventually_atTop.1 h1
    refine ⟨R', fun ω hω => ?_⟩
    have := hR' ‖ω‖ hω ω rfl
    rw [hsc]
    rw [Real.dist_eq] at this
    exact this.le
  have hG := ginv_boundary_57d HC hd hβd hγ0 hmono hγle hγR j hj
  have hV1 : ∀ {a : ℝ}, 0 < a → ∀ {hs V : ℕ → ℝ}, Tendsto hs atTop (𝓝[>] 0) →
      (∀ m, V m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j / contD_53b b χ L K₀ (cutoff_53b a (hs m)) j) →
      V ~[atTop] fun i => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)) * (a * Real.log (1 / hs i))) := by
    intro a ha hs V hhs hV
    have := V_clause_boundary_53q HC HAB hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK j hj hfr hvol ha hhs hV
    rwa [hG, mul_one, sphNorm_iso_57d hiso] at this
  refine ⟨?_, fun T hT => ?_, fun I hI => p2effInfo_eq_57d hI bI⟩
  · filter_upwards [ae_injective_firstN_53e hd hρac, ae_mem_firstN_53e hρD, ae_assDesign_53e hd hDb hc hlow]
      with Θ' hx hxD hdes
    have h1 := effInfo_boundary_57d Pe hd bI hB hfd' hlog' hDb hfr hvol hx hxD hdes
    refine ⟨hx, ?_, h1⟩
    refine boundary_product_57d hd hvol heff haI0 (n := fun n => n) h1 (hV1 haI0 (tendsto_hIid_53e hd) hVI) tendsto_id
      (tendsto_hIid_53e hd) one_pos ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← rpow_mul hn0.le, show -(1 / (d : ℝ)) * -(d : ℝ) = 1 by field_simp, rpow_one, div_one, div_self hn0.ne']
  · intro I
    have hPD := strat_posDef_57d P hd hR hΘc hΘcv hΘU hΘ hDb hfr hvol hh hhpos T hT hγd hdiff hgrad hfd hlog hbl hgr
    obtain ⟨hn, hnh⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
    have h1 := effInfo_boundary_along_57d Pe hd bI hB hfd' hlog' hDb hfr hvol hn (stratInj_53i hDb hhpos hT)
      (fun i k => stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos i)) (hT i) k)
      (assDesignAlong_strat_53i hd hDb hfr hvol hh T hT)
    have h2 := boundary_product_57d hd hvol heff haII0 h1 (hV1 haII0 hh hVII) hn hh hvol hnh
    refine ⟨hPD, h2.congr' ?_, h1.congr' ?_⟩ <;> filter_upwards [hPD] with m hm
    · rw [p2effInfo_eq_57d hm bI]
    · rw [p2effInfo_eq_57d hm bI]

end MLEJets.QuadR57d
