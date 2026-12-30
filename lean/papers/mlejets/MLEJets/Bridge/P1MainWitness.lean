import MLEJets.Bridge.P1BvmRemlF2
import MLEJets.Bridge.P1OneStepL2
import MLEJets.Bridge.P1InfoWitness
import GaussianLean.GaussianMeasures.KLScale

/-!
# Part 1 main text: one joint non-vacuity witness

* `instLocal1_scoreC2`: the `C²` clause of `ass:score`(a) for the witness family `instLocal1`.
* `P1ScoreLocal'.infoAss_unit_ret`: `ass:info` for a scale coordinate on the model of **any** retraction extension
  (in particular the `retΘ` extension of `thm_bvm_paper_F2`, `cor_reml_paper_F2`, `genmle_paper_F4`);
  `P1ScoreLocal'.Δn_ret`: there `Δₙ = (Kₙ/2)^{-1/2}`.
* `P1ScoreLocal'.klG_ret_ge`, `P1ScoreLocal'.identAss_ret`: `ass:ident` (`supp_core/notation.tex`) for a scale
  coordinate with the genuine Gaussian divergence: `f_{ϑ,η₀} = e^{ϑ-ϑ₀}f₀` gives `Σₙ(u) = eᵗΣₙ(0)`, `t = Δₙu`,
  `KL = (Kₙ/2)(eᵗ-1-t)` (`GaussianLean.klDiv_multivariateGaussian_exp_smul`) `≥ κ_T(Kₙ/2)t² = κ_T|u|²` on `Θ`.
* `constContr`, `constMeanData`: an unknown constant mean (`Mₙ = 1`, contrasts `e_j - e_n`) over any covariance data
  on `n+1` points.
* `part1_main_witness`: all hypotheses of `thm_bvm_paper_F2`, `thm_bvm_reml_paper_F2`, `cor_reml_paper_F2`,
  `genmle_paper_F4`, `genlan_paper_F`, `genmle_a_paper_F` hold simultaneously on one witness, with the conclusions.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`ass:score`(a), `C²` clause, for the witness `instLocal1`** (`ℓ` affine in `(τ,η)`). -/
lemma instLocal1_scoreC2 (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ') :
    (instLocal1 s γ' hs hγ').ScoreC2 := by
  intro ω
  refine ContDiff.contDiffOn ?_
  simp only [instLocal1, P1ScoreFamily.toLocal', instFamily1, instℓ1]
  fun_prop

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' 1 N d)

/-- The extension along retraction data agrees with `P` and its derivative at the truth. -/
lemma Dℓ_ret_truth (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) (ω : EuclideanSpace ℝ (Fin d))
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) :
    (D.extend R hR).Dℓ (D.extend R hR).θ0 (D.extend R hR).η0 ω (Pi.single 0 1) = 1 := by
  show D.Dℓe R P.θ0 P.η0 ω (Pi.single (0 : Fin 1) 1) = 1
  have h := D.Dℓe_eq R hR (θ := P.toLocal.θ0) (η := P.toLocal.η0) D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω
  exact (DFunLike.congr_fun h _).trans (hu ω)

/-- **`ass:info` for a scale coordinate on the model of any retraction extension** (in particular the `retΘ`
extension used by `thm_bvm_paper_F2`, `cor_reml_paper_F2`, `genmle_paper_F4`): port of `infoAss_unit`. -/
theorem infoAss_unit_ret (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ n, Function.Injective (x n)) {Θ : Set (Fin 1 → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
    {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) 1 N} {trE2 kl₁ kl₂ : ℕ → (Fin 1 → ℝ) → ℝ}
    (hγ : P.γ 0 = 0) (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hK : ∀ n, 1 ≤ K n) :
    InfoAss (P1ScoreFamily.model (D.extend R hR) K x hx Θ Dset O trE2 kl₁ kl₂) :=
  P1ScoreFamily.infoAss_unit _ hx hγ (fun ω => P.Dℓ_ret_truth D hR ω hu) hK

/-- On a retraction extension with a scale coordinate, `Δₙ = (Kₙ/2)^{-1/2}`. -/
lemma Δn_ret (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (n : ℕ) (a : Fin 1) :
    (D.extend R hR).Δn K x hx n a = 1 / √(K n / 2) := by
  show 1 / √((D.extend R hR).Iθ K x hx n a a) = _
  rw [Subsingleton.elim a 0, P1ScoreFamily.Iθ_unit _ (fun ω => P.Dℓ_ret_truth D hR ω hu)]


/-- **`ass:ident` (KL part) for a scale coordinate**: if `ℓ(ϑ,η₀) = (ϑ-ϑ₀) + ℓ(ϑ₀,η₀)` on `Θ ⊆ W` (`f_{ϑ,η₀} = e^{ϑ-ϑ₀}f₀`)
and `|ϑ-ϑ₀| ≤ T` on `Θ`, then `Σₙ(u,η₀) = eᵗΣₙ(0,η₀)` with `t = Δₙu`, `kl₁ = (Kₙ/2)(eᵗ-1-t)`
(`klDiv_multivariateGaussian_exp_smul`) and, as `Δₙ² = 2/Kₙ`, `kl₁ ≥ κ_T|u|²` for every `u ∈ Uₙ = Δₙ⁻¹(Θ-ϑ₀)`. -/
theorem klG_ret_ge (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hK : ∀ n, 1 ≤ K n) {Θ : Set (Fin 1 → ℝ)}
    (hΘW : Θ ⊆ D.W) (hscale : ∀ θ ∈ Θ, ∀ ω, P.ℓ θ P.η0 ω = (θ 0 - P.θ0 0) + P.ℓ P.θ0 P.η0 ω) {T : ℝ}
    (hT : ∀ θ ∈ Θ, |θ 0 - P.θ0 0| ≤ T) (n : ℕ) (u : Fin 1 → ℝ)
    (hu' : u ∈ (D.extend R hR).locSet ((D.extend R hR).Δn K x hx) Θ n) :
    Real.exp (-2 * T) / (Real.sqrt (Real.exp T) + 1) ^ 2 * ‖u‖ ^ 2 ≤
      P1ScoreFamily.klG (D.extend R hR) K x hx n u := by
  set Pe := D.extend R hR
  set θ := p3Loc Pe.θ0 (Pe.Δn K x hx n) u with hθ
  have hθΘ : θ ∈ Θ := hu'
  have hη : P.η0 ∈ P.toLocal.HR R := ⟨P.η0_mem, mem_ball_self hR⟩
  set t := θ 0 - P.θ0 0
  have hΔ : Pe.Δn K x hx n 0 = 1 / √(K n / 2) := P.Δn_ret D hR hx hu n 0
  have hKp : (0 : ℝ) < K n / 2 := by
    have : (1 : ℝ) ≤ K n := by exact_mod_cast hK n
    linarith
  have ht : t = 1 / √(K n / 2) * u 0 := by
    simp only [t, hθ, p3Loc, Pi.add_apply, hΔ]; show P.θ0 0 + _ - P.θ0 0 = _; ring
  have hSig : (Pe.cov K x (Pe.Δn K x hx)).Sig n u (Pe.cov K x (Pe.Δn K x hx)).η0 =
      Real.exp t • (Pe.cov K x (Pe.Δn K x hx)).Sig n 0 (Pe.cov K x (Pe.Δn K x hx)).η0 := by
    simp only [P1CovData.Sig, P1ScoreFamily.cov, p3Loc_zero]
    refine Eq.trans ?_ (specCov_const_mul (μ := volume) (x n) (Real.exp t) _)
    congr 1; funext ω
    show Real.exp (D.ℓe R θ P.η0 ω) = Real.exp t * Real.exp (D.ℓe R P.θ0 P.η0 ω)
    have h1 : D.ℓe R θ P.η0 ω = P.ℓ θ P.η0 ω := D.ℓe_eq R hR (hΘW hθΘ) hη ω
    have h2 : D.ℓe R P.θ0 P.η0 ω = P.ℓ P.θ0 P.η0 ω := D.ℓe_eq R hR D.θ0_mem hη ω
    rw [h1, h2, hscale θ hθΘ, Real.exp_add]
  have hpd := (((Pe.cov K x (Pe.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
    (Pe.DrE (Pe.Δn K x hx)))).Sig_pd n 0 P.η0
  have hge := klDiv_multivariateGaussian_exp_smul_ge _ hpd (hT θ hθΘ)
  unfold P1ScoreFamily.klG
  rw [hSig]
  refine le_trans (le_of_eq ?_) hge
  congr 1
  show ‖u‖ ^ 2 = (K n : ℝ) / 2 * t ^ 2
  have hu0 : ‖u‖ = |u 0| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun a => ?_) ?_
    · rw [Subsingleton.elim a 0, Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
  rw [hu0, sq_abs, ht, mul_pow, div_pow, one_pow, Real.sq_sqrt hKp.le]
  have : (K n : ℝ) ≠ 0 := by linarith
  field_simp

/-- **`ass:ident` for a scale coordinate on the model of a retraction extension**, with the Gaussian divergence
`kl₁ = klG` (`KL(P_{ϑ,η₀} ‖ P₀)`): uniformity `H ⊆ H' ∩ B(η₀,R)`, `H` compact convex with `η₀ ∈ H` and nonempty
intrinsic interior, and `kl₁ ≥ κ_T|u|²` on `Uₙ` for every `n` (`klG_ret_ge`). -/
theorem identAss_ret (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hK : ∀ n, 1 ≤ K n) {Θ : Set (Fin 1 → ℝ)}
    (hΘW : Θ ⊆ D.W) (hscale : ∀ θ ∈ Θ, ∀ ω, P.ℓ θ P.η0 ω = (θ 0 - P.θ0 0) + P.ℓ P.θ0 P.η0 ω) {T : ℝ}
    (hT : ∀ θ ∈ Θ, |θ 0 - P.θ0 0| ≤ T) {Dset : Set (EuclideanSpace ℝ (Fin d))}
    {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) 1 N} {trE2 kl₂ : ℕ → (Fin 1 → ℝ) → ℝ}
    {H : Set N} (hHR : H ⊆ P.toLocal.HR R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) :
    IdentAss (P1ScoreFamily.model (D.extend R hR) K x hx Θ Dset O trE2
      (P1ScoreFamily.klG (D.extend R hR) K x hx) kl₂) H :=
  ⟨hHR, hHc, hHv, hη₀, hint, Real.exp (-2 * T) / (Real.sqrt (Real.exp T) + 1) ^ 2, 0, by positivity,
    Eventually.of_forall fun n u hu' => by
      rw [sub_zero]; exact P.klG_ret_ge D hR hx hu hK hΘW hscale hT n u hu'⟩

end P1ScoreLocal'

/-! ### An unknown constant mean (`r₀ = 1`) with first-difference-to-last contrasts -/

/-- Contrasts for a constant mean on `n+1` points: the columns `e_j - e_n`, `j < n`. -/
noncomputable def constContr (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j => if i = j.castSucc then 1 else if i = Fin.last n then -1 else 0

lemma constContr_castSucc (n : ℕ) (i j : Fin n) : constContr n i.castSucc j = if i = j then 1 else 0 := by
  simp only [constContr, Fin.castSucc_inj, Fin.castSucc_ne_last, ite_false]

lemma constContr_last (n : ℕ) (j : Fin n) : constContr n (Fin.last n) j = -1 := by
  simp only [constContr, (Fin.castSucc_ne_last j).symm, ite_false, ite_true]

/-- **A `MeanData` for an unknown constant mean** (one regressor `Mₙ = 1`, `r₀ = 1`) over any covariance data on
`n+1` points: contrasts `Aₙ = (e_j - e_n)_{j<n}` (`kₙ = n`), `Aₙᵀ1 = 0`, both injective. -/
noncomputable def constMeanData {q : ℕ} (C : CovData (fun n => n + 1) q N) :
    MeanE.MeanData (fun n => n + 1) q N 1 where
  C := C
  k n := n
  Mx _ := Matrix.of fun _ _ => 1
  A n := constContr n
  AM n := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one, Matrix.zero_apply]
    rw [Fin.sum_univ_castSucc]
    simp [constContr_castSucc, constContr_last]
  A_inj n := by
    intro v w h
    funext i
    have := congrFun h i.castSucc
    simpa [Matrix.mulVec, dotProduct, constContr_castSucc] using this
  M_inj n := by
    intro v w h
    funext i
    rw [Subsingleton.elim i 0]
    have := congrFun h 0
    simpa [Matrix.mulVec, dotProduct] using this
  card _ := rfl

/-! ### The joint witness -/

section Witness

open ProbabilityTheory

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The parameter set `Θ = [-1/2, 1/2]` of the witness (compact convex box around `τ₀ = 0`). -/
noncomputable def wΘ : Set (Fin 1 → ℝ) := closedBall 0 (1 / 2)

/-- The nuisance set `H = [-1/2, 1/2]` of the witness. -/
noncomputable def wH : Set ℝ := closedBall 0 (1 / 2)

/-- The witness family on `d = 1`. -/
noncomputable abbrev wP (s γ' : ℝ) (hs : (1 : ℝ) < s) (hγ' : (1 : ℝ) < 2 * γ') : P1ScoreLocal' 1 ℝ 1 :=
  instLocal1 (d := 1) s γ' (by exact_mod_cast hs) (by exact_mod_cast hγ')

variable (s γ' : ℝ) (hs : (1 : ℝ) < s) (hγ' : (1 : ℝ) < 2 * γ')

lemma wΘ_compact : IsCompact wΘ := isCompact_closedBall _ _
lemma wΘ_convex : Convex ℝ wΘ := convex_closedBall _ _
lemma wΘ_U : wΘ ⊆ (wP s γ' hs hγ').U := closedBall_subset_ball (by norm_num)
lemma wΘ_nhds : wΘ ∈ 𝓝 (wP s γ' hs hγ').θ0 := closedBall_mem_nhds _ (by norm_num)

/-- The `retΘ` extension of the witness (the family of `thm:bvm`, `cor:reml`, `thm:genmle`(b)), `R = 1`. -/
noncomputable abbrev wPe : P1ScoreFamily 1 ℝ 1 :=
  P1ScoreLocal.RetData.extend (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (wP s γ' hs hγ')) wΘ_compact wΘ_convex
    (wΘ_U s γ' hs hγ') (mem_of_mem_nhds (wΘ_nhds s γ' hs hγ'))) 1 one_pos

/-- The Part 1 model of the witness on the grid `{j/(n+1)}` of `D = [-1,1]`, with the Gaussian atoms. -/
noncomputable abbrev wM :=
  P1ScoreFamily.model (wPe s γ' hs hγ') (fun n => n + 1) gridDesign1 gridDesign1_injective wΘ (closedBall 0 1)
    (P1ScoreFamily.fieldO (wPe s γ' hs hγ') _ gridDesign1 gridDesign1_injective (closedBall 0 1))
    (P1ScoreFamily.trG (wPe s γ' hs hγ') _ gridDesign1 gridDesign1_injective)
    (P1ScoreFamily.klG (wPe s γ' hs hγ') _ gridDesign1 gridDesign1_injective)
    (P1ScoreFamily.klM' (wPe s γ' hs hγ') _ gridDesign1 gridDesign1_injective)

/-- The covariance data of `wM`. -/
noncomputable abbrev wC : CovData (fun n => n + 1) 1 ℝ :=
  ((wPe s γ' hs hγ').cov (fun n => n + 1) gridDesign1 (wM s γ' hs hγ').Δ).toCovData gridDesign1_injective
    (fun _ _ _ _ => Real.exp_pos _) ((wPe s γ' hs hγ').DrE (wM s γ' hs hγ').Δ)

/-- The unknown constant mean over the witness. -/
noncomputable abbrev wD : MeanE.MeanData (fun n => n + 1) 1 ℝ 1 := constMeanData (wC s γ' hs hγ')

/-- The model of the small-ball extension (`thm:genlan`, `thm:genmle`(a)), Gaussian atoms. -/
noncomputable abbrev wMx :=
  P1ScoreFamily.model ((wP s γ' hs hγ').toLocal.extend 1 one_pos) (fun n => n + 1) gridDesign1
    gridDesign1_injective wΘ (closedBall 0 1)
    (P1ScoreFamily.fieldO ((wP s γ' hs hγ').toLocal.extend 1 one_pos) _ gridDesign1 gridDesign1_injective
      (closedBall 0 1))
    (P1ScoreFamily.trG ((wP s γ' hs hγ').toLocal.extend 1 one_pos) _ gridDesign1 gridDesign1_injective)
    (P1ScoreFamily.klG ((wP s γ' hs hγ').toLocal.extend 1 one_pos) _ gridDesign1 gridDesign1_injective)
    (P1ScoreFamily.klM' ((wP s γ' hs hγ').toLocal.extend 1 one_pos) _ gridDesign1 gridDesign1_injective)

lemma wP_unit : ∀ ω, (wP s γ' hs hγ').Dℓ (wP s γ' hs hγ').θ0 (wP s γ' hs hγ').η0 ω (Pi.single 0 1) = 1 := fun ω => by
  show (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (Pi.single 0 1) = 1; simp

lemma wP_scale : ∀ θ ∈ wΘ, ∀ ω, (wP s γ' hs hγ').ℓ θ (wP s γ' hs hγ').η0 ω =
    (θ 0 - (wP s γ' hs hγ').θ0 0) + (wP s γ' hs hγ').ℓ (wP s γ' hs hγ').θ0 (wP s γ' hs hγ').η0 ω := fun θ _ ω => by
  simp [wP, instLocal1, P1ScoreFamily.toLocal', instFamily1, instℓ1]; ring

lemma wΘ_T : ∀ θ ∈ wΘ, |θ 0 - (wP s γ' hs hγ').θ0 0| ≤ 1 / 2 := fun θ hθ => by
  have h := (norm_le_pi_norm θ 0).trans (mem_closedBall_zero_iff.1 hθ)
  have h0 : (wP s γ' hs hγ').θ0 0 = 0 := rfl
  rw [h0, sub_zero]; simpa [Real.norm_eq_abs] using h

lemma wΘ_W : wΘ ⊆ (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (wP s γ' hs hγ')) wΘ_compact wΘ_convex
    (wΘ_U s γ' hs hγ') (mem_of_mem_nhds (wΘ_nhds s γ' hs hγ'))).W := fun θ hθ => by
  obtain ⟨ε, hε, h⟩ := P1ScoreLocal.retΘ_margin (P1ScoreLocal'.toLocal (wP s γ' hs hγ')) wΘ_compact wΘ_convex
    (wΘ_U s γ' hs hγ') (mem_of_mem_nhds (wΘ_nhds s γ' hs hγ'))
  exact h θ hθ θ (by simpa using hε)

lemma wH_HR : wH ⊆ (wP s γ' hs hγ').toLocal.HR 1 := fun η hη =>
  have h : η ∈ ball (0 : ℝ) 1 := closedBall_subset_ball (by norm_num) hη
  ⟨h, h⟩

lemma wH_int : (intrinsicInterior ℝ wH).Nonempty :=
  Set.Nonempty.intrinsicInterior (convex_closedBall _ _) ⟨0, mem_closedBall_self (by norm_num)⟩

lemma wH_zero : (0 : ℝ) ∈ wH := mem_closedBall_self (by norm_num)

/-- The grid `{j/(n+1)} ⊂ [0,1)` is not dense in `D = [-1,1]` (no point within `1` of `-1`). -/
lemma gridDesign1_not_dense :
    ¬ ∀ y ∈ closedBall (0 : E1) 1, ∀ ε > 0, ∀ᶠ n in atTop, ∃ j, dist (gridDesign1 n j) y < ε := by
  intro h
  have hy : EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) ∈ closedBall (0 : E1) 1 := by
    rw [mem_closedBall_zero_iff, PiLp.norm_single]; norm_num
  obtain ⟨n, j, hj⟩ := (h _ hy 1 one_pos).exists
  have h2 : (0 : ℝ) ≤ (j : ℝ) / (n + 1) := by positivity
  simp only [gridDesign1] at hj
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_one] at hj
  simp at hj
  rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith)] at hj
  linarith

lemma wM_not_dense : ¬ (wM s γ' hs hγ').Dense := gridDesign1_not_dense

/-- **Part 1 main text: one joint non-vacuity witness.** On the family `instLocal1`
(`log f_{τ,η}(ω) = τ + ηw_{γ'}(ω) − s log(1+|ω|)`, `d = 1`, any `s > 1`, `2γ' > 1`, `τ₀ = η₀ = 0`), the grid
`{j/(n+1)}` in `D = [-1,1]`, `Θ = [-1/2,1/2]`, `H = [-1/2,1/2]`, `R = 1`, `η* = 0`, the unknown constant mean
`constMeanData`, **every hypothesis** of `thm_bvm_paper_F2`, `thm_bvm_reml_paper_F2`, `cor_reml_paper_F2`,
`genmle_paper_F4` and `genmle_a_paper_F` (pilot `ϑ̃ = ϑ₀`, `Î = Iₙ(ϑ₀,η*)`) holds simultaneously — the `C²` clause,
the design, `2γ_a ≤ d`, `Θ` compact convex in `U` around `ϑ₀`, `ass:info` (on both extensions), `ass:ident` with the
genuine Gaussian divergence (`kl₁ = (Kₙ/2)(eᵗ-1-t) ≥ κ|u|²`), `H ⊆ H' ∩ B(η₀,R)`, `D.C` the model's covariance data,
and `thm:lk-field`(iv) (here vacuous: the grid is not dense in `D`, `wM_not_dense`) — and hence so do their
conclusions. (`genlan_paper_F` on the same family and grid: `genlan_paper_F_instance`.) -/
theorem part1_main_witness :
    let P := wP s γ' hs hγ'
    let M := wM s γ' hs hγ'
    let D := wD s γ' hs hγ'
    let Mx := wMx s γ' hs hγ'
    (P.ScoreC2 ∧ Bornology.IsBounded (closedBall (0 : E1) 1) ∧ (∀ n j, gridDesign1 n j ∈ closedBall (0 : E1) 1) ∧
      (∀ n, 1 ≤ n + 1) ∧ Tendsto (fun n : ℕ => n + 1) atTop atTop ∧ (∀ a, 2 * P.γ a ≤ (1 : ℕ)) ∧
      (IsCompact wΘ ∧ Convex ℝ wΘ ∧ wΘ ⊆ P.U ∧ wΘ ∈ 𝓝 P.θ0) ∧
      InfoAss M ∧ IdentAss M wH ∧ wH ⊆ P.H' ∧ wH ⊆ ball P.η0 1 ∧ (0 : ℝ) ∈ wH ∧
      D.C = wC s γ' hs hγ' ∧ ¬ M.Dense ∧
      (∀ (U 𝒰 : ℕ → Set (Fin 1 → ℝ)) (H H₁ : Set ℝ), M.Dense → M.Equiv H →
        AllHyp M.E M.R U 𝒰 H H₁ → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × ℝ,
          MaxSel M.E.L (Pb M.E M.E.η₀) U H₁ S → M.O.etaConv H₁ S) ∧
      InfoAss Mx ∧ (∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ 0 ω) P.U)) ∧
    -- `thm:bvm`, full likelihood
    (∀ H₁ ∈ ({{0}, wH} : Set (Set ℝ)), BvMAt M.E M.Uθ H₁) ∧
    -- `thm:bvm`, restricted likelihood
    (∀ H₁ ∈ ({{0}, wH} : Set (Set ℝ)), ∀ ξ : Fin 1 → ℝ,
      BvMLik (fun n => D.meanExt.Pξ n ξ) D.meanExt.LA
        (fun n ω => M.E.Z n M.E.η₀ (D.meanExt.noise n ξ ω)) (fun n => M.E.Γ n M.E.η₀) M.Uθ H₁) ∧
    -- `cor:reml`
    (∀ H₁ ∈ ({{0}, wH} : Set (Set ℝ)), ∀ ξ : Fin 1 → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × ℝ,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) M.Uθ H₁ S →
        AsymptoticStats.ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ (D.meanExt.noise n ξ ω)‖)) ∧
    -- `thm:genmle`(b), maximum likelihood
    (∀ H₁ ∈ ({{0}, wH} : Set (Set ℝ)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × ℝ,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ wH, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    -- `thm:genlan` (LAN at the truth), on the small-ball extension
    (LANAt Mx.E Mx.E.η₀ ∧ ScoreMoments Mx.E ∧ ScoreCLT Mx.E ∧ LamAt Mx.E Mx.E.η₀) ∧
    -- `thm:genmle`(a), one-step estimator
    (∀ η ∈ wH, ExpandsUnder Mx.E (oneStepEst Mx.E.sc (fun n _ => Mx.E.I n 0 0) (fun _ _ => 0) 0) η η ∧
      AttainsAt Mx.E (oneStepEst Mx.E.sc (fun n _ => Mx.E.I n 0 0) (fun _ _ => 0) 0) η) := by
  intro P M D Mx
  have hC2 : P.ScoreC2 := instLocal1_scoreC2 s γ' _ _
  have hD : Bornology.IsBounded (closedBall (0 : E1) 1) := isBounded_closedBall
  have hK : ∀ n : ℕ, 1 ≤ n + 1 := fun n => Nat.le_add_left 1 n
  have hKt : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hγd : ∀ a, 2 * P.γ a ≤ (1 : ℕ) := fun a => by show 2 * (0 : Fin 1 → ℝ) a ≤ (1 : ℕ); simp
  have hΘ : IsCompact wΘ ∧ Convex ℝ wΘ ∧ wΘ ⊆ P.U ∧ wΘ ∈ 𝓝 P.θ0 :=
    ⟨wΘ_compact, wΘ_convex, wΘ_U s γ' hs hγ', wΘ_nhds s γ' hs hγ'⟩
  have hinfo : InfoAss M := P.infoAss_unit_ret _ one_pos gridDesign1_injective rfl (wP_unit s γ' hs hγ') hK
  have hid : IdentAss M wH := P.identAss_ret _ one_pos gridDesign1_injective (wP_unit s γ' hs hγ') hK
    (wΘ_W s γ' hs hγ') (wP_scale s γ' hs hγ') (wΘ_T s γ' hs hγ') (wH_HR s γ' hs hγ') (isCompact_closedBall _ _)
    (convex_closedBall _ _) wH_zero wH_int
  have hH : wH ⊆ P.H' := fun η hη => (wH_HR s γ' hs hγ' hη).1
  have hHR : wH ⊆ ball P.η0 1 := fun η hη => (wH_HR s γ' hs hγ' hη).2
  have hnd : ¬ M.Dense := wM_not_dense s γ' hs hγ'
  have hiv : ∀ (U 𝒰 : ℕ → Set (Fin 1 → ℝ)) (H H₁ : Set ℝ), M.Dense → M.Equiv H →
      AllHyp M.E M.R U 𝒰 H H₁ → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × ℝ,
        MaxSel M.E.L (Pb M.E M.E.η₀) U H₁ S → M.O.etaConv H₁ S := fun _ _ _ _ h => absurd h hnd
  have hinfox : InfoAss Mx := P.infoAss_unit one_pos gridDesign1_injective rfl (wP_unit s γ' hs hγ') hK
  have hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ 0 ω) P.U := fun _ _ => continuousOn_const
  refine ⟨⟨hC2, hD, gridDesign1_mem, hK, hKt, hγd, hΘ, hinfo, hid, hH, hHR, wH_zero, rfl, hnd, hiv, hinfox, hD2c⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm_bvm_paper_F2 P one_pos gridDesign1_injective wΘ_compact wΘ_convex (wΘ_U s γ' hs hγ')
      (wΘ_nhds s γ' hs hγ') hC2 hD gridDesign1_mem hK hKt hγd hinfo hid hH hHR wH_zero
  · exact thm_bvm_reml_paper_F2 P one_pos gridDesign1_injective wΘ_compact wΘ_convex (wΘ_U s γ' hs hγ')
      (wΘ_nhds s γ' hs hγ') hC2 hD gridDesign1_mem hK hKt hγd hinfo D rfl hid hH hHR wH_zero
  · exact cor_reml_paper_F2 P one_pos gridDesign1_injective wΘ_compact wΘ_convex (wΘ_U s γ' hs hγ')
      (wΘ_nhds s γ' hs hγ') hC2 hD gridDesign1_mem hK hKt hγd hinfo D rfl hid hH hHR wH_zero
  · exact (genmle_paper_F4 P one_pos gridDesign1_injective wΘ_compact wΘ_convex (wΘ_U s γ' hs hγ')
      (wΘ_nhds s γ' hs hγ') hC2 hD gridDesign1_mem hK hKt hγd hiv hinfo hid hH hHR wH_zero).1
  · exact (genlan_paper_F P one_pos gridDesign1_injective wΘ hD gridDesign1_mem hK hKt hγd
      ⟨isCompact_closedBall _ _, convex_closedBall _ _, subset_rfl, hH⟩ hHR wH_zero hinfox).1
  · refine genmle_a_paper_F P one_pos gridDesign1_injective wΘ hD gridDesign1_mem hK hKt hγd
      ⟨isCompact_closedBall _ _, convex_closedBall _ _, subset_rfl, hH⟩ hHR wH_zero hinfox wH_zero hD2c
      (fun ε _ => ⟨0, Eventually.of_forall fun n => by simp⟩) (fun i j ε hε => ?_)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have he : {ω : EuclideanSpace ℝ (Fin (n + 1)) | ε ≤ |Mx.E.I n 0 0 i j - Mx.E.I n 0 0 i j|} = ∅ := by
      ext ω; simp [not_le.2 hε]
    exact (congrArg _ he).trans measure_empty |>.symm

end Witness

end MLEJets.Bridge
