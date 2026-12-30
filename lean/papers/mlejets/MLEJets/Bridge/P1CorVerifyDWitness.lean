import MLEJets.Bridge.P1QuidentBFinal
import MLEJets.Bridge.P1CorVerifyGridWitnessFull
import MLEJets.MaternWitness
import MLEJets.MaternConcrete
import MLEJets.LowerTestVec

/-!
# `cor:verify`(d): a witness (the theorem `cor_verify_d` is non-vacuous)

Paper: `supp_core/part1.tex`, `cor:verify`(d); `prop:quident`; `supp_core/part2.tex`, `ass:nlglobal`.

* `unitCube_interior_nonempty` (general): `[0,1]^d` has nonempty interior.
* `cubePt_fill` (general): the cube design `cubePt d n` (`n` distinct points of `[0,1]^d`) has fill distance
  `≤ √d n^{-1/d}` for `n ≥ 1`, in the pointwise form `∀ y ∈ D, ∃ i, dist (x_i) y ≤ C n^{-1/d}` used by
  `cor_verify_d`.
* `smℓ_zero_eq_matern`, `sm_slowVar`: `f₀ = (1+|ω|²)^{-s/2}` of the smooth family is the Matérn shape, hence slowly
  varying.
* `sm_sc`: the score of the smooth family is `s_τ ≡ 1`.
* `sm_rTh`: `r_ϑ ≡ e^{ϑ} - 1` (scale coordinate).
* **`cor_verify_d_witness`**: the smooth family `smFamily` (`τ` only, `γ_τ = 0`), `Θ = B̄(0,1/2)`, the cube design
  with `K_n = n`, any `Dset`, `O`: every hypothesis of `cor_verify_d` is discharged (`ass:nlglobal` included, with
  `c = e^{-1}`, `C = 0`), so `ass:info` and `ass:ident` hold.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.Taper MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The cube design (general) -/

/-- `[0,1]^d` has nonempty interior (it contains the ball of radius `1/2` about its centre). -/
lemma unitCube_interior_nonempty : (interior (unitCube d)).Nonempty := by
  set c : E := WithLp.toLp 2 (fun _ => 1 / 2)
  have hball : Metric.ball c (1 / 2) ⊆ unitCube d := fun y hy i => by
    have h := (norm_le_pi_norm (y - c).ofLp i).trans (by simpa using norm_le_norm_toLp (y - c).ofLp)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h' : |y.ofLp i - 1 / 2| < 1 / 2 := by
      have := h.trans_lt hy
      simpa [c, Real.norm_eq_abs] using this
    rw [abs_lt] at h'
    exact ⟨by linarith, by linarith⟩
  exact ⟨c, interior_maximal hball isOpen_ball (Metric.mem_ball_self (by norm_num))⟩

/-- **Fill distance of the cube design**: for `n ≥ 1` every `y ∈ [0,1]^d` is within `√d n^{-1/d}` of a point of
`cubePt d n`. -/
lemma cubePt_fill (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    ∀ y ∈ unitCube d, ∃ i, dist (cubePt d n i) y ≤ √(d : ℝ) * ((n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
  intro y hy
  obtain ⟨j, hj⟩ := exists_cubePt_near hd hn hy
  refine ⟨j, ?_⟩
  rw [dist_comm]
  refine hj.trans ?_
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_neg hnr.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (rpow_inv_le_two_cubeM hd hn)

/-! ### The smooth family (paper-specific) -/

section Witness

variable (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ')

lemma smℓ_zero_eq_matern (ω : E) : Real.exp (smℓ s γ' 0 0 ω) = maternDens 1 (s / 2) ω := by
  rw [maternDens, Real.rpow_def_of_pos (by positivity)]
  congr 1; simp [smℓ]; ring

/-- `ass:tr-density`(ii) for `f₀ = (1+|ω|²)^{-s/2}`. -/
lemma sm_slowVar :
    SlowVar fun ω : E => Real.exp ((smFamily s γ' hs hγ').ℓ (smFamily s γ' hs hγ').θ0
      (smFamily s γ' hs hγ').η0 ω) := by
  have h := (maternBoundaryDensity (d := d) (α := 1) (ν := s / 2) one_pos (by linarith)).slowVar
  have e : (fun ω : E => Real.exp ((smFamily s γ' hs hγ').ℓ (smFamily s γ' hs hγ').θ0
      (smFamily s γ' hs hγ').η0 ω)) = maternDens 1 (s / 2) := by
    funext ω; exact smℓ_zero_eq_matern s γ' ω
  rw [e]; exact h

lemma sm_sc (b : Fin 1) : (smFamily (d := d) s γ' hs hγ').sc b = fun _ => 1 := by
  funext ω
  rw [Subsingleton.elim b 0]
  simp [P1ScoreFamily.sc, smFamily]

lemma sm_γ (a : Fin 1) : (smFamily (d := d) s γ' hs hγ').γ a = 0 := rfl

lemma sm_rTh (θ : Fin 1 → ℝ) (ω : E) : (smFamily (d := d) s γ' hs hγ').rTh θ ω = Real.exp (θ 0) - 1 := by
  simp only [P1ScoreFamily.rTh]
  show Real.exp (smℓ s γ' θ 0 ω) / Real.exp (smℓ s γ' 0 0 ω) - 1 = _
  rw [smℓ_split s γ' θ 0 ω, Real.exp_add, mul_div_assoc, div_self (Real.exp_pos _).ne']
  simp

/-- The `ω`-gradient of `ℓ_{ϑ,η₀} = ϑ − (s/2)log(1+|ω|²)` (independent of `ϑ`). -/
noncomputable def smLωE (ω : E) : E →L[ℝ] ℝ :=
  (-(s / 2)) • ((1 + ‖ω‖ ^ 2)⁻¹ • (2 • innerSL ℝ ω))

lemma sm_hLdE (θ : Fin 1 → ℝ) (ω : E) :
    HasFDerivAt ((smFamily (d := d) s γ' hs hγ').ℓ θ (smFamily (d := d) s γ' hs hγ').η0) (smLωE s ω) ω := by
  have h1 : HasFDerivAt (fun ω : E => ‖ω‖ ^ 2) (2 • innerSL ℝ ω) ω := by
    simpa using (hasFDerivAt_id ω).norm_sq
  have h2 := (((h1.const_add 1).log (by positivity)).const_mul (-(s / 2))).const_add (θ 0)
  have e : (smFamily (d := d) s γ' hs hγ').ℓ θ (smFamily (d := d) s γ' hs hγ').η0 =
      fun x : E => θ 0 + -(s / 2) * Real.log (1 + ‖x‖ ^ 2) := by
    funext w'
    show smℓ s γ' θ 0 w' = _
    simp only [smℓ, zero_mul, add_zero]
    ring
  rw [e]; exact h2

/-- **`cor:verify`(d) is non-vacuous**: for the smooth family (`log f_τ = τ − (s/2)log(1+|ω|²)`, `s > d`, nuisance
`η w_{γ'}` held at `η₀ = 0`), `Θ = B̄(0,1/2)`, and the cube design (`K_n = n` distinct points of `[0,1]^d`, fill
distance `≤ √d n^{-1/d}`), every hypothesis of `cor_verify_d` holds, including `ass:nlglobal` (`r_ϑ ≡ e^ϑ - 1`,
`∫_{|ω|≤K} r_ϑ² ≥ e^{-1}ϑ²|B_K|`). Hence `ass:info` and `ass:ident`. -/
theorem cor_verify_d_witness [Nontrivial E] (hd : 1 ≤ d) (Dset : Set E)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin ((fun n : ℕ => n) n))) 1 ℝ) :
    InfoAss ((smFamily s γ' hs hγ').model (fun n => n) (cubePt d) (cubePt_injective (by omega))
        (closedBall 0 (1 / 2)) Dset O ((smFamily s γ' hs hγ').trG (fun n => n) (cubePt d) (cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klG (fun n => n) (cubePt d) (cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klM' (fun n => n) (cubePt d) (cubePt_injective (by omega)))) ∧
      HK ((smFamily s γ' hs hγ').model (fun n => n) (cubePt d) (cubePt_injective (by omega))
        (closedBall 0 (1 / 2)) Dset O ((smFamily s γ' hs hγ').trG (fun n => n) (cubePt d) (cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klG (fun n => n) (cubePt d) (cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klM' (fun n => n) (cubePt d) (cubePt_injective (by omega)))).R
        ((smFamily s γ' hs hγ').model (fun n => n) (cubePt d) (cubePt_injective (by omega))
        (closedBall 0 (1 / 2)) Dset O ((smFamily s γ' hs hγ').trG (fun n => n) (cubePt d) (cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klG (fun n => n) (cubePt d) (cubePt_injective (by omega)))
        ((smFamily s γ' hs hγ').klM' (fun n => n) (cubePt d) (cubePt_injective (by omega)))).Uθ := by
  have hd0 : 0 < d := by omega
  set P := smFamily (d := d) s γ' hs hγ' with hP
  have hγd : ∀ a, 2 * P.γ a ≤ d := fun a => by
    rw [hP, sm_γ]; simp
  have hΘU : closedBall (0 : Fin 1 → ℝ) (1 / 2) ⊆ P.U :=
    closedBall_subset_closedBall (by norm_num)
  have hθ0 : P.θ0 ∈ closedBall (0 : Fin 1 → ℝ) (1 / 2) := mem_closedBall_self (by norm_num)
  have hsc := sm_sc (d := d) s γ' hs hγ'
  have hdiff : ∀ b, Differentiable ℝ (P.sc b) := fun b => by
    rw [hP, hsc]; exact differentiable_const _
  have hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * R1.wP (P.γ b + 1) ω :=
    ⟨0, fun b ω => by rw [hP, hsc]; simp⟩
  have hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2 :=
    ⟨1, one_pos, Eventually.of_forall fun K' b => by rw [hP, hsc, sm_γ]; simp⟩
  have hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin 1 → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.sc b ω) ^ 2 :=
    ⟨1, one_pos, Eventually.of_forall fun K' v => by
      simp only [hP, hsc]; simp [smul_eq_mul, mul_comm]⟩
  have hLd : ∀ θ ∈ closedBall (0 : Fin 1 → ℝ) (1 / 2), ∀ ω : E, ω ≠ 0 →
      HasFDerivAt (P.ℓ θ P.η0) ((fun _ : Fin 1 → ℝ => smLωE (d := d) s) θ ω) ω :=
    fun θ _ ω _ => sm_hLdE s γ' hs hγ' θ ω
  have hLdiff : ∀ θ ∈ closedBall (0 : Fin 1 → ℝ) (1 / 2), ∀ ω : E, ω ≠ 0 →
      ‖(fun _ : Fin 1 → ℝ => smLωE (d := d) s) θ ω - (fun _ : Fin 1 → ℝ => smLωE (d := d) s) P.θ0 ω‖ ≤
        0 * ∑ a, |θ a - P.θ0 a| * (R1.wP (P.γ a) ω * R1.wP 1 ω) := fun θ _ ω _ => by simp
  have hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ closedBall (0 : Fin 1 → ℝ) (1 / 2),
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', R1.wP (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', P.rTh θ ω ^ 2 := by
    refine ⟨Real.exp (-1), Real.exp_pos _, 0, Eventually.of_forall fun K' θ hθ => ?_⟩
    have hθ' : |θ 0| ≤ 1 / 2 := by
      have := (norm_le_pi_norm θ 0).trans (by simpa [dist_eq_norm] using hθ)
      rw [Real.norm_eq_abs] at this; linarith
    have key := exp_sub_one_sq_ge hθ'
    have hr : ∀ ω : E, P.rTh θ ω = Real.exp (θ 0) - 1 := sm_rTh s γ' hs hγ' θ
    have hw : ∀ ω : E, R1.wP (P.γ 0) ω = 1 := fun ω => by
      simp [R1.wP, hP, sm_γ]
    simp only [hr, hw, Fin.sum_univ_one, setIntegral_const, smul_eq_mul, one_pow, mul_one]
    have hθ00 : P.θ0 0 = 0 := rfl
    rw [hθ00, sub_zero, sub_zero]
    have hv : 0 ≤ volume.real (closedBall (0 : E) K') := measureReal_nonneg
    have h := mul_le_mul_of_nonneg_right key hv
    have e2 : Real.exp (-1) = Real.exp (-2 * (1 / 2)) := by norm_num
    rw [e2]
    nlinarith [h, hv]
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i,
      dist (cubePt d n i) y ≤ √(d : ℝ) * (((fun n : ℕ => n) n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact cubePt_fill hd0 hn
  exact cor_verify_d P (cubePt_injective hd0) hd tendsto_id hγd hΘU hθ0 (sm_slowVar s γ' hs hγ') hdiff hgrad
    hbl hgr (fun _ : Fin 1 → ℝ => smLωE (d := d) s) hLd hLdiff hglob unitCube_bounded unitCube_interior_nonempty
    (fun n j => cubePt_mem j) hfill

end Witness

end MLEJets.Bridge
