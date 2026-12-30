import MLEJets.Bridge.CorOneStepMaternBox_54a

/-!
# The one step in raw coordinates: guard, pilot and exact-information step

supp. `part3.tex` l.833–835: the one step "is written in the centred coordinates …; as a Fisher-scoring step is
invariant under affine reparametrisations, it may be computed in the raw coordinates `(τ, θ, β)`, and the centring,
which involves the unknown `β₀`, enters only the analysis." This file makes the three ingredients theorems:

* **`pilot_raw_d4_54c`**: the clause-(a) pilot `centPilotRaw5bFB_52r … (rawLinkD4_52r a_r β₀ h)` read in raw coordinates
  `cent β₀ h (ϑ₀ᶜ + Δũ)` is `rawD4_52r a_r x`, `x` the clamped companion estimate; its range coordinate is the
  clause-(b) statistic `α̃² = a_r − x₁/(x₂x₀)` (`rawD4_range_54c`).
* **The exact-information step is affine-invariant.** `cMat_54c p h` is the matrix of the linear part
  `v ↦ ofJet (centLin h v)` of the centring (`ofJet_cent_54c`, `det = 1`).
  - `fisher_step_reparam_54c`: `A (AᵀIA)⁻¹ Aᵀ g = I⁻¹ g` for invertible `A` (any `I`, both sides `0` if `I` is singular).
  - `deriv_dir_54c`, **`score_chain_54c`**, **`info_chain_54c`**: if the stage-`n` log-likelihood of the concrete
    Gaussian model (`P3CovData.toModel`) factors near `u` through the raw coordinates,
    `logLik(u') = ℓ(raw(u'))`, `raw(u') = ofJet(cent β₀ h (ϑ₀ᶜ + Δu'))` (which is how the centred models are built:
    `fθ = exp ∘ L ∘ cent β₀ h`), then the centred score and exact information are `Aᵀ∇ℓ` and `AᵀI_rawA`
    (after the local scale `Δ`), `A = cMat_54c`, `I_raw = E[∇ℓ∇ℓᵀ]`.
  - **`onestep_raw_54c`**: for any `IsOneStep` estimator whose `Î` and score satisfy these chain rules, the raw
    estimate `cent β₀ h (ϑ₀ᶜ + ΔT)` is the raw pilot plus `I_raw⁻¹∇ℓ_raw` (on the step event; the raw pilot otherwise).
  - **`onestep_exact_raw_54c`**: the combination for the exact information `Î = I_n(ũ, η*)`: the one step computed in
    centred coordinates equals the raw Fisher-scoring step, which reads neither `β₀` nor the local scale.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory Matrix
open GaussianLean.Skeleton MLEJets.Partials19b Microergodic

set_option autoImplicit false

noncomputable section

namespace MLEJets.Bridge.RawR54c

open MLEJets.Bridge MLEJets.Bridge.RawPilotR52r

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

/-! ### The guard -/

/-- Auxiliary statement. -/
theorem guard_raw_54c {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (n : ℕ) (raw : Jet p) :
    scaledV Δ (ofJet x₀) n (uncent_52r x₀.2.2 (h n) raw) ∈
      centCalU hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm n ↔ raw ∈ U := by
  unfold centCalU
  simp only [Set.mem_ofPred_eq]
  have : (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n
      (scaledV Δ (ofJet x₀) n (uncent_52r x₀.2.2 (h n) raw)) = uncent_52r x₀.2.2 (h n) raw := by
    unfold P3FoldModelN.pt
    ext b
    simp only [PiLp.add_apply, scaledV]
    have hb := (hΔ n b).ne'
    show (ofJet x₀).ofLp b + Δ n b * ((Δ n b)⁻¹ * ((uncent_52r x₀.2.2 (h n) raw).ofLp b - (ofJet x₀).ofLp b)) = _
    field_simp
    ring
  rw [this, cent_uncent_52r]

/-! ### The pilot -/

/-- The local scale is undone by `ϑ₀ + Δ·`. -/
lemma add_scaledV_54c {q : ℕ} (Δ : ℕ → Fin q → ℝ) (ϑ0 : P3Vec q) (n : ℕ) (hΔ : ∀ b, 0 < Δ n b) (v : P3Vec q) :
    ϑ0 + WithLp.toLp 2 (fun b => Δ n b * (scaledV Δ ϑ0 n v).ofLp b) = v := by
  ext b
  simp only [PiLp.add_apply, scaledV]
  have hb := (hΔ b).ne'
  show ϑ0.ofLp b + Δ n b * ((Δ n b)⁻¹ * (v.ofLp b - ϑ0.ofLp b)) = v.ofLp b
  field_simp
  ring

/-- **The clause-(a) pilot in raw coordinates** (`d = 4`, `ν` unknown): the raw reading
`cent β₀ h (ϑ₀ᶜ + Δũ)` of the pilot `ũ = centPilotRaw5bFB_52r … (rawLinkD4_52r a_r β₀ h)` of
`matern_d4_companion5b_alpha2_scalar_box_54a` is `rawD4_52r a_r x` with `x` the clamped companion estimate
`gnStep(clampB(lo, hi, b₀, ratioPilot_η))`; in particular its range coordinate is the statistic
`α̃² = a_r − x₁/(x₂x₀)` of the clause-(b) theorems `closedform_a1_d4_unknown_anyref_{ev,log}_54c`. -/
theorem pilot_raw_d4_54c {τ₀ a₀ β₀ : ℝ} (N : ℕ → ℕ) (Δ : ℕ → Fin (1 + 2) → ℝ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Lc K₀ cc : ℝ) (χ : Freq d → ℝ) (b : Fin (1 + 1) → Freq d → ℝ)
    (bβ : ℝ → Fin (1 + 1) → Freq d → ℝ) (η lo hi b₀ ar : ℝ) (n : ℕ) (hΔ : ∀ a, 0 < Δ n a)
    (ω : ∀ n, Fin (N n) → ℝ) :
    cent β₀ (h n) (ofJet (matX0 τ₀ a₀ β₀) + WithLp.toLp 2 (fun a => Δ n a *
        (centPilotRaw5bFB_52r (matX0 τ₀ a₀ β₀) N Δ h m Lc K₀ cc χ b bβ η lo hi b₀ (rawLinkD4_52r ar β₀ h)
          n ω).ofLp a)) =
      rawD4_52r ar (C5b.gnStep (gridDes h N m Lc K₀ cc χ b) bβ n
        (C5b.clampB lo hi b₀ (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ b) η n (ω n))) (ω n)) := by
  unfold centPilotRaw5bFB_52r pilotRaw5bFB_52r
  rw [add_scaledV_54c _ _ _ hΔ]
  exact cent_rawLinkD4_52r ar β₀ h n _

/-- … and its range coordinate is `a_r − x₁/(x₂x₀)`. -/
theorem pilot_raw_d4_range_54c {τ₀ a₀ β₀ : ℝ} (N : ℕ → ℕ) (Δ : ℕ → Fin (1 + 2) → ℝ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Lc K₀ cc : ℝ) (χ : Freq d → ℝ) (b : Fin (1 + 1) → Freq d → ℝ)
    (bβ : ℝ → Fin (1 + 1) → Freq d → ℝ) (η lo hi b₀ ar : ℝ) (n : ℕ) (hΔ : ∀ a, 0 < Δ n a)
    (ω : ∀ n, Fin (N n) → ℝ) :
    (cent β₀ (h n) (ofJet (matX0 τ₀ a₀ β₀) + WithLp.toLp 2 (fun a => Δ n a *
        (centPilotRaw5bFB_52r (matX0 τ₀ a₀ β₀) N Δ h m Lc K₀ cc χ b bβ η lo hi b₀ (rawLinkD4_52r ar β₀ h)
          n ω).ofLp a))).2.1 0 =
      ar - C5b.gnStep (gridDes h N m Lc K₀ cc χ b) bβ n
          (C5b.clampB lo hi b₀ (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ b) η n (ω n))) (ω n) 1 /
        (C5b.gnStep (gridDes h N m Lc K₀ cc χ b) bβ n
          (C5b.clampB lo hi b₀ (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ b) η n (ω n))) (ω n) 2 *
         C5b.gnStep (gridDes h N m Lc K₀ cc χ b) bβ n
          (C5b.clampB lo hi b₀ (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ b) η n (ω n))) (ω n) 0) := by
  rw [pilot_raw_d4_54c N Δ h m Lc K₀ cc χ b bβ η lo hi b₀ ar n hΔ ω]
  rfl

/-! ### The linear part of the centring as a matrix -/

/-- The matrix of `v ↦ ofJet (centLin h v)`: `1 + 2log(1/h) E_{0,β}`. -/
def cMat_54c (p : ℕ) (h : ℝ) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ :=
  1 + Matrix.single 0 (Fin.last (p + 1)) (2 * Real.log (1 / h))

/-- **The centring is affine with linear part `cMat_54c`** in the coordinates `ofJet`. -/
theorem ofJet_cent_54c (β₀ h : ℝ) (v : P3Vec (p + 2)) :
    (ofJet (cent β₀ h v)).ofLp = (ofJet (cent β₀ h 0)).ofLp + cMat_54c p h *ᵥ v.ofLp := by
  funext i
  rw [cMat_54c, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [ofJet, cent, jetOf]
    ring
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ofJet, cent, jetOf]
    · simp [ofJet, cent, jetOf, Fin.succ_ne_zero]

theorem cMat_det_54c (h : ℝ) : (cMat_54c p h).det = 1 := by
  have hT : (cMat_54c p h).BlockTriangular id := by
    intro i j hij
    simp only [cMat_54c, Matrix.add_apply, Matrix.single_apply]
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    have h0 : ¬ (0 = i ∧ Fin.last (p + 1) = j) := fun ⟨e, _⟩ => by
      subst e; exact Fin.not_lt_zero _ hij
    simp only [Matrix.one_apply_ne hne, h0, ite_false, add_zero]
  rw [Matrix.det_of_isUpperTriangular hT]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [cMat_54c, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
  have : ¬ (0 = i ∧ Fin.last (p + 1) = i) := fun ⟨e1, e2⟩ => by
    rw [← e2] at e1; exact (Fin.last_pos).ne e1
  simp [this]

lemma cMat_isUnit_54c (h : ℝ) : IsUnit (cMat_54c p h).det := by
  rw [cMat_det_54c]; exact isUnit_one

/-! ### Fisher scoring is equivariant under invertible linear reparametrisations -/

/-- **`A (AᵀIA)⁻¹ Aᵀg = I⁻¹g`** for invertible `A` (any `I`: if `I` is singular both sides are `0`). -/
theorem fisher_step_reparam_54c {q : ℕ} (A I : Matrix (Fin q) (Fin q) ℝ) (g : Fin q → ℝ) (hA : IsUnit A.det) :
    A *ᵥ ((Aᵀ * I * A)⁻¹ *ᵥ (Aᵀ *ᵥ g)) = I⁻¹ *ᵥ g := by
  have hAt : IsUnit Aᵀ.det := Matrix.isUnit_det_transpose A hA
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc A * (A⁻¹ * (I⁻¹ * Aᵀ⁻¹)) * Aᵀ = (A * A⁻¹) * I⁻¹ * (Aᵀ⁻¹ * Aᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = I⁻¹ := by
        rw [Matrix.mul_nonsing_inv A hA, Matrix.nonsing_inv_mul Aᵀ hAt, Matrix.one_mul, Matrix.mul_one]

/-! ### The step in raw coordinates -/

/-- `Δ ⊙ (ΔIΔ)⁻¹s = I⁻¹(Δ⁻¹ ⊙ s)` for `Δ > 0`. -/
lemma step_unscale_54c {q : ℕ} (Δ : Fin q → ℝ) (hΔ : ∀ a, 0 < Δ a) (I : Matrix (Fin q) (Fin q) ℝ)
    (s : Fin q → ℝ) :
    (fun b => Δ b * ((P3norm Δ I)⁻¹ *ᵥ s) b) = I⁻¹ *ᵥ (fun a => (Δ a)⁻¹ * s a) := by
  have hDi : (Matrix.diagonal Δ)⁻¹ = Matrix.diagonal fun a => (Δ a)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun a => (Δ a)⁻¹ * Δ a) = fun _ => (1 : ℝ) := funext fun a => inv_mul_cancel₀ (hΔ a).ne'
    rw [this, Matrix.diagonal_one]
  have hDu : IsUnit (Matrix.diagonal Δ).det := by
    rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun a _ => hΔ a).ne'.isUnit
  have e1 : (fun b => Δ b * ((P3norm Δ I)⁻¹ *ᵥ s) b) = Matrix.diagonal Δ *ᵥ ((P3norm Δ I)⁻¹ *ᵥ s) := by
    funext b; rw [Matrix.mulVec_diagonal]
  have e2 : (fun a => (Δ a)⁻¹ * s a) = (Matrix.diagonal Δ)⁻¹ *ᵥ s := by
    rw [hDi]; funext a; rw [Matrix.mulVec_diagonal]
  rw [e1, e2, P3norm, P3diag, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDu, Matrix.one_mul]

open Classical in
/-- **The one step in raw coordinates.** For any `IsOneStep` estimator `T` of a Part 3 model with `q = p + 2`, if at
`(n, ω)` the information `Î` and the score are the raw ones read through the linear part `A = cMat_54c` of the
centring (`Î = AᵀI_rawA`, `Δ⁻¹ ⊙ score = Aᵀg_raw`: the chain rule), then in the raw coordinates
`ofJet ∘ cent β₀ h` the estimate is the raw pilot plus the raw Fisher-scoring increment `I_raw⁻¹g_raw` (on the step
event; the raw pilot otherwise). Neither `β₀` nor the local scale `Δ` enters the increment. -/
theorem onestep_raw_54c (M : P3Model (p + 2) r) {ηs : P3Vec r} {calU : ℕ → Set (P3Vec (p + 2))}
    {ut : ℕ → M.Ω → P3Vec (p + 2)} {Ihat : ℕ → M.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    {T : ℕ → M.Ω → P3Vec (p + 2)} (hT : M.IsOneStep ηs calU ut Ihat T)
    (β₀ hn : ℝ) (ϑ0 : P3Vec (p + 2)) (n : ℕ) (ω : M.Ω) (hΔ : ∀ a, 0 < M.Δ n a)
    (Iraw : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (graw : Fin (p + 2) → ℝ)
    (hI : Ihat n ω = (cMat_54c p hn)ᵀ * Iraw * cMat_54c p hn)
    (hg : (fun a => (M.Δ n a)⁻¹ * (M.score n (ut n ω) ηs ω).ofLp a) = (cMat_54c p hn)ᵀ *ᵥ graw) :
    (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * (T n ω).ofLp b)))).ofLp =
      if ut n ω ∈ calU n ∧ (Ihat n ω).det ≠ 0 then
        (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * (ut n ω).ofLp b)))).ofLp + Iraw⁻¹ *ᵥ graw
      else (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * (ut n ω).ofLp b)))).ofLp := by
  rw [hT n ω]
  split_ifs with hev
  · set s := M.score n (ut n ω) ηs ω
    have hstep := step_unscale_54c (M.Δ n) hΔ (Ihat n ω) s.ofLp
    have hv : ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * (ut n ω + P3act (P3norm (M.Δ n) (Ihat n ω))⁻¹ s).ofLp b) =
        (ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * (ut n ω).ofLp b)) +
          WithLp.toLp 2 ((Ihat n ω)⁻¹ *ᵥ (fun a => (M.Δ n a)⁻¹ * s.ofLp a)) := by
      rw [← hstep]
      ext b
      simp only [PiLp.add_apply, P3act_apply]
      show ϑ0.ofLp b + M.Δ n b * ((ut n ω).ofLp b + ∑ j, _ * s j) = _
      simp only [Matrix.mulVec, dotProduct]
      ring
    rw [hv, ofJet_cent_54c, ofJet_cent_54c β₀ hn (ϑ0 + _), WithLp.ofLp_add, Matrix.mulVec_add,
      WithLp.ofLp_toLp, hg, hI, fisher_step_reparam_54c _ _ _ (cMat_isUnit_54c hn), add_assoc]
  · rfl

/-! ### The chain rule for the score and the exact information of the concrete Gaussian model -/

/-- A linear functional on `ℝ^q` in coordinates. -/
lemma clm_apply_eq_sum_54c {q : ℕ} (Lf : (Fin q → ℝ) →L[ℝ] ℝ) (w : Fin q → ℝ) :
    Lf w = ∑ i, w i * Lf (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (w i) = w i • (Pi.single i (1 : ℝ) : Fin q → ℝ) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [this, map_smul, smul_eq_mul]

/-- **Directional derivatives through the raw coordinates**: if `F` factors near `u` as `ℓ ∘ raw`,
`raw(u') = ofJet(cent β₀ h (ϑ₀ + Δu'))`, with `ℓ` differentiable at `raw(u)`, then
`∂_{u_a}F(u) = Δ_a (Aᵀ∇ℓ)_a`, `A = cMat_54c`. -/
theorem deriv_dir_54c (F : P3Vec (p + 2) → ℝ) (ℓ : (Fin (p + 2) → ℝ) → ℝ) (β₀ hn : ℝ) (ϑ0 : P3Vec (p + 2))
    (Δ : Fin (p + 2) → ℝ) (u : P3Vec (p + 2))
    (hloc : ∀ᶠ u' in 𝓝 u, F u' = ℓ (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => Δ b * u'.ofLp b)))).ofLp)
    (hℓ : DifferentiableAt ℝ ℓ (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => Δ b * u.ofLp b)))).ofLp)
    (a : Fin (p + 2)) :
    deriv (fun t : ℝ => F (u + t • EuclideanSpace.single a 1)) 0 =
      Δ a * ((cMat_54c p hn)ᵀ *ᵥ (fun i => fderiv ℝ ℓ
        (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => Δ b * u.ofLp b)))).ofLp (Pi.single i 1))) a := by
  set x := (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => Δ b * u.ofLp b)))).ofLp with hx
  set w : Fin (p + 2) → ℝ := cMat_54c p hn *ᵥ Pi.single a (Δ a) with hw
  -- the raw coordinates along the line
  have hline : ∀ t : ℝ, (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2
      (fun b => Δ b * (u + t • EuclideanSpace.single a 1).ofLp b)))).ofLp = x + t • w := by
    intro t
    rw [hx, ofJet_cent_54c, ofJet_cent_54c β₀ hn (ϑ0 + _), add_assoc, hw, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_add]
    congr 2
    funext b
    simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Pi.smul_apply]
    by_cases hb : b = a
    · subst hb; simp; ring
    · simp [hb]
  have hc : Tendsto (fun t : ℝ => u + t • (EuclideanSpace.single a 1 : P3Vec (p + 2))) (𝓝 0) (𝓝 u) := by
    have : Continuous fun t : ℝ => u + t • (EuclideanSpace.single a 1 : P3Vec (p + 2)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  have hev : (fun t : ℝ => F (u + t • EuclideanSpace.single a 1)) =ᶠ[𝓝 0] fun t => ℓ (x + t • w) :=
    (hc.eventually hloc).mono fun t ht => by dsimp only; rw [ht, hline]
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hℓ' : HasFDerivAt ℓ (fderiv ℝ ℓ x) (x + (0 : ℝ) • w) := by simpa using hℓ.hasFDerivAt
  rw [show (fun t : ℝ => ℓ (x + t • w)) = ℓ ∘ (fun t : ℝ => x + t • w) from rfl,
    (hℓ'.comp_hasDerivAt (0 : ℝ) hd).deriv, clm_apply_eq_sum_54c]
  simp only [hw, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

/-- **The score chain rule** for the concrete Gaussian model `P3CovData.toModel`: if the stage-`n` log-likelihood of the
data `ω n` factors near `u` through the raw coordinates as `ℓ ∘ raw`, then `Δ⁻¹ ⊙ score = Aᵀ∇ℓ(raw u)`. -/
theorem score_chain_54c (D : P3CovData (p + 2) r) (A : P3Atoms (p + 2) r D.N) (n : ℕ) (u : P3Vec (p + 2))
    (η : P3Vec r) (ω : D.Ω) (β₀ hn : ℝ) (ϑ0 : P3Vec (p + 2)) (ℓ : (Fin (p + 2) → ℝ) → ℝ)
    (hloc : ∀ᶠ u' in 𝓝 u, D.logLikY n u' η (WithLp.toLp 2 (ω n)) =
      ℓ (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u'.ofLp b)))).ofLp)
    (hℓ : DifferentiableAt ℝ ℓ (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u.ofLp b)))).ofLp)
    (hΔ : ∀ a, 0 < D.Δ n a) :
    (fun a => (D.Δ n a)⁻¹ * ((D.toModel A).score n u η ω).ofLp a) =
      (cMat_54c p hn)ᵀ *ᵥ (fun i => fderiv ℝ ℓ
        (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u.ofLp b)))).ofLp (Pi.single i 1)) := by
  funext a
  show (D.Δ n a)⁻¹ * deriv (fun t : ℝ => D.logLikY n (u + t • EuclideanSpace.single a 1) η
    (WithLp.toLp 2 (ω n))) 0 = _
  rw [deriv_dir_54c (fun u' => D.logLikY n u' η (WithLp.toLp 2 (ω n))) ℓ β₀ hn ϑ0 (D.Δ n) u hloc hℓ a,
    ← mul_assoc, inv_mul_cancel₀ (hΔ a).ne', one_mul]

/-- **The exact-information chain rule** for `P3CovData.toModel`: if for every data vector `y` the log-likelihood
factors near `u` through the raw coordinates as `ℓ y ∘ raw`, `ℓ y` differentiable at `raw u`, and the products of the
raw scores are integrable, then the exact information at `u` is `AᵀI_rawA`, `I_raw = E_u[∇ℓ ∇ℓᵀ]` (the raw Fisher
information). -/
theorem info_chain_54c (D : P3CovData (p + 2) r) (A : P3Atoms (p + 2) r D.N) (n : ℕ) (u : P3Vec (p + 2))
    (η : P3Vec r) (β₀ hn : ℝ) (ϑ0 : P3Vec (p + 2))
    (ℓ : EuclideanSpace ℝ (Fin (D.N n)) → (Fin (p + 2) → ℝ) → ℝ)
    (hloc : ∀ y, ∀ᶠ u' in 𝓝 u, D.logLikY n u' η y =
      ℓ y (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u'.ofLp b)))).ofLp)
    (hℓ : ∀ y, DifferentiableAt ℝ (ℓ y)
      (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u.ofLp b)))).ofLp)
    (hint : ∀ i j, Integrable (fun y => fderiv ℝ (ℓ y)
        (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u.ofLp b)))).ofLp (Pi.single i 1) *
      fderiv ℝ (ℓ y) (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u.ofLp b)))).ofLp
        (Pi.single j 1)) (multivariateGaussian 0 (D.Sig n u η)))
    (hΔ : ∀ a, 0 < D.Δ n a) :
    (D.toModel A).Info n u η = (cMat_54c p hn)ᵀ * (Matrix.of fun i j => ∫ y, fderiv ℝ (ℓ y)
        (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u.ofLp b)))).ofLp (Pi.single i 1) *
      fderiv ℝ (ℓ y) (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u.ofLp b)))).ofLp
        (Pi.single j 1) ∂(multivariateGaussian 0 (D.Sig n u η))) * cMat_54c p hn := by
  set x := (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u.ofLp b)))).ofLp with hx
  set G : EuclideanSpace ℝ (Fin (D.N n)) → Fin (p + 2) → ℝ := fun y i => fderiv ℝ (ℓ y) x (Pi.single i 1)
    with hG
  set C := cMat_54c p hn
  have hder : ∀ y a, deriv (fun t : ℝ => D.logLikY n (u + t • EuclideanSpace.single a 1) η y) 0 =
      D.Δ n a * ∑ i, C i a * G y i := fun y a => by
    rw [deriv_dir_54c (fun u' => D.logLikY n u' η y) (ℓ y) β₀ hn ϑ0 (D.Δ n) u (hloc y) (hℓ y) a]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rfl
  ext a b
  show D.infoU n u η a b / (D.Δ n a * D.Δ n b) = _
  unfold P3CovData.infoU
  simp only [Matrix.of_apply, hder]
  have hab : D.Δ n a * D.Δ n b ≠ 0 := mul_ne_zero (hΔ a).ne' (hΔ b).ne'
  have e : ∀ y, D.Δ n a * (∑ i, C i a * G y i) * (D.Δ n b * ∑ j, C j b * G y j) =
      (D.Δ n a * D.Δ n b) * ∑ i, ∑ j, C i a * C j b * (G y i * G y j) := fun y => by
    have h4 : ∀ (A B S1 S2 : ℝ), A * S1 * (B * S2) = A * B * (S1 * S2) := fun _ _ _ _ => by ring
    rw [h4, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [e]
  rw [integral_const_mul, mul_div_cancel_left₀ _ hab]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

open Classical in
/-- **The exact-information one step is the raw Fisher-scoring step** (supp. l.833–835). For the concrete Gaussian
model and `Î = I_n(ũ, η*)` (the exact information at the pilot), under the factorisation of the log-likelihood through
the raw coordinates (as for the centred models, `f = exp ∘ L ∘ cent β₀ h`), the raw estimate
`ofJet(cent β₀ h (ϑ₀ᶜ + ΔT))` is the raw pilot plus `I_raw⁻¹∇ℓ_raw`, both computed at the raw pilot from the data and
the raw likelihood alone (on the step event; the raw pilot otherwise). -/
theorem onestep_exact_raw_54c (D : P3CovData (p + 2) r) (A : P3Atoms (p + 2) r D.N) {ηs : P3Vec r}
    {calU : ℕ → Set (P3Vec (p + 2))} {ut T : ℕ → D.Ω → P3Vec (p + 2)}
    (hT : (D.toModel A).IsOneStep ηs calU ut (fun n ω => (D.toModel A).Info n (ut n ω) ηs) T)
    (β₀ hn : ℝ) (ϑ0 : P3Vec (p + 2)) (n : ℕ) (ω : D.Ω) (hΔ : ∀ a, 0 < D.Δ n a)
    (ℓ : EuclideanSpace ℝ (Fin (D.N n)) → (Fin (p + 2) → ℝ) → ℝ)
    (hloc : ∀ y, ∀ᶠ u' in 𝓝 (ut n ω), D.logLikY n u' ηs y =
      ℓ y (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * u'.ofLp b)))).ofLp)
    (hℓ : ∀ y, DifferentiableAt ℝ (ℓ y)
      (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (ut n ω).ofLp b)))).ofLp)
    (hint : ∀ i j, Integrable (fun y => fderiv ℝ (ℓ y)
        (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (ut n ω).ofLp b)))).ofLp (Pi.single i 1) *
      fderiv ℝ (ℓ y) (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (ut n ω).ofLp b)))).ofLp
        (Pi.single j 1)) (multivariateGaussian 0 (D.Sig n (ut n ω) ηs))) :
    (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (T n ω).ofLp b)))).ofLp =
      if ut n ω ∈ calU n ∧ ((D.toModel A).Info n (ut n ω) ηs).det ≠ 0 then
        (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (ut n ω).ofLp b)))).ofLp +
          (Matrix.of fun i j => ∫ y, fderiv ℝ (ℓ y)
            (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (ut n ω).ofLp b)))).ofLp
              (Pi.single i 1) *
            fderiv ℝ (ℓ y) (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (ut n ω).ofLp b)))).ofLp
              (Pi.single j 1) ∂(multivariateGaussian 0 (D.Sig n (ut n ω) ηs)))⁻¹ *ᵥ
          (fun i => fderiv ℝ (ℓ (WithLp.toLp 2 (ω n)))
            (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (ut n ω).ofLp b)))).ofLp
              (Pi.single i 1))
      else (ofJet (cent β₀ hn (ϑ0 + WithLp.toLp 2 (fun b => D.Δ n b * (ut n ω).ofLp b)))).ofLp :=
  onestep_raw_54c (D.toModel A) hT β₀ hn ϑ0 n ω hΔ _ _
    (info_chain_54c D A n (ut n ω) ηs β₀ hn ϑ0 ℓ hloc hℓ hint hΔ)
    (score_chain_54c D A n (ut n ω) ηs ω β₀ hn ϑ0 (ℓ (WithLp.toLp 2 (ω n))) (hloc _) (hℓ _) hΔ)

/-! ### Clause (b) on the probability space of clause (a) -/

section stage

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The stage-`n` data of the unclipped centred model of clause (a) have the companion law** `N(0, D.S f n)`,
`D = gridDes h N m L K₀ c χ b` (any basis field `b`, which `S` does not read), `f = centFC L η₀ x₀`: the clause-(b)
theorems apply on the probability space `P_{ϑ₀,η₀}` of clause (a) with `ξₙ(ω) = ω n`. -/
theorem hasLaw_stage_centU_54c {J : ℕ} (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {b b' : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR : ℝ}
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ b) b) (centFC L η0 x₀) μ e β γc γR)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) (n : ℕ) :
    HasLaw (fun ω : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((gridDes h N m Lc K₀ cc χ b').n n))))
      (multivariateGaussian 0 ((gridDes h N m Lc K₀ cc χ b').S (centFC L η0 x₀) n))
      (((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0) := by
  set C := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have hS : M.toFoldCov.Sig n 0 η0 = (gridDes M.h M.N M.m Lc K₀ cc χ b).S (centFC L η0 x₀) n :=
    P3FoldModelN.sig_eq_gridDes' (centSlice_fθ_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) Ms n η0
  have h1 : C.Sig n 0 C.η0 = M.toFoldCov.Sig n 0 η0 :=
    (centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0
      (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η0)).trans
      (centNuisCov_Sig hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0)
  exact P3CovData.hasLaw_stage_of_sig C A n (h1.trans hS)

end stage

end MLEJets.Bridge.RawR54c
