import MLEJets.Bridge.BoundsSRaw_56a
import MLEJets.Bridge.BoundsSConv_56n

/-!
# `cor:boundsS`: the header and clause (b), for every model of `thm:lanS`

* `AssLanS_56a.header_56a`: the bound for `Δ_h⁻¹(T_h − ϑ₀ᶜ)` is `N(0,Γ⁻¹)`;
* `AssLanS_56a.raw_errors_56a`: the raw errors of `τ` and `β`;
* `AssLanS_56a.beta_known_56a`: `β` known;
* `AssLanS_56a.tau_known_56a`: raw `τ` known.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.Density
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {p d : ℕ}

/-- The information of `(τᶜ,θ)` when `β` is known: `Γ` without its last row and column. -/
def redG_56a (Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Γ.submatrix Fin.castSucc Fin.castSucc

lemma redG_posDef_56a {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (h : Γ.PosDef) : (redG_56a Γ).PosDef :=
  h.submatrix (Fin.castSucc_injective _)

/-- If `τ` is orthogonal to the other coordinates of the reduced `Γ` and `Γ_ττ = 1`, then `(Γ_red⁻¹)_ττ = 1`. -/
lemma redG_inv_tau_56a {k : ℕ} {G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hG : G.PosDef) (h0 : G 0 0 = 1)
    (hz : ∀ j, j ≠ 0 → G 0 j = 0) : G⁻¹ 0 0 = 1 := by
  have h1 : (G * G⁻¹) 0 0 = 1 := by
    rw [Matrix.mul_nonsing_inv _ (hG.isUnit.map Matrix.detMonoidHom)]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun j _ hj => by rw [hz j hj, zero_mul]) (by simp), h0, one_mul] at h1
  exact h1

theorem Bounds_56a.congr {k : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P P' : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
    {Q Q' : EuclideanSpace ℝ (Fin k) → ∀ n, Measure (Ω n)} [∀ w n, IsProbabilityMeasure (Q w n)]
    [∀ w n, IsProbabilityMeasure (Q' w n)] {G : Matrix (Fin k) (Fin k) ℝ}
    (h : Bounds_56a P' Q' G) (hP : P' = P) (hQ : Q' = Q) : Bounds_56a P Q G := by
  subst hP hQ; exact h

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {Dd : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}

/-- The embedding `w ↦ (w,0)` of `(τ,θ)` in `(τ,θ,β)`. -/
def embB_56a (p : ℕ) : Matrix (Fin (p + 2)) (Fin (p + 1)) ℝ :=
  (1 : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ).submatrix id Fin.castSucc

/-- `S = diag(−1,1,…,1)`. -/
def sgn_56a (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := diagonal (Fin.cons (-1) fun _ => 1)

lemma embB_conj_56a (Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) :
    (embB_56a p)ᵀ * Γ * embB_56a p = redG_56a Γ := by
  ext i j
  simp [embB_56a, redG_56a, Matrix.mul_apply, Matrix.one_apply]

lemma embB_mulVec_56a (w : Fin (p + 1) → ℝ) : embB_56a p *ᵥ w = Fin.snoc (α := fun _ => ℝ) w 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [embB_56a, Matrix.mulVec, dotProduct, Matrix.one_apply, (Fin.castSucc_ne_last _).symm]
  · simp [embB_56a, Matrix.mulVec, dotProduct, Matrix.one_apply]

lemma jetPt_snoc_56a (x₀ : Jet p) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) (w : Fin (p + 1) → ℝ) (b : ℝ) :
    jetPt_56a x₀ h Δ n (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) w b)) =
      (x₀.1 + Δ n 0 * w 0 + 2 * (Δ n (Fin.last (p + 1)) * b) * Real.log (1 / h n),
        fun j => x₀.2.1 j + Δ n j.succ.castSucc * w j.succ, x₀.2.2 + Δ n (Fin.last (p + 1)) * b) := by
  have e0 : (Fin.snoc (α := fun _ => ℝ) w b : Fin (p + 2) → ℝ) 0 = w 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  have ej : ∀ j : Fin p, (Fin.snoc (α := fun _ => ℝ) w b : Fin (p + 2) → ℝ) j.castSucc.succ = w j.succ := fun j => by
    rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
  have el : (Fin.snoc (α := fun _ => ℝ) w b : Fin (p + 2) → ℝ) (Fin.last p).succ = b := by
    rw [Fin.succ_last, Fin.snoc_last]
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
  · simp [jetPt_56a, cent, jetOf, ofJet, e0, el]
  · simp [jetPt_56a, cent, jetOf, ofJet, ej]
  · simp [jetPt_56a, cent, jetOf, ofJet, el]

/-- The directions of the submodel "raw `τ` known": `w ↦ (−s w_0, w_1, …, w_p, r w_0)`. -/
def rayB_56a (p : ℕ) (s r : ℝ) : Matrix (Fin (p + 2)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i k => Fin.snoc (α := fun _ => ℝ)
    (fun c : Fin (p + 1) => if c = k then (Fin.cons (-s) (fun _ => 1) : Fin (p + 1) → ℝ) c else 0) (if k = 0 then r else 0) i

lemma rayB_mulVec_56a (s r : ℝ) (w : Fin (p + 1) → ℝ) : rayB_56a p s r *ᵥ w =
    Fin.snoc (α := fun _ => ℝ) (fun c => (Fin.cons (-s) (fun _ => 1) : Fin (p + 1) → ℝ) c * w c) (r * w 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [rayB_56a, Matrix.mulVec, dotProduct]
  · simp [rayB_56a, Matrix.mulVec, dotProduct]

lemma rayB_one_zero_56a : rayB_56a p 1 0 = embB_56a p * sgn_56a p := by
  ext i k
  rw [sgn_56a, Matrix.mul_diagonal]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [rayB_56a, embB_56a, Matrix.one_apply, (Fin.castSucc_ne_last _).symm]
  · by_cases hj : j = k
    · subst hj; simp [rayB_56a, embB_56a, Matrix.one_apply]
    · simp [rayB_56a, embB_56a, Matrix.one_apply, hj]

lemma rayB_tendsto_56a {s r : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 1)) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => rayB_56a p (s n) (r n)) atTop (𝓝 (embB_56a p * sgn_56a p)) := by
  rw [← rayB_one_zero_56a]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [rayB_56a, Matrix.of_apply, Fin.snoc_last]
    split_ifs
    · exact hr
    · exact tendsto_const_nhds
  · simp only [rayB_56a, Matrix.of_apply, Fin.snoc_castSucc]
    split_ifs
    · refine Fin.cases ?_ (fun c => ?_) j
      · simpa using hs.neg
      · simp
    · exact tendsto_const_nhds

lemma sgn_sq_56a : sgn_56a p * sgn_56a p = 1 := by
  rw [sgn_56a, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  refine Fin.cases ?_ (fun c => ?_) i <;> simp

lemma sgn_transpose_56a : (sgn_56a p)ᵀ = sgn_56a p := diagonal_transpose _

lemma sgn_conj_inv_56a (G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    (sgn_56a p * G * sgn_56a p)⁻¹ 0 0 = G⁻¹ 0 0 := by
  have hs : (sgn_56a p)⁻¹ = sgn_56a p := inv_eq_right_inv sgn_sq_56a
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hs, sgn_56a, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp

lemma sgn_conj_posDef_56a {G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hG : G.PosDef) :
    (sgn_56a p * G * sgn_56a p).PosDef := by
  have hu : IsUnit (sgn_56a p) := IsUnit.of_mul_eq_one _ sgn_sq_56a
  have h1 := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu (x := G)).2 hG
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, sgn_transpose_56a] at h1

namespace AssLanS_56a

variable (H : AssLanS_56a L x₀ U γ Dd N h m Γ)

include H

/-- The bounds in the submodels `u = B_nw`, in terms of the raw jets `x w n = ϑ(B_nw)`. -/
theorem submodel_jet_56a {k : ℕ} {B : ℕ → Matrix (Fin (p + 2)) (Fin k) ℝ} {B0 : Matrix (Fin (p + 2)) (Fin k) ℝ}
    (hB : Tendsto B atTop (𝓝 B0)) (hpd : (B0ᵀ * Γ * B0).PosDef) {x : EuclideanSpace ℝ (Fin k) → ℕ → Jet p}
    (hx : ∀ w n, jetPt_56a x₀ h (centDelta Dd L x₀ h) n (WithLp.toLp 2 (B n *ᵥ w.ofLp)) = x w n) :
    Bounds_56a (fun n => jetLaw_56a L h m n x₀) (fun (w : EuclideanSpace ℝ (Fin k)) n => jetLaw_56a L h m n (x w n))
      (B0ᵀ * Γ * B0) := by
  refine (H.submodel hB hpd).congr (funext fun n => ?_) (funext fun w => funext fun n => ?_)
  · show jetLaw_56a L h m n (jetPt_56a x₀ h (centDelta Dd L x₀ h) n 0) = _
    rw [H.jetPt_zero]
  · show jetLaw_56a L h m n (jetPt_56a x₀ h (centDelta Dd L x₀ h) n (WithLp.toLp 2 (B n *ᵥ w.ofLp))) = _
    rw [hx]

/-- **Header of `cor:boundsS`**: the bound for `Δ_h⁻¹(T_h − ϑ₀ᶜ)` is `N(0,Γ⁻¹)`. Convolution theorem: every regular
estimator has limit law `N(0,Γ⁻¹) ∗ M` (`convolution_unknown`, no nuisance); local asymptotic minimax: every estimator,
every bowl-shaped l.s.c. loss; squared error of linear combinations. -/
theorem header_56a :
    Bounds_56a (fun n => jetLaw_56a L h m n x₀)
      (fun (u : EuclideanSpace ℝ (Fin (p + 2))) n => jetLaw_56a L h m n (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u)) Γ := by
  have h1 := H.submodel_jet_56a (B := fun _ => 1) (B0 := 1) tendsto_const_nhds
    (by rw [transpose_one, one_mul, mul_one]; exact H.posDef)
    (x := fun u n => jetPt_56a x₀ h (centDelta Dd L x₀ h) n u) (fun w n => by rw [one_mulVec])
  rw [transpose_one, one_mul, mul_one] at h1
  exact ⟨fun T Lm _ hreg => convolution_unknown (assHS_zero H.E H.F H.logScale) H.isOpen H.convex H.mem H.dim N h m
    H.h_pos H.h_le H.inj H.h_lim H.D_meas H.D_bdd H.D_pos H.D_null H.grid H.growth H.limit H.posDef 0 (Set.mem_univ _)
    T Lm hreg, h1.2⟩

/-- **`cor:boundsS`(b), raw errors.** `ϑ̂ = (τ̂,θ̂,β̂)` is any estimator whose normalised centred error has the limit
`N(0,Γ⁻¹)` of the bound at the truth `ϑ(u)` (`u = 0`: the truth is `ϑ₀`). With `L = log(1/h)`:
the raw errors satisfy `τ̂−τ = (τ̂ᶜ−τᶜ) + 2(β̂−β)L`; `(τ̂−τ)/(2LΔ_ββ)` and `(β̂−β)/Δ_ββ` have the same nondegenerate limit
`N(0,(Γ⁻¹)_ββ)`, their difference tends to `0` in probability and the pair converges to `(W,W)`; the first term is
negligible. -/
theorem raw_errors_56a (u : P3Vec (p + 2)) (est : ∀ n, EuclideanSpace ℝ (Fin (N n)) → Jet p)
    (hest : TendstoInDistribution (fun n y => centErr_56a x₀ h (centDelta Dd L x₀ h) n (est n y) - u) atTop id
      (fun n => jetLaw_56a L h m n (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u)) (multivariateGaussian 0 Γ⁻¹)) :
    let P := fun n => jetLaw_56a L h m n (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u)
    let τ := fun n => (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u).1
    let β := fun n => (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u).2.2
    let Δβ := fun n => centDelta Dd L x₀ h n (Fin.last (p + 1))
    let Δτ := fun n => centDelta Dd L x₀ h n 0
    let vβ := Γ⁻¹ (Fin.last (p + 1)) (Fin.last (p + 1))
    -- the limit variances are positive
    (0 < vβ ∧ 0 < Γ⁻¹ 0 0) ∧
    -- the same limit for the normalised raw errors of `τ` and `β`; perfect correlation
    TendstoInDistribution (fun n y => ((est n y).1 - τ n) / (2 * Real.log (1 / h n) * Δβ n)) atTop id P
      (gaussianReal 0 vβ.toNNReal) ∧
    TendstoInDistribution (fun n y => ((est n y).2.2 - β n) / Δβ n) atTop id P (gaussianReal 0 vβ.toNNReal) ∧
    ConvP P (fun n y => ((est n y).1 - τ n) / (2 * Real.log (1 / h n) * Δβ n) - ((est n y).2.2 - β n) / Δβ n) ∧
    TendstoInDistribution (fun n y => (WithLp.toLp 2 ![((est n y).1 - τ n) / (2 * Real.log (1 / h n) * Δβ n),
      ((est n y).2.2 - β n) / Δβ n] : EuclideanSpace ℝ (Fin 2))) atTop (fun w : ℝ => WithLp.toLp 2 ![w, w]) P
      (gaussianReal 0 vβ.toNNReal) ∧
    -- the centred part is negligible at the scale `h^{d/2}log(1/h)`
    ConvP P (fun n y => ((est n y).1 - τ n - 2 * ((est n y).2.2 - β n) * Real.log (1 / h n)) /
      (h n ^ ((d : ℝ) / 2) * Real.log (1 / h n))) ∧
    -- `τ̂ − 2(β̂−β)log(1/h)` (`β` known) and `β̂ − (τ̂−τ)/(2log(1/h))` (`τ` known) attain the rates below
    TendstoInDistribution (fun n y => ((est n y).1 - 2 * ((est n y).2.2 - β n) * Real.log (1 / h n) - τ n) / Δτ n)
      atTop id P (gaussianReal 0 (Γ⁻¹ 0 0).toNNReal) ∧
    TendstoInDistribution (fun n y => ((est n y).2.2 - ((est n y).1 - τ n) / (2 * Real.log (1 / h n)) - β n) /
      (Δτ n / (2 * Real.log (1 / h n)))) atTop id P (gaussianReal 0 (Γ⁻¹ 0 0).toNNReal) := by
  intro P τ β Δβ Δτ vβ
  have hinv := H.posDef.inv
  have hℓ := tendsto_log_inv_atTop H.h_pos H.h_lim
  have hΔ := H.delta_pos
  set T : ∀ n, EuclideanSpace ℝ (Fin (N n)) → EuclideanSpace ℝ (Fin (p + 2)) := fun n y =>
    centErr_56a x₀ h (centDelta Dd L x₀ h) n (est n y) - u with hTd
  -- the raw errors in terms of `T`
  have e0 : ∀ n y, Δτ n * T n y 0 = (est n y).1 - τ n - 2 * ((est n y).2.2 - β n) * Real.log (1 / h n) := by
    intro n y
    have h1 := congrArg (fun v : P3Vec (p + 2) => v 0) (centErr_jetPt_56a x₀ h n (hΔ n) u)
    simp only [centErr_tau_56a] at h1
    show Δτ n * (centErr_56a x₀ h (centDelta Dd L x₀ h) n (est n y) 0 - u 0) = _
    rw [centErr_tau_56a, ← h1, ← sub_div, mul_div_cancel₀ _ (hΔ n 0).ne']
    ring
  have ej : ∀ n y, Δβ n * T n y (Fin.last (p + 1)) = (est n y).2.2 - β n := by
    intro n y
    have h1 := congrArg (fun v : P3Vec (p + 2) => v (Fin.last (p + 1))) (centErr_jetPt_56a x₀ h n (hΔ n) u)
    simp only [centErr_beta_56a] at h1
    show Δβ n * (centErr_56a x₀ h (centDelta Dd L x₀ h) n (est n y) (Fin.last (p + 1)) - u (Fin.last (p + 1))) = _
    rw [centErr_beta_56a, ← h1, ← sub_div, mul_div_cancel₀ _ (hΔ n _).ne']
    ring
  have ex : ∀ n y, Δτ n * T n y 0 + 2 * Real.log (1 / h n) * (Δβ n * T n y (Fin.last (p + 1))) = (est n y).1 - τ n := by
    intro n y; rw [e0, ej]; ring
  have ej' : ∀ n y, T n y (Fin.last (p + 1)) = ((est n y).2.2 - β n) / Δβ n := fun n y => by
    rw [← ej, mul_div_cancel_left₀ _ (hΔ n _).ne']
  obtain ⟨r1, r2, r3⟩ := raw_abs_56a hinv.posSemidef hest 0 (Fin.last (p + 1)) hℓ (fun n => hΔ n (Fin.last (p + 1)))
    H.ratio_bdd
  have hj := coord_lim_56a hinv.posSemidef hest (Fin.last (p + 1))
  have h0 := coord_lim_56a hinv.posSemidef hest 0
  have r1' : ConvP P (fun n y => (Δτ n * T n y 0 + 2 * Real.log (1 / h n) * (Δβ n * T n y (Fin.last (p + 1)))) /
      (2 * Real.log (1 / h n) * Δβ n) - T n y (Fin.last (p + 1))) := r1
  have r2' : TendstoInDistribution (fun n y => (Δτ n * T n y 0 + 2 * Real.log (1 / h n) *
      (Δβ n * T n y (Fin.last (p + 1)))) / (2 * Real.log (1 / h n) * Δβ n)) atTop id P (gaussianReal 0 vβ.toNNReal) := r2
  have r3' : TendstoInDistribution (fun n y => (WithLp.toLp 2 ![(Δτ n * T n y 0 + 2 * Real.log (1 / h n) *
      (Δβ n * T n y (Fin.last (p + 1)))) / (2 * Real.log (1 / h n) * Δβ n), T n y (Fin.last (p + 1))] :
      EuclideanSpace ℝ (Fin 2))) atTop (fun w : ℝ => WithLp.toLp 2 ![w, w]) P (gaussianReal 0 vβ.toNNReal) := r3
  have hj' : TendstoInDistribution (fun n y => T n y (Fin.last (p + 1))) atTop id P (gaussianReal 0 vβ.toNNReal) := hj
  have h0' : TendstoInDistribution (fun n y => T n y 0) atTop id P (gaussianReal 0 (Γ⁻¹ 0 0).toNNReal) := h0
  simp only [ex] at r1' r2' r3'
  simp only [ej'] at r1' r3' hj'
  refine ⟨⟨hinv.diag_pos, hinv.diag_pos⟩, r2', hj', r1', r3', ?_, ?_, ?_⟩
  · -- negligible
    obtain ⟨K, hK⟩ := H.ratio_bdd
    obtain ⟨c, C, hc, hC, hb⟩ := centDelta_beta_bounds_56a H.E H.F H.isOpen H.mem H.logScale H.dim H.h_pos H.h_le
      H.D_pos H.growth
    have hz : Tendsto (fun n => Δτ n / (h n ^ ((d : ℝ) / 2) * Real.log (1 / h n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => K * C / Real.log (1 / h n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hℓ
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
      have hr : 0 < h n ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (H.h_pos n) _
      have h2 := hK n
      have h3 : 0 < Δτ n := hΔ n 0
      have h4 : 0 < Δβ n := hΔ n _
      rw [abs_of_pos (div_pos (hΔ n 0) (hΔ n _)), div_le_iff₀ (hΔ n _)] at h2
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK n)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← div_div]
      refine div_le_div_of_nonneg_right ?_ hn.le
      rw [div_le_iff₀ hr, mul_assoc]
      exact h2.trans (mul_le_mul_of_nonneg_left (hb n).2 hK0)
    refine ((ConvP.of_tendsto (P := P) hz).mul_bddP (bddP_of_tendstoInDistribution h0')).congr_abs
      (Eventually.of_forall fun n => ae_of_all _ fun y => ?_)
    congr 1
    rw [← e0]
    ring
  · have e : (fun n (y : EuclideanSpace ℝ (Fin (N n))) => T n y 0) = fun n y =>
        ((est n y).1 - 2 * ((est n y).2.2 - β n) * Real.log (1 / h n) - τ n) / Δτ n := by
      funext n y
      rw [eq_div_iff (hΔ n 0).ne', mul_comm, e0]
      ring
    rw [← e]
    exact h0'
  · have h1 := h0'.continuous_comp (continuous_neg (G := ℝ))
    have h2 : TendstoInDistribution (fun n y => -(T n y 0)) atTop id P (gaussianReal 0 (Γ⁻¹ 0 0).toNNReal) := by
      refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
      have h3 := h1.tendsto
      have e : (((gaussianReal 0 (Γ⁻¹ 0 0).toNNReal).map ((fun x : ℝ => -x) ∘ id)).toProbabilityMeasure) =
          (((gaussianReal 0 (Γ⁻¹ 0 0).toNNReal).map id).toProbabilityMeasure) := by
        apply Subtype.ext
        show Measure.map (fun x : ℝ => -x) _ = Measure.map id _
        rw [Measure.map_id, gaussianReal_map_neg, neg_zero]
      rw [← e]
      exact h3
    refine TendstoInDistribution.congr_ev_56a h2 (fun n => ?_) (Eventually.of_forall fun n => rfl) ?_
    · have e : (fun y => ((est n y).2.2 - ((est n y).1 - τ n) / (2 * Real.log (1 / h n)) - β n) /
          (Δτ n / (2 * Real.log (1 / h n)))) = fun y => (Δβ n * T n y (Fin.last (p + 1)) - (Δτ n * T n y 0 +
          2 * Real.log (1 / h n) * (Δβ n * T n y (Fin.last (p + 1)))) / (2 * Real.log (1 / h n))) /
          (Δτ n / (2 * Real.log (1 / h n))) := by
        funext y
        rw [ex, ej]
        ring
      rw [e]
      have m0 := h0.forall_aemeasurable n
      have mj := hj.forall_aemeasurable n
      exact ((mj.const_mul _).sub (((m0.const_mul _).add ((mj.const_mul _).const_mul _)).div_const _)).div_const _
    · filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
      funext y
      have h3 : 0 < Δτ n := hΔ n 0
      rw [eq_div_iff (by positivity)]
      have := e0 n y
      field_simp
      linarith

/-- **`cor:boundsS`(b), `β` known.** The submodel `(τ,θ)`, `β = β₀`: the convolution and minimax bounds hold with
information `Γ_red` (`Γ` without the row and column of `β`); for every estimator `t` of `τ` the normalised squared
error has the lower bound `(Γ_red⁻¹)_ττ`, i.e. variance `Δ_ττ²(Γ_red⁻¹)_ττ`, which is
`(2/n)(Γ_red⁻¹)_ττ{1+o(1)}`, and `(Γ_red⁻¹)_ττ = 1` if `τ` is asymptotically orthogonal to `θ`. -/
theorem beta_known_56a :
    let x := fun (w : EuclideanSpace ℝ (Fin (p + 1))) (n : ℕ) => ((x₀.1 + centDelta Dd L x₀ h n 0 * w 0,
      fun j => x₀.2.1 j + centDelta Dd L x₀ h n j.succ.castSucc * w j.succ, x₀.2.2) : Jet p)
    Bounds_56a (fun n => jetLaw_56a L h m n x₀) (fun (w : EuclideanSpace ℝ (Fin (p + 1))) n => jetLaw_56a L h m n (x w n))
      (redG_56a Γ) ∧
    (∀ t : ∀ n, EuclideanSpace ℝ (Fin (N n)) → ℝ, (∀ n, AEMeasurable (t n) (jetLaw_56a L h m n x₀)) →
      ENNReal.ofReal ((redG_56a Γ)⁻¹ 0 0) ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin (p + 1))),
        liminf (fun n => I.sup fun w => ∫⁻ y, ENNReal.ofReal (((t n y - (x w n).1) / centDelta Dd L x₀ h n 0) ^ 2)
          ∂(jetLaw_56a L h m n (x w n))) atTop) ∧
    0 < (redG_56a Γ)⁻¹ 0 0 ∧
    Tendsto (fun n => centDelta Dd L x₀ h n 0 ^ 2 * (redG_56a Γ)⁻¹ 0 0 / (2 / (N n : ℝ) * (redG_56a Γ)⁻¹ 0 0))
      atTop (𝓝 1) ∧
    ((∀ j : Fin p, Γ 0 j.succ.castSucc = 0) → (redG_56a Γ)⁻¹ 0 0 = 1) := by
  intro x
  have hred := redG_posDef_56a H.posDef
  have h1 := H.submodel_jet_56a (B := fun _ => embB_56a p) (B0 := embB_56a p) tendsto_const_nhds
    (by rw [embB_conj_56a]; exact hred) (x := x) (fun w n => by
      rw [embB_mulVec_56a, jetPt_snoc_56a]
      simp [x])
  rw [embB_conj_56a] at h1
  refine ⟨h1, fun t ht => ?_, hred.inv.diag_pos, ?_, fun hz => ?_⟩
  · have h2 := h1.2.2 (EuclideanSpace.single 0 1) (fun n y => (t n y - x₀.1) / centDelta Dd L x₀ h n 0)
      (fun n => ((ht n).sub_const _).div_const _)
    have e : (EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ)).ofLp ⬝ᵥ (redG_56a Γ)⁻¹ *ᵥ
        (EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ)).ofLp = (redG_56a Γ)⁻¹ 0 0 := by simp
    rw [e] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1; funext I; congr 1; funext n; congr 1; funext w; congr 1; funext y
    congr 2
    have hΔ := H.delta_pos n 0
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, x]
    field_simp
    ring
  · have h2 := H.count.2.div_const 2
    rw [div_self two_ne_zero] at h2
    refine h2.congr' ?_
    filter_upwards [H.count.2.eventually (lt_mem_nhds two_pos)] with n hn
    have hN : (N n : ℝ) ≠ 0 := by rintro h0; rw [h0, zero_mul] at hn; exact lt_irrefl _ hn
    have hv := (hred.inv.diag_pos (i := 0)).ne'
    field_simp
  · refine redG_inv_tau_56a hred H.gamma_tau fun j hj => ?_
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact hz i

/-- **`cor:boundsS`(b), raw `τ` known.** The submodel `(β,θ)` with the raw `τ = τ₀`,
`β = β₀ + δ_nw_β`, `δ_n = Δ_ττ/(2log(1/h))`: the convolution and minimax bounds hold with information
`SΓ_redS`, `S = diag(−1,1,…,1)`; for every estimator `t` of `β` the squared error normalised by `δ_n²` has the lower
bound `(Γ_red⁻¹)_ττ > 0` (`= 1` if `τ` is asymptotically orthogonal to `θ`, in particular without `θ`), and
`n(log n)²δ_n² → d²/2`: the rate is `n^{-1/2}/log n`. -/
theorem tau_known_56a :
    let δ := fun n => centDelta Dd L x₀ h n 0 / (2 * Real.log (1 / h n))
    let x := fun (w : EuclideanSpace ℝ (Fin (p + 1))) (n : ℕ) => ((x₀.1,
      fun j => x₀.2.1 j + centDelta Dd L x₀ h n j.succ.castSucc * w j.succ, x₀.2.2 + δ n * w 0) : Jet p)
    Bounds_56a (fun n => jetLaw_56a L h m n x₀) (fun (w : EuclideanSpace ℝ (Fin (p + 1))) n => jetLaw_56a L h m n (x w n))
      (sgn_56a p * redG_56a Γ * sgn_56a p) ∧
    (∀ t : ∀ n, EuclideanSpace ℝ (Fin (N n)) → ℝ, (∀ n, AEMeasurable (t n) (jetLaw_56a L h m n x₀)) →
      ENNReal.ofReal ((redG_56a Γ)⁻¹ 0 0) ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin (p + 1))),
        liminf (fun n => I.sup fun w => ∫⁻ y, ENNReal.ofReal (((t n y - (x w n).2.2) / δ n) ^ 2)
          ∂(jetLaw_56a L h m n (x w n))) atTop) ∧
    Tendsto (fun n => (N n : ℝ) * Real.log (N n) ^ 2 * δ n ^ 2) atTop (𝓝 ((d : ℝ) ^ 2 / 2)) := by
  intro δ x
  have hred := redG_posDef_56a H.posDef
  have hℓ := tendsto_log_inv_atTop H.h_pos H.h_lim
  have hΔ := H.delta_pos
  set s : ℕ → ℝ := fun n => 2 * Real.log (1 / h n) * δ n / centDelta Dd L x₀ h n 0
  set r : ℕ → ℝ := fun n => δ n / centDelta Dd L x₀ h n (Fin.last (p + 1))
  have hs : Tendsto s atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
    have := hΔ n 0
    simp only [s, δ]
    field_simp
  have hr : Tendsto r atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := H.ratio_bdd
    have h1 : Tendsto (fun n => K / (2 * Real.log (1 / h n))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hℓ.const_mul_atTop two_pos)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
    have e : r n = centDelta Dd L x₀ h n 0 / centDelta Dd L x₀ h n (Fin.last (p + 1)) / (2 * Real.log (1 / h n)) := by
      simp only [r, δ]; rw [div_right_comm]
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.log (1 / h n))]
    exact div_le_div_of_nonneg_right (hK n) (by positivity)
  have hconj : (embB_56a p * sgn_56a p)ᵀ * Γ * (embB_56a p * sgn_56a p) = sgn_56a p * redG_56a Γ * sgn_56a p := by
    rw [← embB_conj_56a, transpose_mul, sgn_transpose_56a]
    simp only [Matrix.mul_assoc]
  have h1 := H.submodel_jet_56a (B := fun n => rayB_56a p (s n) (r n)) (rayB_tendsto_56a hs hr)
    (by rw [hconj]; exact sgn_conj_posDef_56a hred) (x := x) (fun w n => by
      have h0 := (hΔ n 0).ne'
      have hb := (hΔ n (Fin.last (p + 1))).ne'
      rw [rayB_mulVec_56a, jetPt_snoc_56a]
      refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
      · simp only [x, s, r, Fin.cons_zero]
        field_simp
        ring
      · simp [x]
      · simp only [x, r]
        field_simp)
  rw [hconj] at h1
  refine ⟨h1, fun t ht => ?_, H.order_beta⟩
  have h2 := h1.2.2 (EuclideanSpace.single 0 1) (fun n y => (t n y - x₀.2.2) / δ n)
    (fun n => ((ht n).sub_const _).div_const _)
  have e : (EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ)).ofLp ⬝ᵥ (sgn_56a p * redG_56a Γ * sgn_56a p)⁻¹ *ᵥ
      (EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ)).ofLp = (redG_56a Γ)⁻¹ 0 0 := by
    rw [← sgn_conj_inv_56a]; simp
  rw [e] at h2
  refine h2.trans (le_of_eq ?_)
  refine iSup_congr fun I => liminf_congr ?_
  filter_upwards [hℓ.eventually_gt_atTop 0] with n hn
  congr 1; funext w; congr 1; funext y
  congr 2
  have hδ : 0 < δ n := div_pos (hΔ n 0) (by positivity)
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, x]
  field_simp
  ring

end AssLanS_56a

end MLEJets.Bridge
