import MLEJets.Bridge.P1ScoreLocalF
import GaussianLean.Calculus.ConvexRetract

/-!
# Part 1: the extension of a `P1ScoreLocal` that equals the family near a whole compact convex `Θ`

`P1ScoreLocal.extend` (`MLEJets.Bridge.P1ScoreLocal`) uses a retraction that is the identity only on a small ball
`B(ϑ₀,r)` (`exists_localRetract`), so `thm:genmle` could only be stated for `Θ ⊆ B̄(ϑ₀,r/2)`. Here the retraction is a
parameter:
* `P1ScoreLocal.RetData`: an open convex bounded `W ∋ ϑ₀` and a `C²` map `φ` of `ℝ^q` into `U` with `φ = id` on `W`;
* `RetData.extend`: the `P1ScoreFamily` `ℓ̃(θ,η) = ℓ(φθ, πη)` with `U = W`, `H' = H' ∩ B(η₀,R)`, equal to the family
  with its derivatives on `W × H'_R` (`RetData.ℓe_eq`, `Dℓe_eq`, `D2ℓe_eq`); proofs as for `P1ScoreLocal.extend`;
* `P1ScoreLocal.exists_retData`: for a compact convex `Θ ⊆ U` containing `ϑ₀` (the paper's `Θ` of `ass:ident`: a
  compact box with `ϑ₀` in its interior, inside the neighbourhood `U` of `ass:score`) such data exist with
  `W = thickening δ Θ` (`GaussianLean.exists_thickening_retract`), hence with a margin `ε` around `Θ` inside `W`;
  `P1ScoreLocal.retΘ` chooses them.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean Metric GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal

/-- **Retraction data for the extension**: an open convex bounded `W ∋ ϑ₀` and a `C²` map `φ` into `U`, `φ = id` on
`W`. -/
structure RetData (P : P1ScoreLocal q N d) where
  W : Set (Fin q → ℝ)
  φ : (Fin q → ℝ) → (Fin q → ℝ)
  RU : ℝ
  W_open : IsOpen W
  W_convex : Convex ℝ W
  θ0_mem : P.θ0 ∈ W
  W_bd : ∀ θ ∈ W, ‖θ - P.θ0‖ ≤ RU
  smooth : ContDiff ℝ 2 φ
  id_on : ∀ x ∈ W, φ x = x
  mem : ∀ x, φ x ∈ P.U

namespace RetData

variable {P : P1ScoreLocal q N d} (D : P.RetData)

lemma φ_id {x : Fin q → ℝ} (hx : x ∈ D.W) : D.φ x = x := D.id_on x hx

lemma W_sub {x : Fin q → ℝ} (hx : x ∈ D.W) : x ∈ P.U := D.φ_id hx ▸ D.mem x

lemma φ_eventually {x : Fin q → ℝ} (hx : x ∈ D.W) : D.φ =ᶠ[𝓝 x] id :=
  Filter.mem_of_superset (D.W_open.mem_nhds hx) fun _ hy => D.φ_id hy

lemma fderiv_φ {x : Fin q → ℝ} (hx : x ∈ D.W) :
    fderiv ℝ D.φ x = ContinuousLinearMap.id ℝ _ := by
  rw [(D.φ_eventually hx).fderiv_eq, fderiv_id]

lemma φ_diff (x : Fin q → ℝ) : HasFDerivAt D.φ (fderiv ℝ D.φ x) x :=
  ((D.smooth.differentiable (by norm_num)) x).hasFDerivAt

variable (R : ℝ)

/-- `ℓ̃(θ,η) = ℓ(φθ, πη)`. -/
noncomputable def ℓe (θ : Fin q → ℝ) (η : N) (ω : E) : ℝ := P.ℓ (D.φ θ) (P.proj R η) ω

/-- `∂_θℓ̃`. -/
noncomputable def Dℓe (θ : Fin q → ℝ) (η : N) (ω : E) : (Fin q → ℝ) →L[ℝ] ℝ :=
  (P.Dℓ (D.φ θ) (P.proj R η) ω).comp (fderiv ℝ D.φ θ)

/-- `∂_θ∂_{θ_a}ℓ̃`. -/
noncomputable def D2ℓe (a : Fin q) (θ : Fin q → ℝ) (η : N) (ω : E) : (Fin q → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fun t => D.Dℓe R t η ω (Pi.single a 1)) θ

variable (hR : 0 < R)
include hR

lemma d1e (θ : Fin q → ℝ) (η : N) (ω : E) : HasFDerivAt (fun t => D.ℓe R t η ω) (D.Dℓe R θ η ω) θ :=
  (P.d1 _ (D.mem θ) _ (P.proj_mem R hR η) ω).comp θ (D.φ_diff θ)

lemma Dℓe_single (θ : Fin q → ℝ) (η : N) (ω : E) (a : Fin q) :
    D.Dℓe R θ η ω (Pi.single a 1) =
      ∑ c, fderiv ℝ D.φ θ (Pi.single a 1) c * P.Dℓ (D.φ θ) (P.proj R η) ω (Pi.single c 1) := by
  rw [Dℓe, ContinuousLinearMap.comp_apply, clm_apply_eq_sum]

lemma d2e (a : Fin q) (θ : Fin q → ℝ) (η : N) (ω : E) :
    HasFDerivAt (fun t => D.Dℓe R t η ω (Pi.single a 1)) (D.D2ℓe R a θ η ω) θ := by
  refine DifferentiableAt.hasFDerivAt ?_
  simp_rw [D.Dℓe_single R hR]
  refine DifferentiableAt.fun_sum fun c _ => DifferentiableAt.mul ?_ ?_
  · have hv : Differentiable ℝ fun t => fderiv ℝ D.φ t (Pi.single a 1) :=
      ((D.smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
        (differentiable_const _)
    exact (differentiableAt_apply c _).comp θ (hv θ)
  · exact (P.d2 c _ (D.mem θ) _ (P.proj_mem R hR η) ω).differentiableAt.comp θ (D.φ_diff θ).differentiableAt

/-- On `B(ϑ₀,r) × H'_R` the extension is the family. -/
lemma ℓe_eq {θ : Fin q → ℝ} (hθ : θ ∈ D.W) {η : N} (hη : η ∈ P.HR R) (ω : E) :
    D.ℓe R θ η ω = P.ℓ θ η ω := by rw [ℓe, D.φ_id hθ, P.proj_id R hη]

lemma Dℓe_eq {θ : Fin q → ℝ} (hθ : θ ∈ D.W) {η : N} (hη : η ∈ P.HR R) (ω : E) :
    D.Dℓe R θ η ω = P.Dℓ θ η ω := by
  rw [Dℓe, D.fderiv_φ hθ, D.φ_id hθ, P.proj_id R hη]; rfl

lemma D2ℓe_eq {θ : Fin q → ℝ} (hθ : θ ∈ D.W) {η : N} (hη : η ∈ P.HR R) (a : Fin q) (ω : E) :
    D.D2ℓe R a θ η ω = P.D2ℓ a θ η ω := by
  have hev : (fun t => D.Dℓe R t η ω (Pi.single a 1)) =ᶠ[𝓝 θ] fun t => P.Dℓ t η ω (Pi.single a 1) :=
    Filter.mem_of_superset (D.W_open.mem_nhds hθ) fun t ht => by
      simp only [mem_ofPred_eq]; rw [D.Dℓe_eq R hR ht hη]
  rw [D2ℓe, hev.fderiv_eq, (P.d2 a θ (D.W_sub hθ) η hη.1 ω).fderiv]

lemma locDome (θ : Fin q → ℝ) (η : N) : ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Metric.ball θ ε, ∀ ω,
    Real.exp (D.ℓe R t η ω) ≤ K * (1 + ‖ω‖) ^ (-P.s) ∧ ∀ a, |D.Dℓe R t η ω (Pi.single a 1)| ≤ K := by
  obtain ⟨ε₁, hε₁, K₁, hK₁⟩ := P.locDom _ (D.mem θ) _ (P.proj_mem R hR η)
  have hc := D.smooth.continuous
  have hcd := D.smooth.continuous_fderiv (by norm_num)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.1 hc θ ε₁ hε₁
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.1 hcd θ 1 one_pos
  set B := ‖fderiv ℝ D.φ θ‖ + 1
  have hB0 : 0 ≤ B := by simp only [B]; positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max K₁ (q * (B * K₁)), fun t ht ω => ⟨?_, fun a => ?_⟩⟩
  · have hφt : D.φ t ∈ ball (D.φ θ) ε₁ := h1 t (lt_of_lt_of_le ht (min_le_left _ _))
    exact (hK₁ _ hφt ω).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hφt : D.φ t ∈ ball (D.φ θ) ε₁ := h1 t (lt_of_lt_of_le ht (min_le_left _ _))
    have hB : ‖fderiv ℝ D.φ t‖ ≤ B := by
      have := h2 t (lt_of_lt_of_le ht (min_le_right _ _))
      rw [dist_eq_norm] at this
      have := norm_le_insert' (fderiv ℝ D.φ t) (fderiv ℝ D.φ θ)
      simp only [B]; linarith [norm_sub_norm_le (fderiv ℝ D.φ t) (fderiv ℝ D.φ θ)]
    have hv : ∀ c, |fderiv ℝ D.φ t (Pi.single a 1) c| ≤ B := fun c => by
      calc |fderiv ℝ D.φ t (Pi.single a 1) c| ≤ ‖fderiv ℝ D.φ t (Pi.single a 1)‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ D.φ t (Pi.single a 1)) c
        _ ≤ ‖fderiv ℝ D.φ t‖ * ‖(Pi.single a 1 : Fin q → ℝ)‖ := (fderiv ℝ D.φ t).le_opNorm _
        _ ≤ B * 1 := by
            refine mul_le_mul hB ?_ (norm_nonneg _) hB0
            rw [Pi.norm_single, norm_one]
        _ = B := mul_one B
    rw [D.Dℓe_single R hR]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (le_max_right _ _)
    calc ∑ c, |fderiv ℝ D.φ t (Pi.single a 1) c * P.Dℓ (D.φ t) (P.proj R η) ω (Pi.single c 1)|
        ≤ ∑ _c : Fin q, B * K₁ := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]
          exact mul_le_mul (hv c) ((hK₁ _ hφt ω).2 c) (abs_nonneg _) hB0
      _ = q * (B * K₁) := by simp

/-- **The extension of `P` along the retraction data `D`** (see the module docstring): `U = W`, `H' = H' ∩ B(η₀,R)`. -/
noncomputable def extend : P1ScoreFamily q N d where
  ℓ := D.ℓe R
  Dℓ := D.Dℓe R
  D2ℓ := D.D2ℓe R
  Dηℓ θ η ω := P.Dηℓ θ η ω
  DηDℓ a θ η ω := P.DηDℓ a θ η ω
  θ0 := P.θ0
  η0 := P.η0
  s := P.s
  γ := P.γ
  γ' := P.γ'
  U := D.W
  H' := P.HR R
  Cℓ := P.Cℓ
  RU := D.RU
  RH := R
  s_gt := P.s_gt
  γ_nonneg := P.γ_nonneg
  γ'_gt := P.γ'_gt
  U_convex := D.W_convex
  H'_convex := P.H'_convex.inter (convex_ball _ _)
  θ0_mem := D.θ0_mem
  η0_mem := ⟨P.η0_mem, mem_ball_self hR⟩
  U_bd := D.W_bd
  H'_bd η hη := by rw [← dist_eq_norm]; exact (mem_ball.1 hη.2).le
  Cℓ_nonneg := P.Cℓ_nonneg
  d1 := D.d1e R hR
  d2 := fun a θ η ω => D.d2e R hR a θ η ω
  dη θ hθ η hη ω := by
    have hev : (fun e => D.ℓe R θ e ω) =ᶠ[𝓝 η] fun e => P.ℓ θ e ω :=
      (P.proj_eventually R hη).mono fun e he => by
        show P.ℓ (D.φ θ) (P.proj R e) ω = _
        rw [D.φ_id hθ, he]; rfl
    exact (P.dη θ (D.W_sub hθ) η hη.1 ω).congr_of_eventuallyEq hev
  dηd a θ hθ η hη ω := by
    have hev : (fun e => D.Dℓe R θ e ω (Pi.single a 1)) =ᶠ[𝓝 η] fun e => P.Dℓ θ e ω (Pi.single a 1) :=
      (P.proj_eventually R hη).mono fun e he => by
        show ((P.Dℓ (D.φ θ) (P.proj R e) ω).comp (fderiv ℝ D.φ θ)) (Pi.single a 1) = _
        rw [D.fderiv_φ hθ, D.φ_id hθ, he]; rfl
    exact (P.dηd a θ (D.W_sub hθ) η hη.1 ω).congr_of_eventuallyEq hev
  meas θ η := P.meas _ (D.mem θ) _ (P.proj_mem R hR η)
  measD θ η a := by
    simp_rw [D.Dℓe_single R hR]
    exact Finset.measurable_sum _ fun c _ =>
      measurable_const.mul (P.measD _ (D.mem θ) _ (P.proj_mem R hR η) c)
  even θ η ω := P.even _ (D.mem θ) _ (P.proj_mem R hR η) ω
  c0 := P.c0
  C0 := P.C0
  c0_pos := P.c0_pos
  lo ω := by
    rw [D.ℓe_eq R hR D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩]; exact P.lo ω
  hi ω := by
    rw [D.ℓe_eq R hR D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩]; exact P.hi ω
  b1 θ hθ η hη a ω := by rw [D.Dℓe_eq R hR hθ hη]; exact P.b1 θ (D.W_sub hθ) η hη.1 a ω
  b2 θ hθ η hη a b ω := by rw [D.D2ℓe_eq R hR hθ hη]; exact P.b2 θ (D.W_sub hθ) η hη.1 a b ω
  bη θ hθ η hη ω := P.bη θ (D.W_sub hθ) η hη.1 ω
  bηd a θ hθ η hη ω := P.bηd a θ (D.W_sub hθ) η hη.1 ω
  locDom := D.locDome R hR

end RetData

/-- **Retraction data around a compact convex `Θ ⊆ U` with `ϑ₀ ∈ Θ`**, with a margin: `W ⊇ Θ + B(0,ε)`. -/
theorem exists_retData (P : P1ScoreLocal q N d) {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ)
    (hΘU : Θ ⊆ P.U) (h0 : P.θ0 ∈ Θ) :
    ∃ D : P.RetData, ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ D.W := by
  obtain ⟨δ, hδ, φ, hφ, hid, hmem, -⟩ := exists_thickening_retract (k := 2) P.U_open P.U_convex hΘ hΘU ⟨_, h0⟩
  obtain ⟨r, hr⟩ := (hΘ.isBounded.thickening (δ := δ)).subset_closedBall P.θ0
  refine ⟨⟨thickening δ Θ, φ, r, isOpen_thickening, hΘc.thickening δ, self_subset_thickening hδ Θ h0,
    fun θ hθ => by rw [← dist_eq_norm]; exact hr hθ, hφ, hid, hmem⟩, δ, hδ, fun θ hθ θ' h => ?_⟩
  exact mem_thickening_iff.2 ⟨θ, hθ, by rw [dist_eq_norm]; exact h⟩

/-- The retraction data chosen for a compact convex `Θ ⊆ U` with `ϑ₀ ∈ Θ`. -/
noncomputable def retΘ (P : P1ScoreLocal q N d) {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ)
    (hΘU : Θ ⊆ P.U) (h0 : P.θ0 ∈ Θ) : P.RetData :=
  (P.exists_retData hΘ hΘc hΘU h0).choose

lemma retΘ_margin (P : P1ScoreLocal q N d) {Θ : Set (Fin q → ℝ)} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ)
    (hΘU : Θ ⊆ P.U) (h0 : P.θ0 ∈ Θ) :
    ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ (P.retΘ hΘ hΘc hΘU h0).W :=
  (P.exists_retData hΘ hΘc hΘU h0).choose_spec

end P1ScoreLocal

end MLEJets.Bridge
