import MLEJets.Bridge.P1ScoreField
import GaussianLean.Calculus.LocalRetract

/-!
# Part 1: `ass:score`(a) only on `U × H'` — extension to a `P1ScoreFamily`

`P1ScoreFamily` asks for the `C²` regularity in `θ` at every `(θ,η)` (the Part 1 data are indexed by all
`u ∈ ℝ^q`, `η ∈ N`). `P1ScoreLocal` asks for it, and for measurability, evenness and the local domination, only on
`U × H'` as in `ass:score`(a) ("On `U×H'`, where `U` is a convex neighbourhood of `ϑ₀` and `H'` an open convex set
containing the set `H` of nuisance values considered, `log f` is twice continuously differentiable in the
parameters"), with `U` open (the interior of a convex neighbourhood is one) and `U`, `H'` not assumed bounded.

`P1ScoreLocal.extend`: the `P1ScoreFamily` with `ℓ̃(θ,η) = ℓ(φ(θ), π(η))`, `φ` a `C²` map of `ℝ^q` into `U` equal to
the identity on a ball `B(ϑ₀,r) ⊆ U` (`GaussianLean.exists_localRetract`), `π = id` on `H'_R = H' ∩ B(η₀,R)` and
`π ≡ η₀` off it; its `U`, `H'` are `B(ϑ₀,r)`, `H'_R` (the shrink to bounded sets), on which `ℓ̃ = ℓ` with the same
derivatives (`extend_ℓ_eq`, `extend_Dℓ_eq`, `extend_D2ℓ_eq`): the family is unchanged on `B(ϑ₀,r) × H'_R`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean Metric GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **A family satisfying `ass:ellip` and `ass:score`(a) on `U × H'` only** (see the module docstring; the fields
are those of `P1ScoreFamily` with the regularity, measurability, evenness and local domination restricted to
`U × H'`, `U` open, and no bounds on `U`, `H'`). -/
structure P1ScoreLocal (q : ℕ) (N : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] (d : ℕ) where
  ℓ : (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ
  Dℓ : (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)
  D2ℓ : Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)
  Dηℓ : (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → (N →L[ℝ] ℝ)
  DηDℓ : Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → (N →L[ℝ] ℝ)
  θ0 : Fin q → ℝ
  η0 : N
  s : ℝ
  γ : Fin q → ℝ
  γ' : ℝ
  U : Set (Fin q → ℝ)
  H' : Set N
  Cℓ : ℝ
  s_gt : (d : ℝ) < s
  γ_nonneg : ∀ a, 0 ≤ γ a
  γ'_gt : (d : ℝ) < 2 * γ'
  U_open : IsOpen U
  U_convex : Convex ℝ U
  H'_open : IsOpen H'
  H'_convex : Convex ℝ H'
  θ0_mem : θ0 ∈ U
  η0_mem : η0 ∈ H'
  Cℓ_nonneg : 0 ≤ Cℓ
  d1 : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun t => ℓ t η ω) (Dℓ θ η ω) θ
  d2 : ∀ a, ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun t => Dℓ t η ω (Pi.single a 1)) (D2ℓ a θ η ω) θ
  dη : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun e => ℓ θ e ω) (Dηℓ θ η ω) η
  dηd : ∀ a, ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun e => Dℓ θ e ω (Pi.single a 1)) (DηDℓ a θ η ω) η
  meas : ∀ θ ∈ U, ∀ η ∈ H', Measurable (ℓ θ η)
  measD : ∀ θ ∈ U, ∀ η ∈ H', ∀ a, Measurable fun ω => Dℓ θ η ω (Pi.single a 1)
  even : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ℓ θ η (-ω) = ℓ θ η ω
  c0 : ℝ
  C0 : ℝ
  c0_pos : 0 < c0
  lo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-s) ≤ Real.exp (ℓ θ0 η0 ω)
  hi : ∀ ω, Real.exp (ℓ θ0 η0 ω) ≤ C0 * (1 + ‖ω‖) ^ (-s)
  b1 : ∀ θ ∈ U, ∀ η ∈ H', ∀ a ω, |Dℓ θ η ω (Pi.single a 1)| ≤ Cℓ * wN (γ a) ‖ω‖
  b2 : ∀ θ ∈ U, ∀ η ∈ H', ∀ a b ω, |D2ℓ a θ η ω (Pi.single b 1)| ≤ Cℓ * (wN (γ a) ‖ω‖ * wN (γ b) ‖ω‖)
  bη : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ‖Dηℓ θ η ω‖ ≤ Cℓ * wN γ' ‖ω‖
  bηd : ∀ a, ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ‖DηDℓ a θ η ω‖ ≤ Cℓ * (wN (γ a) ‖ω‖ * wN γ' ‖ω‖)
  locDom : ∀ θ ∈ U, ∀ η ∈ H', ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Metric.ball θ ε, ∀ ω,
    Real.exp (ℓ t η ω) ≤ K * (1 + ‖ω‖) ^ (-s) ∧ ∀ a, |Dℓ t η ω (Pi.single a 1)| ≤ K

namespace P1ScoreLocal

variable (P : P1ScoreLocal q N d)

/-- The data of the extension: a radius `r`, a `C²` map `φ` into `U`, `= id` on `B(ϑ₀,r)`. -/
lemma retract : ∃ r > 0, ∃ φ : (Fin q → ℝ) → (Fin q → ℝ), ContDiff ℝ 2 φ ∧ (∀ x ∈ ball P.θ0 r, φ x = x) ∧
    ∀ x, φ x ∈ P.U :=
  exists_localRetract (P.U_open.mem_nhds P.θ0_mem) P.U_convex

/-- The radius of the extension. -/
noncomputable def rr : ℝ := P.retract.choose
/-- The retraction. -/
noncomputable def φ : (Fin q → ℝ) → (Fin q → ℝ) := P.retract.choose_spec.2.choose
lemma rr_pos : 0 < P.rr := P.retract.choose_spec.1
lemma φ_smooth : ContDiff ℝ 2 P.φ := P.retract.choose_spec.2.choose_spec.1
lemma φ_id {x : Fin q → ℝ} (hx : x ∈ ball P.θ0 P.rr) : P.φ x = x := P.retract.choose_spec.2.choose_spec.2.1 x hx
lemma φ_mem (x : Fin q → ℝ) : P.φ x ∈ P.U := P.retract.choose_spec.2.choose_spec.2.2 x
lemma ball_sub : ball P.θ0 P.rr ⊆ P.U := fun x hx => P.φ_id hx ▸ P.φ_mem x

lemma φ_eventually {x : Fin q → ℝ} (hx : x ∈ ball P.θ0 P.rr) : P.φ =ᶠ[𝓝 x] id :=
  Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun _ hy => P.φ_id hy

lemma fderiv_φ {x : Fin q → ℝ} (hx : x ∈ ball P.θ0 P.rr) :
    fderiv ℝ P.φ x = ContinuousLinearMap.id ℝ _ := by
  rw [(P.φ_eventually hx).fderiv_eq, fderiv_id]

lemma φ_diff (x : Fin q → ℝ) : HasFDerivAt P.φ (fderiv ℝ P.φ x) x :=
  ((P.φ_smooth.differentiable (by norm_num)) x).hasFDerivAt

variable (R : ℝ)

/-- The shrunk nuisance set `H' ∩ B(η₀,R)`. -/
def HR : Set N := P.H' ∩ ball P.η0 R

open Classical in
/-- The nuisance projection: `id` on `H'_R`, `η₀` off it. -/
noncomputable def proj (η : N) : N := if η ∈ P.HR R then η else P.η0

lemma proj_mem (hR : 0 < R) (η : N) : P.proj R η ∈ P.H' := by
  unfold proj; split_ifs with h
  · exact h.1
  · exact P.η0_mem

lemma proj_id {η : N} (hη : η ∈ P.HR R) : P.proj R η = η := by unfold proj; rw [ite_eq_left hη]

lemma proj_eventually {η : N} (hη : η ∈ P.HR R) : P.proj R =ᶠ[𝓝 η] id :=
  Filter.mem_of_superset ((P.H'_open.inter isOpen_ball).mem_nhds hη) fun _ h => P.proj_id R h

/-- `ℓ̃(θ,η) = ℓ(φθ, πη)`. -/
noncomputable def ℓe (θ : Fin q → ℝ) (η : N) (ω : E) : ℝ := P.ℓ (P.φ θ) (P.proj R η) ω

/-- `∂_θℓ̃`. -/
noncomputable def Dℓe (θ : Fin q → ℝ) (η : N) (ω : E) : (Fin q → ℝ) →L[ℝ] ℝ :=
  (P.Dℓ (P.φ θ) (P.proj R η) ω).comp (fderiv ℝ P.φ θ)

/-- `∂_θ∂_{θ_a}ℓ̃`. -/
noncomputable def D2ℓe (a : Fin q) (θ : Fin q → ℝ) (η : N) (ω : E) : (Fin q → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fun t => P.Dℓe R t η ω (Pi.single a 1)) θ

variable (hR : 0 < R)
include hR

lemma d1e (θ : Fin q → ℝ) (η : N) (ω : E) : HasFDerivAt (fun t => P.ℓe R t η ω) (P.Dℓe R θ η ω) θ :=
  (P.d1 _ (P.φ_mem θ) _ (P.proj_mem R hR η) ω).comp θ (P.φ_diff θ)

lemma Dℓe_single (θ : Fin q → ℝ) (η : N) (ω : E) (a : Fin q) :
    P.Dℓe R θ η ω (Pi.single a 1) =
      ∑ c, fderiv ℝ P.φ θ (Pi.single a 1) c * P.Dℓ (P.φ θ) (P.proj R η) ω (Pi.single c 1) := by
  rw [Dℓe, ContinuousLinearMap.comp_apply, clm_apply_eq_sum]

lemma d2e (a : Fin q) (θ : Fin q → ℝ) (η : N) (ω : E) :
    HasFDerivAt (fun t => P.Dℓe R t η ω (Pi.single a 1)) (P.D2ℓe R a θ η ω) θ := by
  refine DifferentiableAt.hasFDerivAt ?_
  simp_rw [P.Dℓe_single R hR]
  refine DifferentiableAt.fun_sum fun c _ => DifferentiableAt.mul ?_ ?_
  · have hv : Differentiable ℝ fun t => fderiv ℝ P.φ t (Pi.single a 1) :=
      ((P.φ_smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
        (differentiable_const _)
    exact (differentiableAt_apply c _).comp θ (hv θ)
  · exact (P.d2 c _ (P.φ_mem θ) _ (P.proj_mem R hR η) ω).differentiableAt.comp θ (P.φ_diff θ).differentiableAt

/-- On `B(ϑ₀,r) × H'_R` the extension is the family. -/
lemma ℓe_eq {θ : Fin q → ℝ} (hθ : θ ∈ ball P.θ0 P.rr) {η : N} (hη : η ∈ P.HR R) (ω : E) :
    P.ℓe R θ η ω = P.ℓ θ η ω := by rw [ℓe, P.φ_id hθ, P.proj_id R hη]

lemma Dℓe_eq {θ : Fin q → ℝ} (hθ : θ ∈ ball P.θ0 P.rr) {η : N} (hη : η ∈ P.HR R) (ω : E) :
    P.Dℓe R θ η ω = P.Dℓ θ η ω := by
  rw [Dℓe, P.fderiv_φ hθ, P.φ_id hθ, P.proj_id R hη]; rfl

lemma D2ℓe_eq {θ : Fin q → ℝ} (hθ : θ ∈ ball P.θ0 P.rr) {η : N} (hη : η ∈ P.HR R) (a : Fin q) (ω : E) :
    P.D2ℓe R a θ η ω = P.D2ℓ a θ η ω := by
  have hev : (fun t => P.Dℓe R t η ω (Pi.single a 1)) =ᶠ[𝓝 θ] fun t => P.Dℓ t η ω (Pi.single a 1) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hθ) fun t ht => by
      simp only [mem_ofPred_eq]; rw [P.Dℓe_eq R hR ht hη]
  rw [D2ℓe, hev.fderiv_eq, (P.d2 a θ (P.ball_sub hθ) η hη.1 ω).fderiv]

lemma locDome (θ : Fin q → ℝ) (η : N) : ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Metric.ball θ ε, ∀ ω,
    Real.exp (P.ℓe R t η ω) ≤ K * (1 + ‖ω‖) ^ (-P.s) ∧ ∀ a, |P.Dℓe R t η ω (Pi.single a 1)| ≤ K := by
  obtain ⟨ε₁, hε₁, K₁, hK₁⟩ := P.locDom _ (P.φ_mem θ) _ (P.proj_mem R hR η)
  have hc := P.φ_smooth.continuous
  have hcd := P.φ_smooth.continuous_fderiv (by norm_num)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.1 hc θ ε₁ hε₁
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.1 hcd θ 1 one_pos
  set B := ‖fderiv ℝ P.φ θ‖ + 1
  have hB0 : 0 ≤ B := by simp only [B]; positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max K₁ (q * (B * K₁)), fun t ht ω => ⟨?_, fun a => ?_⟩⟩
  · have hφt : P.φ t ∈ ball (P.φ θ) ε₁ := h1 t (lt_of_lt_of_le ht (min_le_left _ _))
    exact (hK₁ _ hφt ω).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hφt : P.φ t ∈ ball (P.φ θ) ε₁ := h1 t (lt_of_lt_of_le ht (min_le_left _ _))
    have hB : ‖fderiv ℝ P.φ t‖ ≤ B := by
      have := h2 t (lt_of_lt_of_le ht (min_le_right _ _))
      rw [dist_eq_norm] at this
      have := norm_le_insert' (fderiv ℝ P.φ t) (fderiv ℝ P.φ θ)
      simp only [B]; linarith [norm_sub_norm_le (fderiv ℝ P.φ t) (fderiv ℝ P.φ θ)]
    have hv : ∀ c, |fderiv ℝ P.φ t (Pi.single a 1) c| ≤ B := fun c => by
      calc |fderiv ℝ P.φ t (Pi.single a 1) c| ≤ ‖fderiv ℝ P.φ t (Pi.single a 1)‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ P.φ t (Pi.single a 1)) c
        _ ≤ ‖fderiv ℝ P.φ t‖ * ‖(Pi.single a 1 : Fin q → ℝ)‖ := (fderiv ℝ P.φ t).le_opNorm _
        _ ≤ B * 1 := by
            refine mul_le_mul hB ?_ (norm_nonneg _) hB0
            rw [Pi.norm_single, norm_one]
        _ = B := mul_one B
    rw [P.Dℓe_single R hR]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (le_max_right _ _)
    calc ∑ c, |fderiv ℝ P.φ t (Pi.single a 1) c * P.Dℓ (P.φ t) (P.proj R η) ω (Pi.single c 1)|
        ≤ ∑ _c : Fin q, B * K₁ := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]
          exact mul_le_mul (hv c) ((hK₁ _ hφt ω).2 c) (abs_nonneg _) hB0
      _ = q * (B * K₁) := by simp

/-- **The extension of `P` to a `P1ScoreFamily`** (see the module docstring): `U = B(ϑ₀,r)`, `H' = H' ∩ B(η₀,R)`. -/
noncomputable def extend : P1ScoreFamily q N d where
  ℓ := P.ℓe R
  Dℓ := P.Dℓe R
  D2ℓ := P.D2ℓe R
  Dηℓ θ η ω := P.Dηℓ θ η ω
  DηDℓ a θ η ω := P.DηDℓ a θ η ω
  θ0 := P.θ0
  η0 := P.η0
  s := P.s
  γ := P.γ
  γ' := P.γ'
  U := ball P.θ0 P.rr
  H' := P.HR R
  Cℓ := P.Cℓ
  RU := P.rr
  RH := R
  s_gt := P.s_gt
  γ_nonneg := P.γ_nonneg
  γ'_gt := P.γ'_gt
  U_convex := convex_ball _ _
  H'_convex := P.H'_convex.inter (convex_ball _ _)
  θ0_mem := mem_ball_self P.rr_pos
  η0_mem := ⟨P.η0_mem, mem_ball_self hR⟩
  U_bd θ hθ := by rw [← dist_eq_norm]; exact (mem_ball.1 hθ).le
  H'_bd η hη := by rw [← dist_eq_norm]; exact (mem_ball.1 hη.2).le
  Cℓ_nonneg := P.Cℓ_nonneg
  d1 := P.d1e R hR
  d2 := fun a θ η ω => P.d2e R hR a θ η ω
  dη θ hθ η hη ω := by
    have hev : (fun e => P.ℓe R θ e ω) =ᶠ[𝓝 η] fun e => P.ℓ θ e ω :=
      (P.proj_eventually R hη).mono fun e he => by
        show P.ℓ (P.φ θ) (P.proj R e) ω = _
        rw [P.φ_id hθ, he]; rfl
    exact (P.dη θ (P.ball_sub hθ) η hη.1 ω).congr_of_eventuallyEq hev
  dηd a θ hθ η hη ω := by
    have hev : (fun e => P.Dℓe R θ e ω (Pi.single a 1)) =ᶠ[𝓝 η] fun e => P.Dℓ θ e ω (Pi.single a 1) :=
      (P.proj_eventually R hη).mono fun e he => by
        show ((P.Dℓ (P.φ θ) (P.proj R e) ω).comp (fderiv ℝ P.φ θ)) (Pi.single a 1) = _
        rw [P.fderiv_φ hθ, P.φ_id hθ, he]; rfl
    exact (P.dηd a θ (P.ball_sub hθ) η hη.1 ω).congr_of_eventuallyEq hev
  meas θ η := P.meas _ (P.φ_mem θ) _ (P.proj_mem R hR η)
  measD θ η a := by
    simp_rw [P.Dℓe_single R hR]
    exact Finset.measurable_sum _ fun c _ =>
      measurable_const.mul (P.measD _ (P.φ_mem θ) _ (P.proj_mem R hR η) c)
  even θ η ω := P.even _ (P.φ_mem θ) _ (P.proj_mem R hR η) ω
  c0 := P.c0
  C0 := P.C0
  c0_pos := P.c0_pos
  lo ω := by
    rw [P.ℓe_eq R hR (mem_ball_self P.rr_pos) ⟨P.η0_mem, mem_ball_self hR⟩]; exact P.lo ω
  hi ω := by
    rw [P.ℓe_eq R hR (mem_ball_self P.rr_pos) ⟨P.η0_mem, mem_ball_self hR⟩]; exact P.hi ω
  b1 θ hθ η hη a ω := by rw [P.Dℓe_eq R hR hθ hη]; exact P.b1 θ (P.ball_sub hθ) η hη.1 a ω
  b2 θ hθ η hη a b ω := by rw [P.D2ℓe_eq R hR hθ hη]; exact P.b2 θ (P.ball_sub hθ) η hη.1 a b ω
  bη θ hθ η hη ω := P.bη θ (P.ball_sub hθ) η hη.1 ω
  bηd a θ hθ η hη ω := P.bηd a θ (P.ball_sub hθ) η hη.1 ω
  locDom := P.locDome R hR

end P1ScoreLocal

/-- A compact set of nuisance values lies in some `H'_R`. -/
lemma exists_R_of_compact (P : P1ScoreLocal q N d) {Hc : Set N} (hHc : IsCompact Hc) (hHcH : Hc ⊆ P.H') :
    ∃ R > 0, Hc ⊆ P.HR R := by
  obtain ⟨r, hr⟩ := hHc.isBounded.subset_ball P.η0
  exact ⟨max r 1, by positivity, fun η hη => ⟨hHcH hη, ball_subset_ball (le_max_left _ _) (hr hη)⟩⟩

/-! ### `thm:genlan` from the paper's assumptions -/

section GenlanPaper

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model (P.extend R hR) K x hx (closedBall P.θ0 (P.rr / 2)) Dset
  (P1ScoreFamily.fieldO (P.extend R hR) K x hx Dset) trE2 kl₁ kl₂

/-- **`thm:genlan` (`sections/part1.tex`, Part 1 LAN statement) from the paper's assumptions**, for a family
satisfying `ass:ellip` and `ass:score`(a) on `U × H'` only (`P1ScoreLocal`), on the model of its extension
`P.extend R` (equal to the family, with its derivatives, on `B(ϑ₀,r) × (H' ∩ B(η₀,R))`, `extend_*`), with the
field-level objects given their meaning (`fieldO`). Hypotheses and the paper assumption each one is:
* `P : P1ScoreLocal` — `ass:ellip` at the truth and `ass:score`(a) on `U × H'` (mixed `∂_η∂_a` read as
  `Cw_aw_{γ'}`; local domination `locDom` on `U × H'`);
* `hD`, `hxD`, `hx`, `hK`, `hKt` — the design (`ass:design`: points in a bounded `D`, distinct, `n = K_n → ∞`);
* `hγd` — jet coordinates (`sec:coords`: `2γ_a ≤ d`);
* `hinfo` — `ass:info` (`InfoAss`, verbatim: `I_{n,aa} ≥ c∫_{|ω|<n^{1/d}}m_a²`, `λ_min(Γₙ) ≥ c`, known smoothness);
* `hHc`, `hHcR`, `hη₀` — the nuisance values considered: `η₀ ∈ H₂ ⊆ Hc ⊆ H'`, `Hc` compact convex inside
  `B(η₀,R)` (any `R` works, `exists_R_of_compact`).
`thm:lk-field`(ii), (iii) are derived (`genlan_P1Score_field`); `Θ = B̄(ϑ₀,r/2)` (not used by the conclusion). -/
theorem genlan_paper_P1Local (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) :
    (LANAt (𝓜).E (𝓜).E.η₀ ∧ ScoreMoments (𝓜).E ∧ ScoreCLT (𝓜).E ∧ LamAt (𝓜).E (𝓜).E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => (𝓜).E.Γ n η i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n η ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E η)) ∧
    ((𝓜).Dense → (𝓜).O.indep ∧ (𝓜).O.expConv H₂) := by
  have hr := P.rr_pos
  refine genlan_P1Score_field (P.extend R hR) hx hD hxD hK (closedBall_mem_nhds _ (by positivity))
    ⟨P.rr / 2, by positivity, fun θ hθ θ' h => ?_⟩ hKt hγd hinfo
    ⟨hHc.1, hHc.2.1, hHc.2.2.1, fun η hη => ⟨hHc.2.2.2 hη, hHcR hη⟩⟩ hη₀
  show θ' ∈ ball P.θ0 P.rr
  have h2 : ‖θ - P.θ0‖ ≤ P.rr / 2 := by rw [← dist_eq_norm]; exact hθ
  have h1 : ‖θ' - θ‖ < P.rr / 2 := h
  rw [mem_ball, dist_eq_norm]
  calc ‖θ' - P.θ0‖ = ‖(θ' - θ) + (θ - P.θ0)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖θ' - θ‖ + ‖θ - P.θ0‖ := norm_add_le _ _
    _ < P.rr := by linarith

end GenlanPaper

end MLEJets.Bridge
