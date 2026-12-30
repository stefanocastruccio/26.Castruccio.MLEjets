import MLEJets.Bridge.SemiparAug
import MLEJets.Bridge.P1JointC1
import MLEJets.Bridge.NoisyMleSPaper_52f
import MLEJets.Part2PaperF

/-!
# `lem:semiaug` for the noisy (Part 2) family `P1ScoreFamily q (P2Vec r) d`

`supp/semipar.tex`, Setting and `lem:semiaug`: `f_{ϑ,η,t} = f_{ϑ,η}(1+th*)`, nuisance `(η,t)`, truth `(ϑ₀,η₀,1)`,
working family = slice `t = 0`. The noisy theorems take a `P1ScoreFamily` whose nuisance space is `P2Vec r`, so the
augmented nuisance `(η,t)` must live in a single normed space. Here:

* `AugCoord N N'`: coordinates `(η,t)` on a normed space `N'`: continuous linear `π₁ : N' → N`, `π₂ : N' → ℝ`,
  `ι : N × ℝ → N'` with `π ∘ ι = id`, `‖π₁e‖, |π₂e| ≤ ‖e‖ ≤ ‖π₁e‖ + |π₂e|`.
  `AugCoord.p2 r : AugCoord (P2Vec r) (P2Vec (r+1))` (first `r` coordinates and the last one).
* **`P1ScoreFamily.augN A hs`** (`lem:semiaug` for `P1ScoreFamily`): if `P` satisfies `ass:ellip` (at its truth)
  and `ass:score`(a) on `U × H'` with nuisance order `γ'`, so does the augmented family on
  `U × {e : π₁e ∈ H', π₂e ∈ (-δ,1+δ)}`, with the same jet coordinates and orders, truth `ι(η₀,1)`.
* `augN_ℓ_slice` (the slice `t = 0` is the working family), `augN_exp_truth` (at the truth: `f_{ϑ,η₀}(1+h*)`),
  `augN_noisyCov_Sig_slice` (the noisy covariances on the slice are the working family's, for any norming),
  `augN_jointC2` (`ass:score`(a), `C²` clause), `HStar.slowVar_one_add` (`1+h*` varies slowly: from `|h*| ≤ Cw_{γ'}`
  alone), `augN_nlNondegAt` (`ass:nlnondeg` at the truth transfers from the working family at `η₀`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton GaussianLean.Taper

set_option autoImplicit false

set_option linter.unusedSectionVars false

/-- **Coordinates `(η,t)` on an augmented nuisance space `N'`.** -/
structure AugCoord (N N' : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup N']
    [NormedSpace ℝ N'] where
  π₁ : N' →L[ℝ] N
  π₂ : N' →L[ℝ] ℝ
  ι : N × ℝ →L[ℝ] N'
  π₁_ι : ∀ p, π₁ (ι p) = p.1
  π₂_ι : ∀ p, π₂ (ι p) = p.2
  norm_π₁ : ∀ e, ‖π₁ e‖ ≤ ‖e‖
  norm_π₂ : ∀ e, |π₂ e| ≤ ‖e‖
  norm_le : ∀ e, ‖e‖ ≤ ‖π₁ e‖ + |π₂ e|

namespace AugCoord

variable {N N' : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup N'] [NormedSpace ℝ N']
  (A : AugCoord N N')

lemma opNorm_π₁ : ‖A.π₁‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => by simpa using A.norm_π₁ e

lemma opNorm_π₂ : ‖A.π₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => by
    rw [Real.norm_eq_abs, one_mul]; exact A.norm_π₂ e

end AugCoord

section P2

variable (r : ℕ)

/-- First `r` coordinates of `P2Vec (r+1)`. -/
noncomputable def p2Init : P2Vec (r + 1) →L[ℝ] P2Vec r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => WithLp.toLp 2 (fun i => e (Fin.castSucc i))
      map_add' := fun e e' => by ext i; simp
      map_smul' := fun c e => by ext i; simp }

/-- `(η,t) ↦ (η,t) ∈ P2Vec (r+1)`. -/
noncomputable def p2Snoc : P2Vec r × ℝ →L[ℝ] P2Vec (r + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (fun i => Fin.lastCases p.2 (fun j => p.1 j) i)
      map_add' := fun p p' => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

lemma p2Init_apply (e : P2Vec (r + 1)) (i : Fin r) : p2Init r e i = e (Fin.castSucc i) := rfl

lemma p2_norm_sq (e : P2Vec (r + 1)) : ‖e‖ ^ 2 = ‖p2Init r e‖ ^ 2 + e (Fin.last r) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  rfl

/-- **The coordinates `(η,t)` on `P2Vec (r+1)`.** -/
noncomputable def AugCoord.p2 : AugCoord (P2Vec r) (P2Vec (r + 1)) where
  π₁ := p2Init r
  π₂ := EuclideanSpace.proj (Fin.last r)
  ι := p2Snoc r
  π₁_ι p := by ext i; simp [p2Init, p2Snoc]
  π₂_ι p := by simp [p2Snoc]
  norm_π₁ e := by
    have h := p2_norm_sq r e
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg (e (Fin.last r))])
  norm_π₂ e := by
    have h := p2_norm_sq r e
    have : |e (Fin.last r)| ^ 2 ≤ ‖e‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ‖p2Init r e‖]
    simpa using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 this
  norm_le e := by
    have h := p2_norm_sq r e
    have h2 : ‖e‖ ^ 2 ≤ (‖p2Init r e‖ + |e (Fin.last r)|) ^ 2 := by
      rw [h, add_sq, sq_abs]; nlinarith [norm_nonneg (p2Init r e), abs_nonneg (e (Fin.last r))]
    simpa using (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2

end P2


namespace P1ScoreFamily

variable {q : ℕ} {N N' : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup N'] [NormedSpace ℝ N']
  {d : ℕ} (P : P1ScoreFamily q N d) (A : AugCoord N N') (hs : HStar d P.γ')

/-- The derivative of `e ↦ log(1 + π₂(e) h*(ω))`. -/
lemma hasFDerivAt_log_augN {e : N'} (ω : EuclideanSpace ℝ (Fin d)) (hp : 0 < 1 + A.π₂ e * hs.h ω) :
    HasFDerivAt (fun e : N' => Real.log (1 + A.π₂ e * hs.h ω))
      ((hs.h ω / (1 + A.π₂ e * hs.h ω)) • A.π₂) e := by
  have h1 : HasFDerivAt (fun e : N' => 1 + A.π₂ e * hs.h ω) (hs.h ω • A.π₂) e := by
    have := (A.π₂.hasFDerivAt (x := e)).mul_const (hs.h ω)
    have h' := this.const_add 1
    refine h'.congr_fderiv ?_
    ext v; simp
  have h2 := (Real.hasDerivAt_log hp.ne').comp_hasFDerivAt e h1
  refine h2.congr_fderiv ?_
  ext v; simp [div_eq_inv_mul]; ring

lemma exp_log_le (y : ℝ) : Real.exp (Real.log y) ≤ |y| + 1 := by
  rcases eq_or_ne y 0 with h | h
  · simp [h]
  · rw [Real.exp_log_eq_abs h]; linarith

/-- **`lem:semiaug` for the noisy family type**: the augmented family `f_{ϑ,η,t} = f_{ϑ,η}(1+th*)`, nuisance
`e ∈ N'` with coordinates `(π₁e, π₂e) = (η,t)`, `t ∈ (-δ,1+δ)`, truth `ι(η₀,1)`, the same jet coordinates and orders,
`C_ℓ' = C_ℓ + 2C/m₀`. -/
noncomputable def augN : P1ScoreFamily q N' d where
  ℓ θ e ω := P.ℓ θ (A.π₁ e) ω + Real.log (1 + A.π₂ e * hs.h ω)
  Dℓ θ e ω := P.Dℓ θ (A.π₁ e) ω
  D2ℓ a θ e ω := P.D2ℓ a θ (A.π₁ e) ω
  Dηℓ θ e ω := (P.Dηℓ θ (A.π₁ e) ω).comp A.π₁ + (hs.h ω / (1 + A.π₂ e * hs.h ω)) • A.π₂
  DηDℓ a θ e ω := (P.DηDℓ a θ (A.π₁ e) ω).comp A.π₁
  θ0 := P.θ0
  η0 := A.ι (P.η0, 1)
  s := P.s
  γ := P.γ
  γ' := P.γ'
  U := P.U
  H' := {e | A.π₁ e ∈ P.H' ∧ A.π₂ e ∈ Ioo (-hs.δ) (1 + hs.δ)}
  Cℓ := P.Cℓ + 2 * hs.C / hs.m0
  RU := P.RU
  RH := P.RH + (1 + hs.δ)
  s_gt := P.s_gt
  γ_nonneg := P.γ_nonneg
  γ'_gt := P.γ'_gt
  U_convex := P.U_convex
  H'_convex := (P.H'_convex.linear_preimage A.π₁.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage A.π₂.toLinearMap)
  θ0_mem := P.θ0_mem
  η0_mem := by
    refine ⟨by rw [A.π₁_ι]; exact P.η0_mem, ?_⟩
    rw [A.π₂_ι]; have := hs.δ_pos; constructor <;> simp <;> linarith
  U_bd := P.U_bd
  H'_bd e he := by
    have h1 := P.H'_bd _ he.1
    have h2 : |A.π₂ e - 1| ≤ 1 + hs.δ := by
      obtain ⟨a, b⟩ := he.2; rw [abs_le]; constructor <;> linarith
    calc ‖e - A.ι (P.η0, 1)‖ ≤ ‖A.π₁ (e - A.ι (P.η0, 1))‖ + |A.π₂ (e - A.ι (P.η0, 1))| := A.norm_le _
      _ = ‖A.π₁ e - P.η0‖ + |A.π₂ e - 1| := by simp [A.π₁_ι, A.π₂_ι]
      _ ≤ P.RH + (1 + hs.δ) := add_le_add h1 h2
  Cℓ_nonneg := by have := hs.C_nonneg; have := hs.m0_pos; have := P.Cℓ_nonneg; positivity
  d1 θ e ω := (P.d1 θ (A.π₁ e) ω).add_const _
  d2 a θ e ω := P.d2 a θ (A.π₁ e) ω
  dη θ hθ e he ω :=
    ((P.dη θ hθ (A.π₁ e) he.1 ω).comp e A.π₁.hasFDerivAt).add
      (P.hasFDerivAt_log_augN A hs ω (hs.one_add_pos P.γ'_nonneg he.2 ω))
  dηd a θ hθ e he ω := (P.dηd a θ hθ (A.π₁ e) he.1 ω).comp e A.π₁.hasFDerivAt
  meas θ e := (P.meas θ (A.π₁ e)).add ((measurable_const.add (measurable_const.mul hs.meas)).log)
  measD θ e a := P.measD θ (A.π₁ e) a
  even θ e ω := by
    show P.ℓ θ (A.π₁ e) (-ω) + Real.log (1 + A.π₂ e * hs.h (-ω)) = _
    rw [P.even θ (A.π₁ e) ω, hs.even ω]
  c0 := P.c0 * hs.c
  C0 := P.C0 * (1 + hs.C)
  c0_pos := mul_pos P.c0_pos hs.c_pos
  lo ω := by
    have hp : 0 < 1 + 1 * hs.h ω := by linarith [hs.lo ω, hs.c_pos]
    simp only [A.π₁_ι, A.π₂_ι]
    rw [Real.exp_add, Real.exp_log hp, one_mul]
    have := P.lo ω
    have h2 := hs.lo ω
    calc P.c0 * hs.c * (1 + ‖ω‖) ^ (-P.s) = (P.c0 * (1 + ‖ω‖) ^ (-P.s)) * hs.c := by ring
      _ ≤ Real.exp (P.ℓ P.θ0 P.η0 ω) * (1 + hs.h ω) :=
          mul_le_mul this h2 hs.c_pos.le (Real.exp_pos _).le
  hi ω := by
    have hp : 0 < 1 + 1 * hs.h ω := by linarith [hs.lo ω, hs.c_pos]
    simp only [A.π₁_ι, A.π₂_ι]
    rw [Real.exp_add, Real.exp_log hp, one_mul]
    have := P.hi ω
    have h2 : 1 + hs.h ω ≤ 1 + hs.C := by linarith [(abs_le.1 (hs.abs_h_le ω P.γ'_nonneg)).2]
    calc Real.exp (P.ℓ P.θ0 P.η0 ω) * (1 + hs.h ω) ≤ (P.C0 * (1 + ‖ω‖) ^ (-P.s)) * (1 + hs.C) :=
          mul_le_mul this h2 (by linarith) ((Real.exp_pos _).le.trans this)
      _ = P.C0 * (1 + hs.C) * (1 + ‖ω‖) ^ (-P.s) := by ring
  b1 θ hθ e he a ω := by
    refine (P.b1 θ hθ (A.π₁ e) he.1 a ω).trans (mul_le_mul_of_nonneg_right ?_ (wN_nonneg _ _))
    have := hs.C_nonneg; have := hs.m0_pos; linarith [show 0 ≤ 2 * hs.C / hs.m0 by positivity]
  b2 θ hθ e he a b ω := by
    refine (P.b2 θ hθ (A.π₁ e) he.1 a b ω).trans
      (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _)))
    have := hs.C_nonneg; have := hs.m0_pos; linarith [show 0 ≤ 2 * hs.C / hs.m0 by positivity]
  bη θ hθ e he ω := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(P.Dηℓ θ (A.π₁ e) ω).comp A.π₁‖ ≤ P.Cℓ * wN P.γ' ‖ω‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) A.opNorm_π₁).trans (P.bη θ hθ (A.π₁ e) he.1 ω))
    have h2 : ‖(hs.h ω / (1 + A.π₂ e * hs.h ω)) • A.π₂‖ ≤ 2 * hs.C / hs.m0 * wN P.γ' ‖ω‖ :=
      (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) A.opNorm_π₂).trans
        (by rw [Real.norm_eq_abs]; exact hs.ratio_le P.γ'_nonneg he.2 ω))
    linarith
  bηd a θ hθ e he ω := by
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) A.opNorm_π₁).trans
        (P.bηd a θ hθ (A.π₁ e) he.1 ω))).trans (mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _)))
    have := hs.C_nonneg; have := hs.m0_pos; linarith [show 0 ≤ 2 * hs.C / hs.m0 by positivity]
  locDom θ e := by
    obtain ⟨ε, hε, K0, hK⟩ := P.locDom θ (A.π₁ e)
    have hC := hs.C_nonneg
    refine ⟨ε, hε, |K0| * (2 + |A.π₂ e| * hs.C), fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · obtain ⟨h1, -⟩ := hK t ht ω
      have hy : Real.exp (Real.log (1 + A.π₂ e * hs.h ω)) ≤ 2 + |A.π₂ e| * hs.C := by
        refine (exp_log_le _).trans ?_
        have : |1 + A.π₂ e * hs.h ω| ≤ 1 + |A.π₂ e| * hs.C := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_one, abs_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs.abs_h_le ω P.γ'_nonneg) (abs_nonneg _))
        linarith
      rw [Real.exp_add]
      have hw : 0 ≤ (1 + ‖ω‖) ^ (-P.s) := by positivity
      calc Real.exp (P.ℓ t (A.π₁ e) ω) * Real.exp (Real.log (1 + A.π₂ e * hs.h ω))
          ≤ (|K0| * (1 + ‖ω‖) ^ (-P.s)) * (2 + |A.π₂ e| * hs.C) :=
            mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw)) hy (Real.exp_pos _).le
              (by positivity)
        _ = _ := by ring
    · obtain ⟨-, h2⟩ := hK t ht ω
      refine (h2 a).trans ((le_abs_self _).trans ?_)
      have : 1 ≤ 2 + |A.π₂ e| * hs.C := by have := abs_nonneg (A.π₂ e); nlinarith
      nlinarith [abs_nonneg K0]

@[simp] lemma augN_ℓ (θ : Fin q → ℝ) (e : N') (ω : EuclideanSpace ℝ (Fin d)) :
    (P.augN A hs).ℓ θ e ω = P.ℓ θ (A.π₁ e) ω + Real.log (1 + A.π₂ e * hs.h ω) := rfl

lemma augN_Dℓ (θ : Fin q → ℝ) (e : N') (ω : EuclideanSpace ℝ (Fin d)) :
    (P.augN A hs).Dℓ θ e ω = P.Dℓ θ (A.π₁ e) ω := rfl

/-- **The slice `t = 0` is the working family.** -/
lemma augN_ℓ_slice (θ : Fin q → ℝ) (η : N) (ω : EuclideanSpace ℝ (Fin d)) :
    (P.augN A hs).ℓ θ (A.ι (η, 0)) ω = P.ℓ θ η ω := by
  simp [A.π₁_ι, A.π₂_ι]

/-- **At the truth `ι(η₀,1)` the augmented spectral density is `f_{ϑ,η₀}(1+h*)`.** -/
lemma augN_exp_truth (θ : Fin q → ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp ((P.augN A hs).ℓ θ (P.augN A hs).η0 ω) = Real.exp (P.ℓ θ P.η0 ω) * (1 + hs.h ω) := by
  have hp : 0 < 1 + 1 * hs.h ω := by linarith [hs.lo ω, hs.c_pos]
  show Real.exp ((P.augN A hs).ℓ θ (A.ι (P.η0, 1)) ω) = _
  rw [augN_ℓ, A.π₁_ι, A.π₂_ι, Real.exp_add, Real.exp_log hp, one_mul]

end P1ScoreFamily


/-! ### Slow variation -/

/-- A product of nonnegative slowly varying functions varies slowly. -/
lemma slowVar_mul_52f {V : Type*} [NormedAddCommGroup V] {f g : V → ℝ} (hf : SlowVar f) (hg : SlowVar g)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) : SlowVar fun ω => f ω * g ω := by
  intro R η hη
  set η' := min (η / 3) 1 with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'3 : η' ≤ η / 3 := min_le_left _ _
  obtain ⟨ρ₁, h₁⟩ := hf R η' hη'0
  obtain ⟨ρ₂, h₂⟩ := hg R η' hη'0
  refine ⟨max ρ₁ ρ₂, fun ω ζ hω hζ => ?_⟩
  have a := h₁ ω ζ ((le_max_left _ _).trans hω) hζ
  have b := h₂ ω ζ ((le_max_right _ _).trans hω) hζ
  have hsq : (1 + η') * (1 + η') ≤ 1 + η := by nlinarith
  calc f ω * g ω ≤ ((1 + η') * f (ω + ζ)) * ((1 + η') * g (ω + ζ)) :=
        mul_le_mul a b (hg0 _) (by have := hf0 (ω + ζ); positivity)
    _ = ((1 + η') * (1 + η')) * (f (ω + ζ) * g (ω + ζ)) := by ring
    _ ≤ (1 + η) * (f (ω + ζ) * g (ω + ζ)) :=
        mul_le_mul_of_nonneg_right hsq (mul_nonneg (hf0 _) (hg0 _))

/-- **`1 + h*` varies slowly**: from `|h*| ≤ Cw_{γ'}` (`γ' > 0`) alone, since `h*(ω) → 0` as `|ω| → ∞` and `1+h* ≥ c`
is not even needed beyond positivity. (The paper's gradient bound on `h*` is not used.) -/
lemma HStar.slowVar_one_add {d : ℕ} {γ' : ℝ} (hs : HStar d γ') (hγ : 0 < γ') :
    SlowVar fun ω : EuclideanSpace ℝ (Fin d) => 1 + hs.h ω := by
  intro R η hη
  set ε := η / (2 + η) with hε
  have hε0 : 0 < ε := by positivity
  have hC := hs.C_nonneg
  have ht : Tendsto (fun t : ℝ => (1 + t) ^ (-γ')) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (hs.C + 1) by positivity)))
  have hsmall : ∀ ω : EuclideanSpace ℝ (Fin d), max T 0 ≤ ‖ω‖ → |hs.h ω| ≤ ε := by
    intro ω hω
    have h1 := hT ‖ω‖ ((le_max_left _ _).trans hω)
    have hw : wN γ' ‖ω‖ = (1 + ‖ω‖) ^ (-γ') := by simp [wN, abs_of_nonneg (norm_nonneg ω)]
    refine (hs.bd ω).trans ?_
    rw [hw]
    have hpos : 0 ≤ (1 + ‖ω‖) ^ (-γ') := by positivity
    calc hs.C * (1 + ‖ω‖) ^ (-γ') ≤ (hs.C + 1) * (1 + ‖ω‖) ^ (-γ') :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ ≤ (hs.C + 1) * (ε / (hs.C + 1)) := mul_le_mul_of_nonneg_left h1.le (by linarith)
      _ = ε := by field_simp
  refine ⟨max T 0 + |R|, fun ω ζ hω hζ => ?_⟩
  have hR : ‖ζ‖ ≤ |R| := hζ.trans (le_abs_self R)
  have h1 := hsmall ω ((le_add_of_nonneg_right (abs_nonneg R)).trans hω)
  have h2 : max T 0 ≤ ‖ω + ζ‖ := by
    have := norm_sub_norm_le ω (-ζ)
    rw [sub_neg_eq_add, norm_neg] at this
    have h3 : ‖ω‖ - ‖ζ‖ ≤ ‖ω + ζ‖ := by
      have := norm_add_le (ω + ζ) (-ζ); rw [add_neg_cancel_right, norm_neg] at this; linarith
    linarith
  have h4 := hsmall _ h2
  have e1 : (1 + η) * (1 - ε) = 1 + ε := by rw [hε]; field_simp; ring
  have := (abs_le.1 h1).2
  have := (abs_le.1 h4).1
  nlinarith

namespace P1ScoreFamily

variable {q r r' d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (A : AugCoord (P2Vec r) (P2Vec r'))
  (hs : HStar d P.γ')

/-- **The noisy data of the augmented family on the slice `t = 0` are those of the working family** (any norming
`Δ`): `Σₙ^{aug}(u, ι(η,0)) = Σₙ(u,η)`. So the likelihood maximised over a set of the slice is the working likelihood. -/
lemma augN_noisyCov_Sig_slice (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
    (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    ((P.augN A hs).noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n u (A.ι (η, 0)) =
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig n u η := by
  show specCov _ _ _ + _ = specCov _ _ _ + _
  congr 2
  funext ω
  show Real.exp ((P.augN A hs).ℓ _ (A.ι (η, 0)) ω) = Real.exp (P.ℓ _ η ω)
  rw [augN_ℓ_slice]
  rfl

/-- **`ass:score`(a), the `C²` clause, transfers** to the augmented family. -/
lemma augN_jointC2 (hJ : P.JointC2) : (P.augN A hs).JointC2 := by
  obtain ⟨hUo, hHo, hC⟩ := hJ
  refine ⟨hUo, (hHo.preimage A.π₁.continuous).inter (isOpen_Ioo.preimage A.π₂.continuous), fun ω => ?_⟩
  have h1 : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × P2Vec r' => P.ℓ p.1 (A.π₁ p.2) ω)
      (P.U ×ˢ (P.augN A hs).H') := by
    have hl : ContDiff ℝ 2 (fun p : (Fin q → ℝ) × P2Vec r' => (p.1, A.π₁ p.2)) :=
      contDiff_fst.prodMk (A.π₁.contDiff.comp contDiff_snd)
    exact (hC ω).comp hl.contDiffOn fun p hp => ⟨hp.1, hp.2.1⟩
  have h2 : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × P2Vec r' => Real.log (1 + A.π₂ p.2 * hs.h ω))
      (P.U ×ˢ (P.augN A hs).H') := by
    refine ContDiffOn.log ?_ fun p hp => (hs.one_add_pos P.γ'_nonneg hp.2.2 ω).ne'
    exact (contDiff_const.add ((A.π₂.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffOn
  exact h1.add h2

/-- **`ass:nlnondeg` at the truth transfers to the model `ϑ ↦ f_{ϑ,η₀}(1+h*)`** (`lem:semiaug`: its jet score symbols
are the working family's at `η₀`; `f_{ϑ₀,η₀}(1+h*)` varies slowly because `f_{ϑ₀,η₀}` does and `h* → 0`). -/
lemma augN_nlNondegAt (hnd : P.NlNondegAt P.η0) : (P.augN A hs).NlNondegAt (P.augN A hs).η0 := by
  obtain ⟨hslow, hdiff, hgrad, hbl, hgr⟩ := hnd
  have e : ∀ ω, (P.augN A hs).Dℓ (P.augN A hs).θ0 (P.augN A hs).η0 ω = P.Dℓ P.θ0 P.η0 ω := fun ω => by
    show P.Dℓ P.θ0 (A.π₁ (A.ι (P.η0, 1))) ω = _
    rw [A.π₁_ι]
  have hγ : 0 < P.γ' := by have := P.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := slowVar_mul_52f hslow (hs.slowVar_one_add hγ) (fun ω => (Real.exp_pos (P.ℓ P.θ0 P.η0 ω)).le)
      (fun ω => by linarith [hs.lo ω, hs.c_pos])
    refine fun R η hη => ?_
    obtain ⟨ρ, hρ⟩ := h R η hη
    refine ⟨ρ, fun ω ζ h1 h2 => ?_⟩
    show Real.exp ((P.augN A hs).ℓ P.θ0 (P.augN A hs).η0 ω) ≤
      (1 + η) * Real.exp ((P.augN A hs).ℓ P.θ0 (P.augN A hs).η0 (ω + ζ))
    rw [P.augN_exp_truth A hs, P.augN_exp_truth A hs]
    exact hρ ω ζ h1 h2
  · intro b; simp only [e]; exact hdiff b
  · simp only [e]; exact hgrad
  · simp only [e]; exact hbl
  · simp only [e]; exact hgr

end P1ScoreFamily

end MLEJets.Bridge
