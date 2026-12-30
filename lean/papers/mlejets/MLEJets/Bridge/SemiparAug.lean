import MLEJets.Bridge.P1MleDerived

/-!
# `lem:semiaug` (Part 1, conditional setting): the augmented family `f_{ϑ,η,t} = f_{ϑ,η}(1 + t h*)`

`supp/semipar.tex`, Setting of `thm:semipar`: the data have spectral density `f⋆ = f_{ϑ₀,η₀}(1+h*)` with
`|h*| ≤ C w_{γ'}`, `1 + h* ≥ c`; for `t ∈ [0,1]`, `f_{ϑ,η,t} = f_{ϑ,η}(1+th*)` is a parametric family with jet
coordinates `ϑ` and nuisance `(η,t)`; the truth is `(ϑ₀,η₀,1)`, the working family is the slice `t = 0`.

* `HStar d γ'`: the deviation `h*` (measurable, even — `f⋆` is a spectral density —, `|h*| ≤ C w_{γ'}`,
  `1+h* ≥ c > 0`). The gradient bound `|∇_ω h*| ≤ C w_{γ'} w₁` of the paper is not needed on this route.
* `HStar.δ`, `HStar.one_add_ge`: `1 + t h* ≥ min(1,c)/2` for `t ∈ (-δ, 1+δ)` (the paper's open interval).
* **`P1ScoreLocal'.aug`** (`lem:semiaug`): if the working family `P` satisfies `ass:ellip` (at its truth `(ϑ₀,η₀)`) and
  `ass:score`(a) on `U × H'` with nuisance order `γ'`, so does the augmented family, with nuisance `(η,t)`, the same jet
  coordinates and the same orders, on `U × (H' × (-δ,1+δ))`, truth `(ϑ₀,(η₀,1))`.
* `aug_Dℓ` (jet score symbols do not depend on `t`), `aug_ℓ_sub` (log-ratios of parameters with the same `t` are
  those of the working family), `aug_ℓ_zero` (the slice `t = 0` is the working family).
* `P1ScoreLocal'.aug_scoreC2`: the `C²` clause transfers.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **The deviation `h*` of `thm:semipar`**: `|h*| ≤ C w_{γ'}`, `1 + h* ≥ c > 0`, measurable and even. -/
structure HStar (d : ℕ) (γ' : ℝ) where
  h : EuclideanSpace ℝ (Fin d) → ℝ
  C : ℝ
  c : ℝ
  meas : Measurable h
  even : ∀ ω, h (-ω) = h ω
  c_pos : 0 < c
  bd : ∀ ω, |h ω| ≤ C * wN γ' ‖ω‖
  lo : ∀ ω, c ≤ 1 + h ω

namespace HStar

variable {γ' : ℝ} (hs : HStar d γ')

lemma C_nonneg : 0 ≤ hs.C := by
  have h := hs.bd 0
  have hw : wN γ' ‖(0 : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp [wN]
  rw [hw, mul_one] at h
  exact (abs_nonneg _).trans h

/-- `m₀ = min(1,c)`. -/
noncomputable def m0 : ℝ := min 1 hs.c

lemma m0_pos : 0 < hs.m0 := lt_min one_pos hs.c_pos

/-- The margin `δ = m₀ / (2(C+1))` of the open interval `(-δ, 1+δ)`. -/
noncomputable def δ : ℝ := hs.m0 / (2 * (hs.C + 1))

lemma δ_pos : 0 < hs.δ := div_pos hs.m0_pos (by linarith [hs.C_nonneg])

lemma δC_le : hs.δ * hs.C ≤ hs.m0 / 2 := by
  have hC := hs.C_nonneg
  have hm := hs.m0_pos
  unfold δ
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma abs_h_le (ω : EuclideanSpace ℝ (Fin d)) (hγ : 0 ≤ γ') : |hs.h ω| ≤ hs.C :=
  (hs.bd ω).trans (mul_le_of_le_one_right hs.C_nonneg (wN_le_one hγ _))

/-- **`1 + t h* ≥ m₀/2` on `(-δ, 1+δ)`** (`lem:semiaug`, proof). -/
lemma one_add_ge (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-hs.δ) (1 + hs.δ)) (ω : EuclideanSpace ℝ (Fin d)) :
    hs.m0 / 2 ≤ 1 + t * hs.h ω := by
  have hm := hs.m0_pos
  have hm1 : hs.m0 ≤ 1 := min_le_left _ _
  have hmc : hs.m0 ≤ hs.c := min_le_right _ _
  have hlo := hs.lo ω
  have hab := abs_le.1 (hs.abs_h_le ω hγ)
  have hδC := hs.δC_le
  have hδ := hs.δ_pos
  have hC := hs.C_nonneg
  obtain ⟨h1, h2⟩ := ht
  rcases le_or_gt t 0 with h0 | h0
  · -- `1 + th ≥ 1 - |t| C ≥ 1 - δC`
    have : -(hs.δ * hs.C) ≤ t * hs.h ω := by nlinarith
    linarith
  · rcases le_or_gt t 1 with h1' | h1'
    · -- convex combination of `1` and `1 + h`
      have : 1 + t * hs.h ω = (1 - t) * 1 + t * (1 + hs.h ω) := by ring
      rw [this]
      nlinarith
    · have : 1 + t * hs.h ω = (1 + hs.h ω) + (t - 1) * hs.h ω := by ring
      have h3 : -(hs.δ * hs.C) ≤ (t - 1) * hs.h ω := by nlinarith
      linarith

lemma one_add_pos (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-hs.δ) (1 + hs.δ)) (ω : EuclideanSpace ℝ (Fin d)) :
    0 < 1 + t * hs.h ω :=
  lt_of_lt_of_le (half_pos hs.m0_pos) (hs.one_add_ge hγ ht ω)

/-- `|∂_t log(1+th*)| = |h*/(1+th*)| ≤ (2C/m₀) w_{γ'}` on `(-δ,1+δ)`. -/
lemma ratio_le (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-hs.δ) (1 + hs.δ)) (ω : EuclideanSpace ℝ (Fin d)) :
    |hs.h ω / (1 + t * hs.h ω)| ≤ 2 * hs.C / hs.m0 * wN γ' ‖ω‖ := by
  have hp := hs.one_add_pos hγ ht ω
  have hg := hs.one_add_ge hγ ht ω
  have hm := hs.m0_pos
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hw : 0 ≤ wN γ' ‖ω‖ := wN_nonneg _ _
  have hb := hs.bd ω
  calc |hs.h ω| ≤ hs.C * wN γ' ‖ω‖ := hb
    _ = 2 * hs.C / hs.m0 * wN γ' ‖ω‖ * (hs.m0 / 2) := by field_simp
    _ ≤ 2 * hs.C / hs.m0 * wN γ' ‖ω‖ * (1 + t * hs.h ω) :=
        mul_le_mul_of_nonneg_left hg (by have := hs.C_nonneg; positivity)

end HStar

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d) (hs : HStar d P.γ')

/-- The augmented log-density `ℓ(ϑ,η,ω) + log(1 + t h*(ω))`. -/
noncomputable def augℓ (θ : Fin q → ℝ) (p : N × ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.ℓ θ p.1 ω + Real.log (1 + p.2 * hs.h ω)

/-- The augmented nuisance gradient `(ξ,τ) ↦ ∂_ηℓ·ξ + τ h*/(1+th*)`. -/
noncomputable def augDη (θ : Fin q → ℝ) (p : N × ℝ) (ω : EuclideanSpace ℝ (Fin d)) : N × ℝ →L[ℝ] ℝ :=
  (P.Dηℓ θ p.1 ω).comp (ContinuousLinearMap.fst ℝ N ℝ) +
    (hs.h ω / (1 + p.2 * hs.h ω)) • ContinuousLinearMap.snd ℝ N ℝ

lemma hasFDerivAt_log_aug {p : N × ℝ} (ω : EuclideanSpace ℝ (Fin d)) (hp : 0 < 1 + p.2 * hs.h ω) :
    HasFDerivAt (fun e : N × ℝ => Real.log (1 + e.2 * hs.h ω))
      ((hs.h ω / (1 + p.2 * hs.h ω)) • ContinuousLinearMap.snd ℝ N ℝ) p := by
  have h1 : HasFDerivAt (fun e : N × ℝ => 1 + e.2 * hs.h ω) (hs.h ω • ContinuousLinearMap.snd ℝ N ℝ) p := by
    have := ((ContinuousLinearMap.snd ℝ N ℝ).hasFDerivAt (x := p)).mul_const (hs.h ω)
    have h' := this.const_add 1
    refine h'.congr_fderiv ?_
    ext v <;> simp [mul_comm]
  have h2 := (Real.hasDerivAt_log hp.ne').comp_hasFDerivAt p h1
  refine h2.congr_fderiv ?_
  ext v <;> simp [div_eq_inv_mul, mul_comm]

/-- **`lem:semiaug`: the augmented family satisfies `ass:ellip` (at its truth) and `ass:score`(a)**, with nuisance
`(η,t) ∈ H' × (-δ,1+δ)`, the same jet coordinates and orders `γ`, `γ'`, `C_ℓ' = C_ℓ + 2C/m₀`. -/
noncomputable def aug : P1ScoreLocal' q (N × ℝ) d where
  ℓ := P.augℓ hs
  Dℓ θ p ω := P.Dℓ θ p.1 ω
  D2ℓ a θ p ω := P.D2ℓ a θ p.1 ω
  Dηℓ := P.augDη hs
  DηDℓ a θ p ω := (P.DηDℓ a θ p.1 ω).comp (ContinuousLinearMap.fst ℝ N ℝ)
  θ0 := P.θ0
  η0 := (P.η0, 1)
  s := P.s
  γ := P.γ
  γ' := P.γ'
  U := P.U
  H' := P.H' ×ˢ Ioo (-hs.δ) (1 + hs.δ)
  Cℓ := P.Cℓ + 2 * hs.C / hs.m0
  s_gt := P.s_gt
  γ_nonneg := P.γ_nonneg
  γ'_gt := P.γ'_gt
  U_open := P.U_open
  U_convex := P.U_convex
  H'_open := P.H'_open.prod isOpen_Ioo
  H'_convex := P.H'_convex.prod (convex_Ioo _ _)
  θ0_mem := P.θ0_mem
  η0_mem := ⟨P.η0_mem, by have := hs.δ_pos; constructor <;> linarith⟩
  Cℓ_nonneg := by have := hs.C_nonneg; have := hs.m0_pos; have := P.Cℓ_nonneg; positivity
  d1 θ hθ p hp ω := (P.d1 θ hθ p.1 hp.1 ω).add_const _
  d2 a θ hθ p hp ω := P.d2 a θ hθ p.1 hp.1 ω
  dη θ hθ p hp ω :=
    ((P.dη θ hθ p.1 hp.1 ω).comp p hasFDerivAt_fst).add
      (P.hasFDerivAt_log_aug hs ω (hs.one_add_pos P.γ'_nonneg hp.2 ω))
  dηd a θ hθ p hp ω := (P.dηd a θ hθ p.1 hp.1 ω).comp p hasFDerivAt_fst
  meas θ hθ p hp := (P.meas θ hθ p.1 hp.1).add
    ((measurable_const.add (measurable_const.mul hs.meas)).log)
  measD θ hθ p hp a := P.measD θ hθ p.1 hp.1 a
  even θ hθ p hp ω := by simp only [augℓ]; rw [P.even θ hθ p.1 hp.1 ω, hs.even ω]
  c0 := P.c0 * hs.c
  C0 := P.C0 * (1 + hs.C)
  c0_pos := mul_pos P.c0_pos hs.c_pos
  lo ω := by
    have hp : 0 < 1 + 1 * hs.h ω := by linarith [hs.lo ω, hs.c_pos]
    simp only [augℓ]
    rw [Real.exp_add, Real.exp_log hp, one_mul]
    have := P.lo ω
    have h2 := hs.lo ω
    calc P.c0 * hs.c * (1 + ‖ω‖) ^ (-P.s) = (P.c0 * (1 + ‖ω‖) ^ (-P.s)) * hs.c := by ring
      _ ≤ Real.exp (P.ℓ P.θ0 P.η0 ω) * (1 + hs.h ω) :=
          mul_le_mul this h2 hs.c_pos.le (Real.exp_pos _).le
  hi ω := by
    have hp : 0 < 1 + 1 * hs.h ω := by linarith [hs.lo ω, hs.c_pos]
    simp only [augℓ]
    rw [Real.exp_add, Real.exp_log hp, one_mul]
    have := P.hi ω
    have h2 : 1 + hs.h ω ≤ 1 + hs.C := by linarith [(abs_le.1 (hs.abs_h_le ω P.γ'_nonneg)).2]
    calc Real.exp (P.ℓ P.θ0 P.η0 ω) * (1 + hs.h ω) ≤ (P.C0 * (1 + ‖ω‖) ^ (-P.s)) * (1 + hs.C) :=
          mul_le_mul this h2 (by linarith) ((Real.exp_pos _).le.trans this)
      _ = P.C0 * (1 + hs.C) * (1 + ‖ω‖) ^ (-P.s) := by ring
  b1 θ hθ p hp a ω := by
    refine (P.b1 θ hθ p.1 hp.1 a ω).trans (mul_le_mul_of_nonneg_right ?_ (wN_nonneg _ _))
    have := hs.C_nonneg; have := hs.m0_pos; linarith [show 0 ≤ 2 * hs.C / hs.m0 by positivity]
  b2 θ hθ p hp a b ω := by
    refine (P.b2 θ hθ p.1 hp.1 a b ω).trans
      (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _)))
    have := hs.C_nonneg; have := hs.m0_pos; linarith [show 0 ≤ 2 * hs.C / hs.m0 by positivity]
  bη θ hθ p hp ω := by
    simp only [augDη]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(P.Dηℓ θ p.1 ω).comp (ContinuousLinearMap.fst ℝ N ℝ)‖ ≤ P.Cℓ * wN P.γ' ‖ω‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ N ℝ)).trans
          (P.bη θ hθ p.1 hp.1 ω))
    have h2 : ‖(hs.h ω / (1 + p.2 * hs.h ω)) • ContinuousLinearMap.snd ℝ N ℝ‖ ≤
        2 * hs.C / hs.m0 * wN P.γ' ‖ω‖ :=
      (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ N ℝ)).trans
          (by rw [Real.norm_eq_abs]; exact hs.ratio_le P.γ'_nonneg hp.2 ω))
    linarith
  bηd a θ hθ p hp ω := by
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ N ℝ)).trans
        (P.bηd a θ hθ p.1 hp.1 ω))).trans (mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _)))
    have := hs.C_nonneg; have := hs.m0_pos; linarith [show 0 ≤ 2 * hs.C / hs.m0 by positivity]

@[simp] lemma aug_ℓ (θ : Fin q → ℝ) (p : N × ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    (P.aug hs).ℓ θ p ω = P.ℓ θ p.1 ω + Real.log (1 + p.2 * hs.h ω) := rfl

/-- **The jet score symbols of the augmented family do not depend on `t`** (`lem:semiaug`). -/
lemma aug_Dℓ (θ : Fin q → ℝ) (p : N × ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    (P.aug hs).Dℓ θ p ω = P.Dℓ θ p.1 ω := rfl

/-- **Log-ratios of two parameters with the same `t` are those of the working family** (`lem:semiaug`). -/
lemma aug_ℓ_sub (θ θ' : Fin q → ℝ) (η η' : N) (t : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    (P.aug hs).ℓ θ (η, t) ω - (P.aug hs).ℓ θ' (η', t) ω = P.ℓ θ η ω - P.ℓ θ' η' ω := by
  simp only [aug_ℓ]; ring

/-- **The slice `t = 0` is the working family.** -/
lemma aug_ℓ_zero (θ : Fin q → ℝ) (η : N) (ω : EuclideanSpace ℝ (Fin d)) :
    (P.aug hs).ℓ θ (η, 0) ω = P.ℓ θ η ω := by simp

/-- At the truth `(η₀,1)` the augmented spectral density is `f_{ϑ,η₀}(1+h*)`. -/
lemma aug_exp_truth (θ : Fin q → ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp ((P.aug hs).ℓ θ (P.η0, 1) ω) = Real.exp (P.ℓ θ P.η0 ω) * (1 + hs.h ω) := by
  have hp : 0 < 1 + 1 * hs.h ω := by linarith [hs.lo ω, hs.c_pos]
  rw [aug_ℓ, Real.exp_add, Real.exp_log hp, one_mul]

/-- **The `C²` clause transfers** to the augmented family. -/
lemma aug_scoreC2 (hC : P.ScoreC2) : (P.aug hs).ScoreC2 := by
  intro ω
  have h1 : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × (N × ℝ) => P.ℓ p.1 p.2.1 ω)
      ((P.aug hs).U ×ˢ (P.aug hs).H') := by
    have hl : ContDiff ℝ 2 (fun p : (Fin q → ℝ) × (N × ℝ) => (p.1, p.2.1)) := by fun_prop
    exact (hC ω).comp hl.contDiffOn fun p hp => ⟨hp.1, hp.2.1⟩
  have h2 : ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × (N × ℝ) => Real.log (1 + p.2.2 * hs.h ω))
      ((P.aug hs).U ×ˢ (P.aug hs).H') := by
    refine ContDiffOn.log (by fun_prop) fun p hp => ?_
    exact (hs.one_add_pos P.γ'_nonneg hp.2.2 ω).ne'
  exact h1.add h2

end P1ScoreLocal'

end MLEJets.Bridge
