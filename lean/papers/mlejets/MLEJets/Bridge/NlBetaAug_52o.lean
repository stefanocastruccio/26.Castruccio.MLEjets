import MLEJets.NlBetaFamily
import MLEJets.Bridge.SemiparAug
import MLEJets.Bridge.SemiparGridCoord_52e
import MLEJets.Bridge.P2CNuisC3_51p
import MLEJets.Bridge.P2CNuisStabGen_51p

/-!
# `lem:semiaug` for a general `NlBetaFamily`: the augmented family `f_{ϑ,η}(1 + t h_⋆)`

`supp/semipar.tex`, Setting and `lem:semiaug`: with the data's spectral density `f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)`,
`|h_⋆| ≤ Cw_{γ'}`, `1 + h_⋆ ≥ c`, the augmented family `f_{ϑ,η,t} = f_{ϑ,η}(1+th_⋆)` has jet coordinates `ϑ` and
nuisance `(η,t)`; the working family is the slice `t = 0`, the truth is `(η₀,1)`. This file builds it for the general
non-linear-smoothness family `NlBetaFamily` of `prop:nlbeta` (the input of branch (iv) of `thm:semipar`, i.e.
`thm:part2`(c)), with the nuisance `(η,t)` read in `ℝ^{r+1}` through `augJ`, `augP`, `augL` (52e), and the deviation
`h_⋆` given by `Bridge.HStar d γ'` (measurable, even, `|h_⋆| ≤ Cw_{γ'}`, `1 + h_⋆ ≥ c`).

* **`NlBetaFamily.aug_52o P hs hγ t₀ ht₀`**: the augmented family as an `NlBetaFamily q (r+1) d`, with reference
  nuisance `(η₀,t₀)`, `t₀ ∈ [0,1]` (`t₀ = 0`: the working reference used in the proof of `thm:semipar`; `t₀ = 1`: the
  truth). All structure fields are proved: `ℓ_aug = ℓ + log(1+th_⋆)`; the jet score `Dℓ` is unchanged (so are `score_τ`
  and `score_β`); `lo`/`hi` at the reference with constants `c₀ min(1,c)`, `C₀(1+C)`; `even` from `h_⋆` even; `meas`
  from `h_⋆` measurable; `locDom` with `K(1+|t|C)`.
* Slice and ratio identities (`lem:semiaug`, last sentence): `aug_ℓ_slice_52o` (`t = 0` is the working family),
  `aug_ℓ_sub_52o` (log-ratios at the same `t` are the working ones), `aug_ℓ_ref_sub_52o`, `aug_Dℓ_ref_52o`,
  `aug_exp_ℓ_52o` (`f_aug = f(1+th_⋆)`).
* The noisy covariance of `prop:nlbeta` on the slice `t = 0` is the working one: `aug_noisyCov_F_slice_52o`,
  `aug_noisyCov_Sig_slice_52o`, `aug_noisyDF_slice_52o`, `aug_noisyCov_dSig_slice_52o`; off the slice,
  `aug_noisyCov_F_52o` (`F_aug = F(1+th_⋆)`).
* Transfer of the inputs of `ass:nlbeta`/`ass:F` (in the form of the round-52m package `NlBetaAss_52m`, field by
  field, with `H_aug = H × [0,1]`, `H'_aug = H' × (-δ,1+δ)`):
  - (i) two-sided power bound: `aug_twoSided_52o` (constants `c·min(1,c⋆)/2`, `C(1+2C⋆)`);
  - `ass:F`(i), (ii): `aug_Fβ_52o`, `aug_Fj_52o`, `aug_D2_52o`, `aug_F2jk_52o`, `aug_F2jβ_52o`, `aug_F2ββ_52o` (the jet
    score and its derivative do not depend on `t`);
  - nuisance bounds: `aug_nuisScoreBound_52o` (`∂_t log f = h_⋆/(1+th_⋆)`, bounded by `(2C⋆/m₀)w_{γ'}`),
    `aug_nuisMixed_52o` (the mixed derivatives in `(ϑ,t)` vanish);
  - `|∇_ω log f| ≤ C(1+|ω|)^{-1}`: `aug_gradω_52o` (needs `|∇_ω h_⋆| ≤ C w_{γ'} w₁`, the paper's gradient bound);
  - (ii) and (iv) at the reference: the score symbols at `(ϑ₀,(η₀,t₀))` and the spectral ratios at the reference
    nuisance are the working ones (`aug_Dℓ_ref_52o`, `aug_ℓ_ref_sub_52o`), for every `t₀ ∈ [0,1]`, the truth
    included;
  - (iii) the band separation: `aug_sep_52o` (`log(1+th_⋆)` moves the left side by `O(K^{-γ'}) = o((log K)^{-2})`;
    constant `c/2`).

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### The deviation `h_⋆` -/

namespace MLEJets.Bridge.HStar

open Set

variable {d : ℕ}

variable {γ' : ℝ} (hs : HStar d γ')

/-- `min(1,c) ≤ 1 + th_⋆ ≤ 1 + C` for `t ∈ [0,1]`. -/
lemma one_add_Icc_52o (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ω : EuclideanSpace ℝ (Fin d)) :
    hs.m0 ≤ 1 + t * hs.h ω ∧ 1 + t * hs.h ω ≤ 1 + hs.C := by
  have hm1 : hs.m0 ≤ 1 := min_le_left _ _
  have hmc : hs.m0 ≤ hs.c := min_le_right _ _
  have hlo := hs.lo ω
  have hab := abs_le.1 (hs.abs_h_le ω hγ)
  have hC := hs.C_nonneg
  obtain ⟨h0, h1⟩ := ht
  constructor
  · have e1 : t * hs.m0 ≤ t * (1 + hs.h ω) := mul_le_mul_of_nonneg_left (hmc.trans hlo) h0
    have e2 : (1 - t) * hs.m0 ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hm1 (by linarith)
    nlinarith
  · have e1 : t * hs.h ω ≤ t * hs.C := mul_le_mul_of_nonneg_left hab.2 h0
    nlinarith

lemma δ_le_one_52o : hs.δ ≤ 1 := by
  have hm1 : hs.m0 ≤ 1 := min_le_left _ _
  have hC := hs.C_nonneg
  unfold HStar.δ
  rw [div_le_one (by positivity)]
  linarith

lemma Icc_sub_Ioo_52o : Icc (0 : ℝ) 1 ⊆ Ioo (-hs.δ) (1 + hs.δ) := fun t ht =>
  ⟨by linarith [ht.1, hs.δ_pos], by linarith [ht.2, hs.δ_pos]⟩

lemma abs_le_two_of_Ioo_52o {t : ℝ} (ht : t ∈ Ioo (-hs.δ) (1 + hs.δ)) : |t| ≤ 2 := by
  have := hs.δ_le_one_52o
  rw [abs_le]; constructor <;> linarith [ht.1, ht.2]

/-- `m₀/2 ≤ 1 + th_⋆ ≤ 1 + 2C` on `(-δ, 1+δ)`. -/
lemma one_add_Ioo_52o (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-hs.δ) (1 + hs.δ)) (ω : EuclideanSpace ℝ (Fin d)) :
    hs.m0 / 2 ≤ 1 + t * hs.h ω ∧ 1 + t * hs.h ω ≤ 1 + 2 * hs.C := by
  refine ⟨hs.one_add_ge hγ ht ω, ?_⟩
  have h1 : t * hs.h ω ≤ |t| * |hs.h ω| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |t| * |hs.h ω| ≤ 2 * hs.C :=
    mul_le_mul (hs.abs_le_two_of_Ioo_52o ht) (hs.abs_h_le ω hγ) (abs_nonneg _) (by norm_num)
  linarith

end MLEJets.Bridge.HStar

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_PL augJ_mem_augSet augSet_convex
  augSet_compact augSet_mono opNorm_augP_le opNorm_augL_le)

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)



/-- `exp(log x) ≤ 1 + |x - 1|` (`exp(log x) = |x|` for `x ≠ 0`, `= 1` at `0`). -/
lemma exp_log_le_52o (x : ℝ) : Real.exp (Real.log x) ≤ 1 + |x - 1| := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [← Real.log_abs, Real.exp_log (abs_pos.2 hx)]
    have := abs_sub_abs_le_abs_sub x 1
    rw [abs_one] at this
    linarith

/-- `‖e‖ ≤ ‖augP e‖ + |augL e|` on `ℝ^{r+1}`. -/
lemma norm_le_augP_add_augL_52o {r : ℕ} (e : P2Vec (r + 1)) : ‖e‖ ≤ ‖augP e‖ + |augL e| := by
  have h1 : e = augJ (augP e) 0 + augJ 0 (augL e) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [augJ, SemiparGrid52e.augL_apply]
    · simp [augJ, SemiparGrid52e.augP_apply]
  have h2 : ‖augJ (augP e) (0 : ℝ)‖ = ‖augP e‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [augJ]
  have h3 : ‖augJ (0 : P2Vec r) (augL e)‖ = |augL e| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [augJ, Real.sqrt_sq_eq_abs]
  calc ‖e‖ = ‖augJ (augP e) 0 + augJ 0 (augL e)‖ := by rw [← h1]
    _ ≤ ‖augJ (augP e) (0 : ℝ)‖ + ‖augJ (0 : P2Vec r) (augL e)‖ := norm_add_le _ _
    _ = ‖augP e‖ + |augL e| := by rw [h2, h3]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ' : ℝ} (hs : HStar d γ')

/-- The augmented log-density `ℓ(ϑ,η,ω) + log(1 + t h_⋆(ω))`, `(η,t) = (augP e, augL e)`. -/
def augℓ_52o (θ : Fin q → ℝ) (e : P2Vec (r + 1)) (ω : E) : ℝ :=
  P.ℓ θ (augP e) ω + Real.log (1 + augL e * hs.h ω)

/-- **`lem:semiaug` for `NlBetaFamily`**: the augmented family `f_{ϑ,η}(1+th_⋆)` with nuisance `(η,t) ∈ ℝ^{r+1}`,
the same jet coordinates, and reference nuisance `(η₀,t₀)`, `t₀ ∈ [0,1]`. -/
def aug_52o (hγ : 0 ≤ γ') (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) 1) : NlBetaFamily q (r + 1) d where
  ℓ := P.augℓ_52o hs
  Dℓ θ e ω := P.Dℓ θ (augP e) ω
  ϑ0 := P.ϑ0
  η0 := augJ P.η0 t0
  iτ := P.iτ
  iβ := P.iβ
  τβ := P.τβ
  β0 := P.β0
  β0_eq := P.β0_eq
  dim_lt := P.dim_lt
  d1 θ e ω := (P.d1 θ (augP e) ω).add_const _
  meas θ e := (P.meas θ (augP e)).add
    (Real.measurable_log.comp (measurable_const.add (measurable_const.mul hs.meas)))
  measD θ e a := P.measD θ (augP e) a
  even θ e ω := by simp only [augℓ_52o, P.even, hs.even]
  c0 := P.c0 * hs.m0
  C0 := P.C0 * (1 + hs.C)
  c0_pos := mul_pos P.c0_pos hs.m0_pos
  lo ω := by
    show _ ≤ Real.exp (P.ℓ P.ϑ0 (augP (augJ P.η0 t0)) ω + Real.log (1 + augL (augJ P.η0 t0) * hs.h ω))
    rw [augP_J, augL_J]
    obtain ⟨h1, -⟩ := hs.one_add_Icc_52o hγ ht0 ω
    rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le hs.m0_pos h1)]
    calc P.c0 * hs.m0 * (1 + ‖ω‖) ^ (-(2 * P.β0)) = (P.c0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) * hs.m0 := by ring
      _ ≤ Real.exp (P.ℓ P.ϑ0 P.η0 ω) * (1 + t0 * hs.h ω) :=
        mul_le_mul (P.lo ω) h1 hs.m0_pos.le (Real.exp_pos _).le
  hi ω := by
    show Real.exp (P.ℓ P.ϑ0 (augP (augJ P.η0 t0)) ω + Real.log (1 + augL (augJ P.η0 t0) * hs.h ω)) ≤ _
    rw [augP_J, augL_J]
    obtain ⟨h1, h2⟩ := hs.one_add_Icc_52o hγ ht0 ω
    rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le hs.m0_pos h1)]
    have hC0 : 0 ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0)) := mul_nonneg P.C0_pos.le (by positivity)
    calc Real.exp (P.ℓ P.ϑ0 P.η0 ω) * (1 + t0 * hs.h ω) ≤ (P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) * (1 + hs.C) :=
          mul_le_mul (P.hi ω) h2 (lt_of_lt_of_le hs.m0_pos h1).le hC0
      _ = P.C0 * (1 + hs.C) * (1 + ‖ω‖) ^ (-(2 * P.β0)) := by ring
  score_τ θ e ω := P.score_τ θ (augP e) ω
  Cβ := P.Cβ
  score_β ω := by
    show |P.Dℓ P.ϑ0 (augP (augJ P.η0 t0)) ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ P.Cβ
    rw [augP_J]; exact P.score_β ω
  locDom θ e := by
    obtain ⟨ε, hε, K, s', hs', hK⟩ := P.locDom θ (augP e)
    have hK0 : 0 ≤ K := by
      have := (Real.exp_pos (P.ℓ θ (augP e) 0)).le.trans (hK θ (mem_ball_self hε) 0).1
      have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
      exact nonneg_of_mul_nonneg_left this h1
    have hC := hs.C_nonneg
    have hL1 : 1 ≤ 1 + |augL e| * hs.C := by nlinarith [abs_nonneg (augL e)]
    refine ⟨ε, hε, K * (1 + |augL e| * hs.C), s', hs', fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · show Real.exp (P.ℓ t (augP e) ω + Real.log (1 + augL e * hs.h ω)) ≤ _
      rw [Real.exp_add]
      have hlog : Real.exp (Real.log (1 + augL e * hs.h ω)) ≤ 1 + |augL e| * hs.C := by
        refine (exp_log_le_52o _).trans ?_
        have : |1 + augL e * hs.h ω - 1| = |augL e| * |hs.h ω| := by rw [add_sub_cancel_left, abs_mul]
        rw [this]
        have := mul_le_mul_of_nonneg_left (hs.abs_h_le ω hγ) (abs_nonneg (augL e))
        linarith
      calc Real.exp (P.ℓ t (augP e) ω) * Real.exp (Real.log (1 + augL e * hs.h ω))
          ≤ (K * (1 + ‖ω‖) ^ (-s')) * (1 + |augL e| * hs.C) :=
            mul_le_mul (hK t ht ω).1 hlog (Real.exp_pos _).le (mul_nonneg hK0 (by positivity))
        _ = K * (1 + |augL e| * hs.C) * (1 + ‖ω‖) ^ (-s') := by ring
    · have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
        have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
      calc |P.Dℓ t (augP e) ω (Pi.single a 1)| ≤ K * (1 + Real.log (1 + ‖ω‖)) := (hK t ht ω).2 a
        _ = K * (1 + Real.log (1 + ‖ω‖)) * 1 := by ring
        _ ≤ K * (1 + Real.log (1 + ‖ω‖)) * (1 + |augL e| * hs.C) :=
            mul_le_mul_of_nonneg_left hL1 (mul_nonneg hK0 hl0)
        _ = K * (1 + |augL e| * hs.C) * (1 + Real.log (1 + ‖ω‖)) := by ring

variable (hγ : 0 ≤ γ') (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) 1)

/-! ### `lem:semiaug`: slice, ratios, score symbols -/

lemma aug_ℓ_52o (θ : Fin q → ℝ) (e : P2Vec (r + 1)) (ω : E) :
    (P.aug_52o hs hγ t0 ht0).ℓ θ e ω = P.ℓ θ (augP e) ω + Real.log (1 + augL e * hs.h ω) := rfl

lemma aug_Dℓ_52o (θ : Fin q → ℝ) (e : P2Vec (r + 1)) :
    (P.aug_52o hs hγ t0 ht0).Dℓ θ e = P.Dℓ θ (augP e) := rfl

@[simp] lemma aug_ϑ0_52o : (P.aug_52o hs hγ t0 ht0).ϑ0 = P.ϑ0 := rfl
@[simp] lemma aug_η0_52o : (P.aug_52o hs hγ t0 ht0).η0 = augJ P.η0 t0 := rfl
@[simp] lemma aug_iτ_52o : (P.aug_52o hs hγ t0 ht0).iτ = P.iτ := rfl
@[simp] lemma aug_iβ_52o : (P.aug_52o hs hγ t0 ht0).iβ = P.iβ := rfl
@[simp] lemma aug_β0_52o : (P.aug_52o hs hγ t0 ht0).β0 = P.β0 := rfl

/-- **The slice `t = 0` is the working family.** -/
lemma aug_ℓ_slice_52o (θ : Fin q → ℝ) (η : P2Vec r) (ω : E) :
    (P.aug_52o hs hγ t0 ht0).ℓ θ (augJ η 0) ω = P.ℓ θ η ω := by
  rw [aug_ℓ_52o, augP_J, augL_J]; simp

/-- **Log-ratios of two parameters with the same `t` are those of the working family** (`lem:semiaug`). -/
lemma aug_ℓ_sub_52o (θ θ' : Fin q → ℝ) (e : P2Vec (r + 1)) (ω : E) :
    (P.aug_52o hs hγ t0 ht0).ℓ θ e ω - (P.aug_52o hs hγ t0 ht0).ℓ θ' e ω = P.ℓ θ (augP e) ω - P.ℓ θ' (augP e) ω := by
  rw [aug_ℓ_52o, aug_ℓ_52o]; ring

/-- The spectral ratios at the reference nuisance `(η₀,t₀)` are the working ones (`ass:nlbeta`(iv) integrand). -/
lemma aug_ℓ_ref_sub_52o (θ : Fin q → ℝ) (ω : E) :
    (P.aug_52o hs hγ t0 ht0).ℓ θ (P.aug_52o hs hγ t0 ht0).η0 ω -
        (P.aug_52o hs hγ t0 ht0).ℓ (P.aug_52o hs hγ t0 ht0).ϑ0 (P.aug_52o hs hγ t0 ht0).η0 ω =
      P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω := by
  rw [aug_ℓ_sub_52o, aug_η0_52o, augP_J]; rfl

/-- The jet score symbols at the reference `(ϑ₀,(η₀,t₀))` are the working ones (`ass:nlbeta`(ii) inputs). -/
lemma aug_Dℓ_ref_52o :
    (P.aug_52o hs hγ t0 ht0).Dℓ (P.aug_52o hs hγ t0 ht0).ϑ0 (P.aug_52o hs hγ t0 ht0).η0 = P.Dℓ P.ϑ0 P.η0 := by
  show P.Dℓ P.ϑ0 (augP (augJ P.η0 t0)) = _
  rw [augP_J]

/-- `f_aug = f·(1 + th_⋆)` where `1 + th_⋆ > 0`. -/
lemma aug_exp_ℓ_52o (θ : Fin q → ℝ) (e : P2Vec (r + 1)) (ω : E) (hpos : 0 < 1 + augL e * hs.h ω) :
    Real.exp ((P.aug_52o hs hγ t0 ht0).ℓ θ e ω) = Real.exp (P.ℓ θ (augP e) ω) * (1 + augL e * hs.h ω) := by
  rw [aug_ℓ_52o, Real.exp_add, Real.exp_log hpos]

/-! ### The noisy covariance on the slice `t = 0` -/

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n : ℕ, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

lemma aug_cpt_52o : (P.aug_52o hs hγ t0 ht0).cpt L Δ = P.cpt L Δ := rfl

lemma aug_cdir_52o : (P.aug_52o hs hγ t0 ht0).cdir L Δ = P.cdir L Δ := rfl

/-- **Off the slice**: the field spectral density of the augmented noisy model is `F·(1 + th_⋆)`. -/
lemma aug_noisyCov_F_52o (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) (t : ℝ) (ω : E)
    (hpos : 0 < 1 + t * hs.h ω) :
    ((P.aug_52o hs hγ t0 ht0).noisyCov L K xd Δ hΔ σ0sq hσ).F n u (augJ η t) ω =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).F n u η ω * (1 + t * hs.h ω) := by
  show Real.exp ((P.aug_52o hs hγ t0 ht0).ℓ (P.cpt L Δ n u) (augJ η t) ω) = Real.exp (P.ℓ (P.cpt L Δ n u) η ω) * _
  rw [aug_ℓ_52o, augP_J, augL_J, Real.exp_add, Real.exp_log hpos]

/-- **On the slice `t = 0`** the field spectral density of the augmented noisy model is the working one. -/
lemma aug_noisyCov_F_slice_52o (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) :
    ((P.aug_52o hs hγ t0 ht0).noisyCov L K xd Δ hΔ σ0sq hσ).F n u (augJ η 0) =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).F n u η := by
  funext ω
  show Real.exp ((P.aug_52o hs hγ t0 ht0).ℓ (P.cpt L Δ n u) (augJ η 0) ω) = Real.exp (P.ℓ (P.cpt L Δ n u) η ω)
  rw [aug_ℓ_slice_52o]

/-- **The covariance on the slice `t = 0` equals the working one**: `Σₙ^aug(u,(η,0)) = Σₙ(u,η)`. -/
lemma aug_noisyCov_Sig_slice_52o (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) :
    ((P.aug_52o hs hγ t0 ht0).noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u (augJ η 0) =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u η := by
  unfold P2CovData.Sig
  rw [aug_noisyCov_F_slice_52o]
  rfl

/-- The `u`-derivatives of the field density on the slice `t = 0` are the working ones. -/
lemma aug_noisyDF_slice_52o (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    (P.aug_52o hs hγ t0 ht0).noisyDF L Δ n (augJ η 0) a = P.noisyDF L Δ n η a := by
  unfold noisyDF
  split_ifs with h
  · rfl
  · funext ω
    show P.Dℓ P.ϑ0 (augP (augJ η 0)) ω _ * Real.exp ((P.aug_52o hs hγ t0 ht0).ℓ P.ϑ0 (augJ η 0) ω) = _
    rw [augP_J, aug_ℓ_slice_52o]
    rfl

/-- **The score matrices on the slice `t = 0` are the working ones**: `Σ'ₐ^aug((η,0)) = Σ'ₐ(η)`. -/
lemma aug_noisyCov_dSig_slice_52o (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    ((P.aug_52o hs hγ t0 ht0).noisyCov L K xd Δ hΔ σ0sq hσ).dSig n (augJ η 0) a =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).dSig n η a := by
  unfold P2CovData.dSig
  show (Δ n a)⁻¹ • (specCov volume (xd n) ((P.aug_52o hs hγ t0 ht0).noisyDF L Δ n (augJ η 0) a) + _) = _
  rw [aug_noisyDF_slice_52o]
  rfl

end NlBetaFamily

end MLEJets.NlBeta
