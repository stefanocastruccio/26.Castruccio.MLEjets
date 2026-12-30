import MLEJets.Bridge.NlBetaAug_52o

/-!
# `lem:semiaug` for `NlBetaFamily`: transfer of the `ass:nlbeta` / `ass:F` inputs to the augmented family

`supp/semipar.tex`, `lem:semiaug` and the proof of `thm:semipar`, branch (iv) (`thm:part2`(c), unknown smoothness with
measurement error): the hypotheses of `prop:nlbeta` for the augmented family `f_{ϑ,η}(1+th_⋆)` with nuisance `(η,t)`
come from those of the working family. Each lemma below transfers one input, in the form of the corresponding field of
the round-52m hypothesis package `NlBetaAss_52m` (stated here without importing it), with

* `H_aug = H × [0,1]` (`augSet H (Icc 0 1)`) and `H'_aug = H' × (-δ, 1+δ)` (`augSet H' (Ioo (-δ) (1+δ))`, the paper's
  open interval, `δ = HStar.δ`), and `D²ℓ_aug(ϑ,(η,t)) = D²ℓ(ϑ,η)` (`augD2ℓ_52o`):

| `ass:nlbeta` / `ass:F` input | transfer |
|---|---|
| (i) two-sided power bound on `Θ' × H'` | `aug_twoSided_52o` (`1 + th_⋆ ∈ [m₀/2, 1+2C⋆]`) |
| `ass:F`(i): `∂_β`, `∂_j` scores | `aug_Fβ_52o`, `aug_Fj_52o` (scores do not depend on `t`) |
| `ass:F`(ii): second derivatives | `aug_D2_52o`, `aug_F2jk_52o`, `aug_F2jβ_52o`, `aug_F2ββ_52o` |
| nuisance score bound `|∂_{(η,t)} log f_{ϑ₀,·}| ≤ Cw_{γ'}` (`NuisScoreBound`, 51p) | `aug_nuisScoreBound_52o` (`∂_t log f = h_⋆/(1+th_⋆)`) |
| mixed bound `|∂_{(η,t)}∂_a log f| ≤ Cw_{γ'}` | `aug_nuisMixed_52o` (the `(ϑ,t)` mixed derivatives vanish) |
| `|∇_ω log f| ≤ C(1+|ω|)^{-1}` | `aug_gradω_52o` (with `|∇_ω h_⋆| ≤ Cw_{γ'}w₁`) |
| (ii) nondegeneracy, (iv) identifiability at the reference | `aug_Dℓ_ref_52o`, `aug_ℓ_ref_sub_52o` (52o, `NlBetaAug_52o`): the score symbols and spectral ratios at `(ϑ₀,(η₀,t₀))` are the working ones, every `t₀ ∈ [0,1]` |
| (iii) separation on bands | **`aug_sep_52o`**: the left side moves by `O(K^{-γ'}) = o((log K)^{-2})`; constant `c/2` |

The constants of the transferred inputs are `c·m₀/2 ≤ c` (lower) and `C(1+2C⋆) ≥ C` (upper); in a single package one
takes the smaller lower and larger upper constant.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_PL augJ_mem_augSet augSet_convex
  augSet_compact augSet_mono opNorm_augP_le opNorm_augL_le)

/-! ### Two elementary inequalities -/

namespace MLEJets.NlBeta

/-- `|log u − log v| ≤ |u − v|/m` for `u, v ≥ m > 0`. -/
lemma abs_log_sub_log_le_52o {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / m := by
  have hu0 : 0 < u := hm.trans_le hu
  have hv0 : 0 < v := hm.trans_le hv
  have key : ∀ a b : ℝ, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb
    have ha0 : 0 < a := hm.trans_le ha
    have hb0 : 0 < b := hm.trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne', div_le_div_iff₀ hb0 hm]
    have h1 : (a - b) * m ≤ |a - b| * m := mul_le_mul_of_nonneg_right (le_abs_self _) hm.le
    have h2 : |a - b| * m ≤ |a - b| * b := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    linarith
  rw [abs_le]
  constructor
  · have := key v u hv hu
    rw [abs_sub_comm] at this
    linarith
  · exact key u v hu hv

/-- `|min(x²,1) − min(y²,1)| ≤ 2|x − y|`. -/
lemma abs_min_sq_one_sub_le_52o (x y : ℝ) : |min (x ^ 2) 1 - min (y ^ 2) 1| ≤ 2 * |x - y| := by
  have hrep : ∀ z : ℝ, min (z ^ 2) 1 = (min |z| 1) ^ 2 := by
    intro z
    rcases le_total |z| 1 with h | h
    · rw [min_eq_left h, ← sq_abs, min_eq_left]
      nlinarith [abs_nonneg z]
    · rw [min_eq_right h, one_pow, min_eq_right]
      nlinarith [abs_nonneg z, sq_abs z]
  rw [hrep, hrep]
  set a := min |x| 1
  set b := min |y| 1
  have ha0 : 0 ≤ a := le_min (abs_nonneg _) zero_le_one
  have hb0 : 0 ≤ b := le_min (abs_nonneg _) zero_le_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb1 : b ≤ 1 := min_le_right _ _
  have hab : |a - b| ≤ |x - y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact abs_abs_sub_abs_le_abs_sub x y
  have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
  calc |a - b| * (a + b) ≤ |x - y| * 2 := mul_le_mul hab (by linarith) (by linarith) (abs_nonneg _)
    _ = 2 * |x - y| := by ring

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ') (t0 : ℝ)
  (ht0 : t0 ∈ Icc (0 : ℝ) 1)

/-- The second derivatives of the augmented score: those of the working family at `η` (they do not depend on `t`). -/
def augD2ℓ_52o (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (θ : Fin q → ℝ)
    (e : P2Vec (r + 1)) (ω : E) (a : Fin q) : (Fin q → ℝ) →L[ℝ] ℝ :=
  D2ℓ θ (augP e) ω a

/-! ### (i): the two-sided power bound -/

/-- **`ass:nlbeta`(i) for the augmented family** on `Θ' × H' × (-δ,1+δ)`: `1 + th_⋆ ∈ [m₀/2, 1 + 2C⋆]`. -/
theorem aug_twoSided_52o {Θ' : Set (Fin q → ℝ)} {H' : Set (P2Vec r)} {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω : E, c * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ η ω) ∧
      Real.exp (P.ℓ θ η ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))) :
    ∀ θ ∈ Θ', ∀ e ∈ augSet H' (Ioo (-hs.δ) (1 + hs.δ)), ∀ ω : E,
      c * (hs.m0 / 2) * (1 + ‖ω‖) ^ (-(2 * θ (P.aug_52o hs hγ t0 ht0).iβ)) ≤
          Real.exp ((P.aug_52o hs hγ t0 ht0).ℓ θ e ω) ∧
        Real.exp ((P.aug_52o hs hγ t0 ht0).ℓ θ e ω) ≤
          C * (1 + 2 * hs.C) * (1 + ‖ω‖) ^ (-(2 * θ (P.aug_52o hs hγ t0 ht0).iβ)) := by
  intro θ hθ e he ω
  obtain ⟨h1, h2⟩ := h θ hθ (augP e) he.1 ω
  obtain ⟨g1, g2⟩ := hs.one_add_Ioo_52o hγ he.2 ω
  have hm := hs.m0_pos
  have hpos : 0 < 1 + augL e * hs.h ω := lt_of_lt_of_le (by linarith) g1
  rw [P.aug_exp_ℓ_52o hs hγ t0 ht0 θ e ω hpos, aug_iβ_52o]
  have hw : 0 ≤ (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by positivity
  constructor
  · calc c * (hs.m0 / 2) * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) = (c * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))) * (hs.m0 / 2) := by
          ring
      _ ≤ Real.exp (P.ℓ θ (augP e) ω) * (1 + augL e * hs.h ω) :=
          mul_le_mul h1 g1 (by linarith) (Real.exp_pos _).le
  · have hCw : 0 ≤ C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := (Real.exp_pos _).le.trans h2
    calc Real.exp (P.ℓ θ (augP e) ω) * (1 + augL e * hs.h ω) ≤ (C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))) * (1 + 2 * hs.C) :=
          mul_le_mul h2 g2 hpos.le hCw
      _ = C * (1 + 2 * hs.C) * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by ring

/-! ### `ass:F`(i), (ii): the jet scores and their derivatives do not depend on `t` -/

variable {Θ' : Set (Fin q → ℝ)} {H' : Set (P2Vec r)} {T : Set ℝ} {C : ℝ} {γ : Fin q → ℝ}

theorem aug_Fβ_52o
    (h : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω : E, |P.Dℓ θ η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ C) :
    ∀ θ ∈ Θ', ∀ e ∈ augSet H' T, ∀ ω : E,
      |(P.aug_52o hs hγ t0 ht0).Dℓ θ e ω (Pi.single (P.aug_52o hs hγ t0 ht0).iβ 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ C :=
  fun θ hθ e he ω => h θ hθ (augP e) he.1 ω

theorem aug_Fj_52o
    (h : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω : E,
      |P.Dℓ θ η ω (Pi.single j 1)| ≤ C * GaussianLean.R1.wP (γ j) ω) :
    ∀ θ ∈ Θ', ∀ e ∈ augSet H' T, ∀ j, j ≠ (P.aug_52o hs hγ t0 ht0).iτ → j ≠ (P.aug_52o hs hγ t0 ht0).iβ →
      ∀ ω : E, |(P.aug_52o hs hγ t0 ht0).Dℓ θ e ω (Pi.single j 1)| ≤ C * GaussianLean.R1.wP (γ j) ω :=
  fun θ hθ e he j hj1 hj2 ω => h θ hθ (augP e) he.1 j hj1 hj2 ω

variable {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

theorem aug_D2_52o
    (h : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ (ω : E) a, HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single a 1)) (D2ℓ θ η ω a) θ) :
    ∀ θ ∈ Θ', ∀ e ∈ augSet H' T, ∀ (ω : E) a,
      HasFDerivAt (fun t => (P.aug_52o hs hγ t0 ht0).Dℓ t e ω (Pi.single a 1)) (augD2ℓ_52o D2ℓ θ e ω a) θ :=
  fun θ hθ e he ω a => h θ hθ (augP e) he.1 ω a

theorem aug_F2jk_52o
    (h : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ (ω : E) j k, j ≠ P.iτ → j ≠ P.iβ → k ≠ P.iτ → k ≠ P.iβ →
      |D2ℓ θ η ω j (Pi.single k 1)| ≤ C * (GaussianLean.R1.wP (γ j) ω * GaussianLean.R1.wP (γ k) ω)) :
    ∀ θ ∈ Θ', ∀ e ∈ augSet H' T, ∀ (ω : E) j k, j ≠ (P.aug_52o hs hγ t0 ht0).iτ →
      j ≠ (P.aug_52o hs hγ t0 ht0).iβ → k ≠ (P.aug_52o hs hγ t0 ht0).iτ → k ≠ (P.aug_52o hs hγ t0 ht0).iβ →
      |augD2ℓ_52o D2ℓ θ e ω j (Pi.single k 1)| ≤
        C * (GaussianLean.R1.wP (γ j) ω * GaussianLean.R1.wP (γ k) ω) :=
  fun θ hθ e he ω j k h1 h2 h3 h4 => h θ hθ (augP e) he.1 ω j k h1 h2 h3 h4

theorem aug_F2jβ_52o
    (h : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ (ω : E) j, j ≠ P.iτ → j ≠ P.iβ →
      |D2ℓ θ η ω j (Pi.single P.iβ 1)| ≤ C * GaussianLean.R1.wP (γ j) ω ∧
      |D2ℓ θ η ω P.iβ (Pi.single j 1)| ≤ C * GaussianLean.R1.wP (γ j) ω) :
    ∀ θ ∈ Θ', ∀ e ∈ augSet H' T, ∀ (ω : E) j, j ≠ (P.aug_52o hs hγ t0 ht0).iτ → j ≠ (P.aug_52o hs hγ t0 ht0).iβ →
      |augD2ℓ_52o D2ℓ θ e ω j (Pi.single (P.aug_52o hs hγ t0 ht0).iβ 1)| ≤ C * GaussianLean.R1.wP (γ j) ω ∧
      |augD2ℓ_52o D2ℓ θ e ω (P.aug_52o hs hγ t0 ht0).iβ (Pi.single j 1)| ≤ C * GaussianLean.R1.wP (γ j) ω :=
  fun θ hθ e he ω j h1 h2 => h θ hθ (augP e) he.1 ω j h1 h2

theorem aug_F2ββ_52o
    (h : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω : E, |D2ℓ θ η ω P.iβ (Pi.single P.iβ 1)| ≤ C) :
    ∀ θ ∈ Θ', ∀ e ∈ augSet H' T, ∀ ω : E,
      |augD2ℓ_52o D2ℓ θ e ω (P.aug_52o hs hγ t0 ht0).iβ (Pi.single (P.aug_52o hs hγ t0 ht0).iβ 1)| ≤ C :=
  fun θ hθ e he ω => h θ hθ (augP e) he.1 ω

/-! ### The nuisance bounds -/

/-- **The nuisance score bound for the augmented family** (`ass:scorebounds`, nuisance `(η,t)`):
`∂_{(η,t)} log f_{ϑ₀,η,t} = (∂_η log f_{ϑ₀,η}, h_⋆/(1+th_⋆))`, bounded by `(C_η + 2C⋆/m₀)w_{γ'}` on
`H' × (-δ,1+δ)`, which has radius `R_H + 2` about `(η₀,t₀)`. -/
theorem aug_nuisScoreBound_52o {H : Set (P2Vec r)} {Cη RH : ℝ} (h : P.NuisScoreBound H H' γ' Cη RH) :
    (P.aug_52o hs hγ t0 ht0).NuisScoreBound (augSet H (Icc (0 : ℝ) 1)) (augSet H' (Ioo (-hs.δ) (1 + hs.δ))) γ'
      (Cη + 2 * hs.C / hs.m0) (RH + 2) where
  gt := h.gt
  convex := augSet_convex h.convex (convex_Ioo _ _)
  sub := augSet_mono h.sub hs.Icc_sub_Ioo_52o
  mem := augJ_mem_augSet.2 ⟨h.mem, hs.Icc_sub_Ioo_52o ht0⟩
  bd := by
    intro e he
    show ‖e - augJ P.η0 t0‖ ≤ RH + 2
    refine (norm_le_augP_add_augL_52o _).trans ?_
    rw [map_sub, map_sub, augP_J, augL_J]
    have h1 := h.bd (augP e) he.1
    have h2 : |augL e - t0| ≤ 2 := by
      have := hs.δ_le_one_52o
      obtain ⟨a1, a2⟩ := he.2
      rw [abs_le]; constructor <;> linarith [ht0.1, ht0.2]
    linarith
  deriv := by
    intro e he ω
    obtain ⟨D, hD, hDb⟩ := h.deriv (augP e) he.1 ω
    have hpos : 0 < 1 + augL e * hs.h ω := hs.one_add_pos hγ he.2 ω
    have hlin : HasFDerivAt (fun e' : P2Vec (r + 1) => 1 + augL e' * hs.h ω) (hs.h ω • augL) e := by
      have h1 := ((augL : P2Vec (r + 1) →L[ℝ] ℝ).hasFDerivAt (x := e)).mul_const (hs.h ω)
      refine (h1.const_add 1).congr_fderiv ?_
      ext v; simp
    have hlog := (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt e hlin
    have hP : HasFDerivWithinAt (fun e' : P2Vec (r + 1) => P.ℓ P.ϑ0 (augP e') ω) (D.comp augP)
        (augSet H' (Ioo (-hs.δ) (1 + hs.δ))) e :=
      hD.comp e (augP.hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.1)
    refine ⟨_, hP.add hlog.hasFDerivWithinAt, ?_⟩
    have hr := hs.ratio_le hγ he.2 ω
    have hwP := wP_eq_wN γ' ω
    calc ‖D.comp augP + (1 + augL e * hs.h ω)⁻¹ • (hs.h ω • augL)‖
        ≤ ‖D.comp augP‖ + ‖(1 + augL e * hs.h ω)⁻¹ • (hs.h ω • (augL : P2Vec (r + 1) →L[ℝ] ℝ))‖ := norm_add_le _ _
      _ ≤ ‖D‖ * 1 + |hs.h ω / (1 + augL e * hs.h ω)| * 1 := by
          refine add_le_add ((D.opNorm_comp_le augP).trans
            (mul_le_mul_of_nonneg_left opNorm_augP_le (norm_nonneg _))) ?_
          rw [smul_smul, norm_smul, Real.norm_eq_abs, ← div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left opNorm_augL_le (abs_nonneg _)
      _ ≤ Cη * GaussianLean.R1.wP γ' ω + 2 * hs.C / hs.m0 * wN γ' ‖ω‖ := by
          rw [mul_one, mul_one]; exact add_le_add hDb hr
      _ = (Cη + 2 * hs.C / hs.m0) * GaussianLean.R1.wP γ' ω := by rw [hwP]; ring

/-- **The mixed bound for the augmented family**: `∂_{(η,t)}∂_a log f_{ϑ₀,η,t} = (∂_η∂_a log f_{ϑ₀,η}, 0)`. -/
theorem aug_nuisMixed_52o {C' : ℝ}
    (h : ∀ η ∈ H', ∀ (ω : E) a, ∃ G : P2Vec r →L[ℝ] ℝ,
      HasFDerivWithinAt (fun e => P.Dℓ P.ϑ0 e ω (Pi.single a 1)) G H' η ∧ ‖G‖ ≤ C' * GaussianLean.R1.wP γ' ω) :
    ∀ e ∈ augSet H' T, ∀ (ω : E) a, ∃ G : P2Vec (r + 1) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun e => (P.aug_52o hs hγ t0 ht0).Dℓ (P.aug_52o hs hγ t0 ht0).ϑ0 e ω (Pi.single a 1)) G
        (augSet H' T) e ∧ ‖G‖ ≤ C' * GaussianLean.R1.wP γ' ω := by
  intro e he ω a
  obtain ⟨G, hG, hGb⟩ := h (augP e) he.1 ω a
  refine ⟨G.comp augP, hG.comp e (augP.hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.1), ?_⟩
  exact ((G.opNorm_comp_le augP).trans (mul_le_mul_of_nonneg_left opNorm_augP_le (norm_nonneg _))).trans
    (by rw [mul_one]; exact hGb)

/-- **`|∇_ω log f| ≤ C(1+|ω|)^{-1}` for the augmented family**, given the paper's `|∇_ω h_⋆| ≤ C_g w_{γ'} w₁`:
`∇_ω log(1+th_⋆) = t∇_ωh_⋆/(1+th_⋆)`, `|t| ≤ 2`, `1 + th_⋆ ≥ m₀/2`, `w_{γ'} ≤ 1`. -/
theorem aug_gradω_52o {C' Cg : ℝ} (hCg : 0 ≤ Cg)
    (h : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω : E, ∃ G : E →L[ℝ] ℝ, HasFDerivAt (P.ℓ θ η) G ω ∧ ‖G‖ ≤ C' * (1 + ‖ω‖)⁻¹)
    (hg : ∀ ω : E, ∃ G : E →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹)) :
    ∀ θ ∈ Θ', ∀ e ∈ augSet H' (Ioo (-hs.δ) (1 + hs.δ)), ∀ ω : E, ∃ G : E →L[ℝ] ℝ,
      HasFDerivAt ((P.aug_52o hs hγ t0 ht0).ℓ θ e) G ω ∧ ‖G‖ ≤ (C' + 4 * Cg / hs.m0) * (1 + ‖ω‖)⁻¹ := by
  intro θ hθ e he ω
  obtain ⟨G1, hG1, hG1b⟩ := h θ hθ (augP e) he.1 ω
  obtain ⟨Gh, hGh, hGhb⟩ := hg ω
  obtain ⟨g1, -⟩ := hs.one_add_Ioo_52o hγ he.2 ω
  have hm := hs.m0_pos
  have hx : 0 < 1 + augL e * hs.h ω := lt_of_lt_of_le (by linarith) g1
  have hin : HasFDerivAt (fun ω' : E => 1 + augL e * hs.h ω') (augL e • Gh) ω :=
    (hGh.const_mul (augL e)).const_add 1
  have hlog := (Real.hasDerivAt_log hx.ne').comp_hasFDerivAt ω hin
  refine ⟨_, hG1.add hlog, ?_⟩
  have hw1 : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
  have hwP1 : GaussianLean.R1.wP γ' ω ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hwP0 : 0 ≤ GaussianLean.R1.wP γ' ω := by unfold GaussianLean.R1.wP; positivity
  have hxinv : (1 + augL e * hs.h ω)⁻¹ ≤ 2 / hs.m0 := by
    have := inv_anti₀ (by linarith : (0 : ℝ) < hs.m0 / 2) g1
    rwa [inv_div] at this
  have ht2 := hs.abs_le_two_of_Ioo_52o he.2
  have hGh' : ‖Gh‖ ≤ Cg * (1 + ‖ω‖)⁻¹ :=
    hGhb.trans (mul_le_mul_of_nonneg_left (by nlinarith) hCg)
  calc ‖G1 + (1 + augL e * hs.h ω)⁻¹ • (augL e • Gh)‖
      ≤ ‖G1‖ + ‖(1 + augL e * hs.h ω)⁻¹ • (augL e • Gh)‖ := norm_add_le _ _
    _ = ‖G1‖ + (1 + augL e * hs.h ω)⁻¹ * (|augL e| * ‖Gh‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx)]
    _ ≤ C' * (1 + ‖ω‖)⁻¹ + 2 / hs.m0 * (2 * (Cg * (1 + ‖ω‖)⁻¹)) := by
        refine add_le_add hG1b (mul_le_mul hxinv (mul_le_mul ht2 hGh' (norm_nonneg _) (by norm_num))
          (by positivity) (by positivity))
    _ = (C' + 4 * Cg / hs.m0) * (1 + ‖ω‖)⁻¹ := by ring

/-! ### The nuisance sets -/

/-- **The augmented nuisance set `H × [0,1]`** (proof of `thm:semipar`, "compact and convex ... it contains the truth
`(η₀,1)` and the slice `H × {0}`"), inside `H' × (-δ,1+δ)`, and containing the reference `(η₀,t₀)`. -/
theorem aug_Hset_52o {H : Set (P2Vec r)} (hH : IsCompact H) (hHc : Convex ℝ H) (hη0 : P.η0 ∈ H) (hHH' : H ⊆ H') :
    IsCompact (augSet H (Icc (0 : ℝ) 1)) ∧ Convex ℝ (augSet H (Icc (0 : ℝ) 1)) ∧
      (P.aug_52o hs hγ t0 ht0).η0 ∈ augSet H (Icc (0 : ℝ) 1) ∧ augJ P.η0 1 ∈ augSet H (Icc (0 : ℝ) 1) ∧
      (∀ η ∈ H, augJ η 0 ∈ augSet H (Icc (0 : ℝ) 1)) ∧
      augSet H (Icc (0 : ℝ) 1) ⊆ augSet H' (Ioo (-hs.δ) (1 + hs.δ)) :=
  ⟨augSet_compact hH isCompact_Icc, augSet_convex hHc (convex_Icc _ _), augJ_mem_augSet.2 ⟨hη0, ht0⟩,
    augJ_mem_augSet.2 ⟨hη0, ⟨zero_le_one, le_rfl⟩⟩, fun η hη => augJ_mem_augSet.2 ⟨hη, ⟨le_rfl, zero_le_one⟩⟩,
    augSet_mono hHH' hs.Icc_sub_Ioo_52o⟩

end NlBetaFamily

end MLEJets.NlBeta
