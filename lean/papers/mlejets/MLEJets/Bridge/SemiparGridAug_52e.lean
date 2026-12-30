import MLEJets.Bridge.SemiparGridCoord_52e

/-!
# `thm:semipar`, grid branches: the augmented grid model `f_{ϑ,η}(1 + t h_⋆)`

`supp/semipar.tex`, Setting and `lem:semiaug`: for the working grid model `M : P3FoldModelABH q r d` (densities
`f_{ϑ,η}`, Assumptions A–B on `U × H`) and a deviation `h_⋆` with
`|h_⋆| ≤ C w_{γ'}`, `|∇_ω h_⋆| ≤ C w_{γ'} w_1`, `1 + h_⋆ ≥ c` (`HStar`), the augmented family
`f_{ϑ,η,t} = f_{ϑ,η}(1 + t h_⋆)` with nuisance `(η,t) ∈ H × [0,1] ⊆ ℝ^{r+1}` is again a `P3FoldModelABH`
(`HStar.aug`), with

* the same jet coordinates, `U`, grid, norming and noise;
* base nuisance `(η₀, 0)` (the working family: the paper's reference nuisance `(η₀,0)` of `thm:nuislan`(a));
* the truth `(η₀, 1)` in its nuisance set `H × [0,1]` (`HStar.aug_truth_mem`);
* Assumptions A–B on `U × (H × [0,1])` with constants `c·min(1,c_⋆)`, `C(1+C_⋆)`, the same `A` and `s`
  (`lem:semiaug`: the jet score symbols do not depend on `t`).

Pointwise facts on the factor `1 + t h_⋆` (`HStar.fac_*`): on `t ∈ [0,1]` it lies in `[min(1,c_⋆), 1 + C_⋆]`, and on
the open interval `t ∈ (-δ, 1+δ)`, `δ = c_l/(C_⋆+1)`, `c_l = min(1,c_⋆)/2`, it is at least `c_l` (the paper's
"`(-δ, 1+δ)` for small `δ`").

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set Filter Topology MeasureTheory GaussianLean.Skeleton

variable {q r d : ℕ}

/-- **The deviation `h_⋆` of `thm:semipar`** (`supp/semipar.tex`, Setting): `|h_⋆| ≤ C w_{γ'}`,
`|∇_ω h_⋆| ≤ C w_{γ'} w_1`, `1 + h_⋆ ≥ c > 0`, in the Euclidean weights `w_γ(ω) = (1+|ω|)^{-γ}` of Assumptions
A–B. Evenness of `h_⋆` is evenness of the true spectral density `f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)` (a real field), given that
of `f_{ϑ₀,η₀}`. -/
structure HStar (hs : (Fin d → ℝ) → ℝ) (hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (γ' ch Ch : ℝ) : Prop where
  γ'_nonneg : 0 ≤ γ'
  ch_pos : 0 < ch
  lower : ∀ ω, ch ≤ 1 + hs ω
  bd : ∀ ω, |hs ω| ≤ Ch * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ')
  deriv : ∀ ω, HasFDerivAt hs (hs' ω) ω
  deriv_bd : ∀ ω, ‖hs' ω‖ ≤ Ch * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
    (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)⁻¹
  even : ∀ ω, hs (-ω) = hs ω

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch)
include hH

omit hH in
lemma wt_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ω : Fin d → ℝ) :
    (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ) ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))])
    (by linarith)

lemma Ch_nonneg : 0 ≤ Ch := by
  have h := hH.bd 0
  have hw : 0 < (1 + ‖(WithLp.toLp 2 (0 : Fin d → ℝ) : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') :=
    rpow_pos_of_pos (by positivity) _
  by_contra hc
  push Not at hc
  have : Ch * (1 + ‖(WithLp.toLp 2 (0 : Fin d → ℝ) : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') < 0 :=
    mul_neg_of_neg_of_pos hc hw
  linarith [abs_nonneg (hs 0)]

lemma abs_hs_le (ω : Fin d → ℝ) : |hs ω| ≤ Ch :=
  (hH.bd ω).trans (mul_le_of_le_one_right hH.Ch_nonneg (wt_le_one hH.γ'_nonneg ω))

lemma measurable : Measurable hs :=
  (continuous_iff_continuousAt.2 fun ω => (hH.deriv ω).continuousAt).measurable

omit hH in
/-- The lower constant `c_l = min(1,c_⋆)/2` on the open interval. -/
noncomputable def cl (_ : HStar hs hs' γ' ch Ch) : ℝ := min 1 ch / 2

omit hH in
/-- The half-width `δ = c_l/(C_⋆+1)` of the open interval `(-δ, 1+δ)`. -/
noncomputable def δ (_ : HStar hs hs' γ' ch Ch) : ℝ := min 1 ch / 2 / (Ch + 1)

lemma δ_eq : hH.δ = hH.cl / (Ch + 1) := rfl

lemma min_pos : 0 < min 1 ch := lt_min one_pos hH.ch_pos

lemma cl_pos : 0 < hH.cl := by unfold cl; linarith [hH.min_pos]

lemma cl_le_half : hH.cl ≤ 1 / 2 := by unfold cl; linarith [min_le_left 1 ch]

lemma δ_pos : 0 < hH.δ := hH.δ_eq ▸ div_pos hH.cl_pos (by linarith [hH.Ch_nonneg])

lemma δ_mul_Ch : hH.δ * Ch ≤ hH.cl := by
  rw [δ_eq]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hH.Ch_nonneg])]
  nlinarith [hH.cl_pos, hH.Ch_nonneg]

lemma δ_le_one : hH.δ ≤ 1 := by
  rw [δ_eq]
  rw [div_le_iff₀ (by linarith [hH.Ch_nonneg])]
  nlinarith [hH.cl_le_half, hH.Ch_nonneg]

/-- On `[0,1]`: `min(1,c_⋆) ≤ 1 + t h_⋆`. -/
lemma fac_lo_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ω : Fin d → ℝ) : min 1 ch ≤ 1 + t * hs ω := by
  have e : 1 + t * hs ω = (1 - t) * 1 + t * (1 + hs ω) := by ring
  rw [e]
  have h1 : (1 - t) * min 1 ch ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [ht.2])
  have h2 : t * min 1 ch ≤ t * (1 + hs ω) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hH.lower ω)) ht.1
  nlinarith

/-- On `[0,1]`: `1 + t h_⋆ ≤ 1 + C_⋆`. -/
lemma fac_hi_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ω : Fin d → ℝ) : 1 + t * hs ω ≤ 1 + Ch := by
  have h := hH.abs_hs_le ω
  have : t * hs ω ≤ Ch := by
    calc t * hs ω ≤ |t * hs ω| := le_abs_self _
      _ = |t| * |hs ω| := abs_mul _ _
      _ ≤ 1 * Ch := mul_le_mul (by rw [abs_of_nonneg ht.1]; exact ht.2) h (abs_nonneg _) zero_le_one
      _ = Ch := one_mul _
  linarith

/-- On `(-δ, 1+δ)`: `c_l ≤ 1 + t h_⋆`. -/
lemma fac_lo_Ioo {t : ℝ} (ht : t ∈ Ioo (-hH.δ) (1 + hH.δ)) (ω : Fin d → ℝ) : hH.cl ≤ 1 + t * hs ω := by
  have hδ := hH.δ_mul_Ch
  have hh := hH.abs_hs_le ω
  have hab := abs_le.1 hh
  have hcl := hH.cl_le_half
  have hm : 2 * hH.cl = min 1 ch := by unfold cl; ring
  rcases lt_or_ge t 0 with h0 | h0
  · -- `t ∈ (-δ, 0)`: `1 + t h ≥ 1 - δ C ≥ 1 - c_l ≥ c_l`
    have : -(t * hs ω) ≤ hH.δ * Ch := by
      calc -(t * hs ω) ≤ |t * hs ω| := neg_le_abs _
        _ = |t| * |hs ω| := abs_mul _ _
        _ ≤ hH.δ * Ch := mul_le_mul (by rw [abs_of_neg h0]; linarith [ht.1]) hh (abs_nonneg _)
            hH.δ_pos.le
    linarith
  rcases le_or_gt t 1 with h1 | h1
  · have := hH.fac_lo_Icc ⟨h0, h1⟩ ω; linarith [hH.cl_pos]
  · -- `t ∈ (1, 1+δ)`: `1 + t h = (1 + h) + (t-1) h ≥ c_⋆ - δ C ≥ 2c_l - c_l`
    have e : 1 + t * hs ω = (1 + hs ω) + (t - 1) * hs ω := by ring
    have : -((t - 1) * hs ω) ≤ hH.δ * Ch := by
      calc -((t - 1) * hs ω) ≤ |(t - 1) * hs ω| := neg_le_abs _
        _ = |t - 1| * |hs ω| := abs_mul _ _
        _ ≤ hH.δ * Ch := mul_le_mul (by rw [abs_of_pos (by linarith)]; linarith [ht.2]) hh (abs_nonneg _)
            hH.δ_pos.le
    have hl := hH.lower ω
    have : 2 * hH.cl ≤ ch := hm ▸ min_le_right _ _
    linarith

lemma fac_pos_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ω : Fin d → ℝ) : 0 < 1 + t * hs ω :=
  lt_of_lt_of_le hH.min_pos (hH.fac_lo_Icc ht ω)

lemma fac_pos_Ioo {t : ℝ} (ht : t ∈ Ioo (-hH.δ) (1 + hH.δ)) (ω : Fin d → ℝ) : 0 < 1 + t * hs ω :=
  lt_of_lt_of_le hH.cl_pos (hH.fac_lo_Ioo ht ω)

lemma Icc_sub_Ioo : Icc (0 : ℝ) 1 ⊆ Ioo (-hH.δ) (1 + hH.δ) := fun t ht =>
  ⟨by linarith [ht.1, hH.δ_pos], by linarith [ht.2, hH.δ_pos]⟩

omit hH in
/-- `(ϑ, (η,t)) ↦ (ϑ, η)`. -/
noncomputable def pη (p : P3Vec q × P3Vec (r + 1)) : P3Vec q × P3Vec r := (p.1, augP p.2)

omit hH in
lemma pη_mem {U : Set (P3Vec q)} {H : Set (P3Vec r)} {T : Set ℝ} {p : P3Vec q × P3Vec (r + 1)}
    (hp : p ∈ U ×ˢ augSet H T) : pη p ∈ U ×ˢ H := ⟨hp.1, hp.2.1⟩

/-- **`lem:semiaug` for Assumptions A–B: the augmented grid model** `f_{ϑ,η}(1 + t h_⋆)`, nuisance `(η,t)` in
`H × [0,1]`, base nuisance `(η₀,0)`. -/
noncomputable def aug (M : P3FoldModelABH q r d) : P3FoldModelABH q (r + 1) d where
  N := M.N
  ϑ0 := M.ϑ0
  η0 := augJ M.η0 0
  Δ := M.Δ
  noise := M.noise
  h := M.h
  m := M.m
  U := M.U
  H := augSet M.H (Icc 0 1)
  fθ p ω := M.fθ (pη p) ω * (1 + augL p.2 * hs ω)
  dθ p a ω := M.dθ (pη p) a ω * (1 + augL p.2 * hs ω)
  d2θ p a b ω := M.d2θ (pη p) a b ω * (1 + augL p.2 * hs ω)
  γ := M.γ
  c := M.c * min 1 ch
  C := M.C * (1 + Ch)
  A := M.A
  s := M.s
  hAB :=
    { c_pos := mul_pos M.hAB.c_pos hH.min_pos
      A_nonneg := M.hAB.A_nonneg
      s_gt := M.hAB.s_gt
      γ_nonneg := M.hAB.γ_nonneg
      lo := fun p hp ω => by
        have h1 := M.hAB.lo _ (pη_mem hp) ω
        have h2 := hH.fac_lo_Icc hp.2.2 ω
        have hw : 0 ≤ (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.s) := by positivity
        have hc : 0 ≤ M.c * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.s) :=
          mul_nonneg M.hAB.c_pos.le hw
        calc M.c * min 1 ch * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.s)
            = M.c * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.s) * min 1 ch := by ring
          _ ≤ M.fθ (pη p) ω * (1 + augL p.2 * hs ω) :=
            mul_le_mul h1 h2 hH.min_pos.le (hc.trans h1)
      hi := fun p hp ω => by
        have h0 := M.hAB.lo _ (pη_mem hp) ω
        have h1 := M.hAB.hi _ (pη_mem hp) ω
        have h2 := hH.fac_hi_Icc hp.2.2 ω
        have h3 := hH.fac_pos_Icc hp.2.2 ω
        have hw : 0 ≤ (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.s) := by positivity
        have hf0 : 0 ≤ M.fθ (pη p) ω :=
          le_trans (mul_nonneg M.hAB.c_pos.le hw) h0
        calc M.fθ (pη p) ω * (1 + augL p.2 * hs ω)
            ≤ M.C * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.s) * (1 + Ch) :=
              mul_le_mul h1 h2 h3.le (hf0.trans h1)
          _ = M.C * (1 + Ch) * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.s) := by ring
      d1 := fun p hp a ω => by
        have h1 := M.hAB.d1 _ (pη_mem hp) a ω
        have h3 := hH.fac_pos_Icc hp.2.2 ω
        rw [abs_mul, abs_of_pos h3, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 h3.le
      d2 := fun p hp a b ω => by
        have h1 := M.hAB.d2 _ (pη_mem hp) a b ω
        have h3 := hH.fac_pos_Icc hp.2.2 ω
        rw [abs_mul, abs_of_pos h3, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 h3.le }
  U_open := M.U_open
  ϑ0_mem := M.ϑ0_mem
  η0_mem := augJ_mem_augSet.2 ⟨M.η0_mem, ⟨le_rfl, zero_le_one⟩⟩
  hdiff := fun p hp a ω => by
    have h := (M.hdiff _ (pη_mem hp) a ω).mul_const (1 + augL p.2 * hs ω)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp [pη]
  fθ_meas := fun p hp =>
    (M.fθ_meas _ (pη_mem hp)).mul (measurable_const.add (measurable_const.mul hH.measurable))
  dθ_meas := fun p hp a =>
    (M.dθ_meas _ (pη_mem hp) a).mul (measurable_const.add (measurable_const.mul hH.measurable))
  Δ_pos := M.Δ_pos
  hh := M.hh
  hh1 := M.hh1
  hm := M.hm

variable (M : P3FoldModelABH q r d)

/-- The truth `(η₀, 1)` is in the augmented nuisance set `H × [0,1]`. -/
lemma aug_truth_mem : augJ M.η0 1 ∈ (hH.aug M).H :=
  augJ_mem_augSet.2 ⟨M.η0_mem, ⟨zero_le_one, le_rfl⟩⟩

/-- Every slice point `(η, 0)`, `η ∈ H`, is in the augmented nuisance set. -/
lemma aug_slice_mem {η : P3Vec r} (hη : η ∈ M.H) : augJ η 0 ∈ (hH.aug M).H :=
  augJ_mem_augSet.2 ⟨hη, ⟨le_rfl, zero_le_one⟩⟩

/-- On the slice `t = 0` the augmented density is the working density. -/
lemma aug_fθ_slice (ϑ : P3Vec q) (η : P3Vec r) : (hH.aug M).fθ (ϑ, augJ η 0) = M.fθ (ϑ, η) := by
  funext ω; simp [aug, pη]

lemma aug_dθ_slice (ϑ : P3Vec q) (η : P3Vec r) : (hH.aug M).dθ (ϑ, augJ η 0) = M.dθ (ϑ, η) := by
  funext a ω; simp [aug, pη]

/-- At `t = 1` the augmented density is `f_{ϑ,η}(1 + h_⋆)`; at the truth it is `f_⋆`. -/
lemma aug_fθ_one (ϑ : P3Vec q) (η : P3Vec r) (ω : Fin d → ℝ) :
    (hH.aug M).fθ (ϑ, augJ η 1) ω = M.fθ (ϑ, η) ω * (1 + hs ω) := by
  simp [aug, pη]

end HStar

end SemiparGrid52e

end MLEJets.Bridge
