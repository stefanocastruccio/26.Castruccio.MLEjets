import MLEJets.NlBetaQuLikThm
import MLEJets.Bridge.KLComparableLink

/-!
# `thm:lk-main`(c3) at every nuisance value for the noiseless data, under the paper's nuisance bound

Mutual contiguity of `P_{ϑ₀,η}` and `P₀` (`thm:lk-main`(c3)) for the Gaussian experiment of the noiseless
data, at every `η` for which the nuisance changes the log spectral density at the truth by at most `C_ηw_{γ'}`,
`2γ' > d` (the bound `|∂_η log f| ≤ Cw_{γ'}` of `ass:scorebounds`, integrated over a bounded `H`; supp/notation.tex
l.35, required by `ass:nlbeta`(i) through sec:nuggetlan, supp/part2.tex l.545). 

* `MLEJets.Bridge.mutContig_of_l2_bdd`: (c3) for any Gaussian experiment represented in `L²` by a bounded symbol at
  `u = 0` with spectrum in `[c, C]` (`c > 0`) and `∫r²Π ≤ K`;
* **`mutContig_p1CovC_eta`**: (c3) at such an `η` for `p1CovC` (any design with the density bound `D_n ≤ C₀`, e.g.
  separated designs in a bounded set, `nlbetaN_dens`);
* **`likC3_repQ`**: the field `c3` of `LikThm`/`LikNear` for `repQ` with any `H` on which the nuisance bound holds.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]

/-- **(c3) from a bounded `L²` symbol at `u = 0`**: if `R` represents `C` (`R.WhitensCov C.Sig V`, `R.η₀ = C.η₀`) and,
eventually, `r_{0,η}` is bounded with `c ≤ 1 + r_{0,η} ≤ C'` (`c > 0`) and `∫r_{0,η}²Π ≤ K`, then `P₀` and
`P_{ϑ₀,η}` are mutually contiguous. -/
theorem mutContig_of_l2_bdd {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper Xp C) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {η : N} {B c C' K : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, BddSymb (R.ν n) (R.r n 0 η) B ∧
      (∀ᵐ x ∂R.ν n, c ≤ 1 + R.r n 0 η x ∧ 1 + R.r n 0 η x ≤ C') ∧
      ∫ x, R.r n 0 η x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ K) :
    MutContig (Pb Xp Xp.η₀) (Pb Xp η) := by
  have hWW : ∀ n, C.W n η * (C.W n η)ᵀ = 1 + cj (C.wh n C.η₀ * V n) (R.Eη n 0 η) := fun n => by
    rw [C.W_mul_transpose, ← (C.Ef_eq_cj_l2 hW hη n 0 η).2, CovData.Ef]; abel
  have hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((C.W n η * (C.W n η)ᵀ) *ᵥ x) ∧
        x ⬝ᵥ ((C.W n η * (C.W n η)ᵀ) *ᵥ x) ≤ C' * (x ⬝ᵥ x) := by
    filter_upwards [h] with n hn x
    obtain ⟨hb, hr, -⟩ := hn
    have hQ := (C.Ef_eq_cj_l2 hW hη n 0 η).1
    have hS := l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)
    have heig := fun i => R.eigen_of_range hb hr i
    have e : C.W n η * (C.W n η)ᵀ = cj (C.wh n C.η₀ * V n) (1 + R.Eη n 0 η) := by
      rw [hWW n, cj_add, cj_one hQ]
    rw [e, dotProduct_cj_mulVec, ← dotProduct_transpose_mulVec_self hQ x]
    exact quad_of_eigen hS heig _
  have htr : ∀ᶠ n in atTop, ((C.W n η * (C.W n η)ᵀ - 1) * (C.W n η * (C.W n η)ᵀ - 1)).trace ≤ K := by
    filter_upwards [h] with n hn
    obtain ⟨hb, -, hK⟩ := hn
    have hQ := (C.Ef_eq_cj_l2 hW hη n 0 η).1
    rw [hWW n, add_sub_cancel_left, trace_mul_self_cj hQ]
    exact (trace_sq_l2Mat_le (R.ortho n) hb).trans hK
  exact mutContig_of_experMap Xp C.gEquiv
    ((hX.isGaussianExperAt η).mutContig_of_eigen hX.isGaussianExper.pb_eq hc hspec htr)

end MLEJets.Bridge

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **(c3) at a nuisance value with the paper's nuisance bound**: if `|ℓ_{ϑ₀,η} − ℓ_{ϑ₀,η₀}| ≤ C_ηw_{γ'}` with
`2γ' > d` and the design density is bounded (`D_n ≤ C₀`), then `P₀` and `P_{ϑ₀,η}` are mutually contiguous for the
noiseless data (any centring `Lₙ`, norming `Δₙ`). -/
theorem mutContig_p1CovC_eta (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening) {η : P2Vec r} {Cη γ' : ℝ}
    (hγ' : (d : ℝ) < 2 * γ')
    (hdec : ∀ ω, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ Cη * GaussianLean.R1.wP γ' ω)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀) :
    MutContig (Pb ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.η₀)
      (Pb ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper η) := by
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hw0 : ∀ ω : E, 0 ≤ GaussianLean.R1.wP γ' ω := fun ω => by unfold GaussianLean.R1.wP; positivity
  have hw1 : ∀ ω : E, GaussianLean.R1.wP γ' ω ≤ 1 := fun ω => by
    unfold GaussianLean.R1.wP
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hCη : 0 ≤ Cη := by
    have h := (abs_nonneg _).trans (hdec 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  have hΔ1 : ∀ ω, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ Cη := fun ω =>
    (hdec ω).trans (mul_le_of_le_one_right hCη (hw1 ω))
  -- `|e^t − 1| ≤ e^{|t|}|t|`
  have hexp : ∀ t : ℝ, |Real.exp t - 1| ≤ Real.exp |t| * |t| := fun t => by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
      have h1 := Real.add_one_le_exp (-t)
      have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos t]
    · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 ht])]
      have h1 := Real.add_one_le_exp t
      have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
      nlinarith
  set K1 : ℝ := Real.exp Cη * Cη with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ)
    (fun (_ : ℕ) (_ : Fin q) (_ : Fin q → ℝ) (_ : P2Vec r) (_ : E) => (0 : (Fin q → ℝ) →L[ℝ] ℝ))
    (fun (_ : ℕ) (_ : Fin q) (_ : E) => (0 : ℝ)) with hRdef
  have hr : ∀ n (p : E × Fin 2), R.r n 0 η p = Real.exp (P.ℓ P.ϑ0 η p.1 - P.ℓ P.ϑ0 P.η0 p.1) - 1 := fun n p => by
    show Real.exp (P.ℓ (P.cptN L Δ n 0) η p.1) / P.f0 p.1 - 1 = _
    rw [cptN_zero, f0, Real.exp_sub]
  have hrb : ∀ (ω : E), |Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1| ≤ K1 * GaussianLean.R1.wP γ' ω :=
    fun ω => (hexp _).trans (by
      rw [hK1, mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.2 (hΔ1 ω)) (hdec ω) (abs_nonneg _) (Real.exp_pos _).le)
  have hrm : Measurable fun ω : E => Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1 :=
    (Real.measurable_exp.comp ((P.meas _ _).sub (P.meas _ _))).sub_const 1
  have hwsq : Integrable fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ')) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hγ')
  have hwsq' : ∀ ω : E, GaussianLean.R1.wP γ' ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := fun ω => by
    unfold GaussianLean.R1.wP
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [norm_nonneg ω])]
    ring_nf
  have hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ := fun n ω =>
    (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  have hgD0 : ∀ n (ω : E), 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := fun n ω => P1CovData.gramDens_nonneg Wh n ω
  refine mutContig_of_l2_bdd (CovData.isCovExper_toExper _) (R := R)
    (P1CovData.l2Rep_whitens (C := P.p1CovC L Kd x Δ) (Wh := Wh) _ _ _) rfl (B := K1)
    (c := Real.exp (-Cη)) (C' := Real.exp Cη) (K := C₀ * (K1 ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * γ'))))
    (Real.exp_pos _) (Eventually.of_forall fun n => ⟨⟨?_, ae_of_all _ fun p => ?_⟩, ae_of_all _ fun p => ?_, ?_⟩)
  · exact (hrm.comp measurable_fst).aestronglyMeasurable.congr (Eventually.of_forall fun p => (hr n p).symm)
  · rw [hr n p]; exact (hrb p.1).trans (mul_le_of_le_one_right hK10 (hw1 _))
  · rw [hr n p, add_sub_cancel]
    exact ⟨Real.exp_le_exp.2 (by linarith [(abs_le.1 (hΔ1 p.1)).1]),
      Real.exp_le_exp.2 (by linarith [(abs_le.1 (hΔ1 p.1)).2])⟩
  · have hfun : (fun p : E × Fin 2 => R.r n 0 η p ^ 2 * chrW (R.φ n) p) =
        fun p => (fun ω : E => (Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2) p.1 * chrW (R.φ n) p :=
      funext fun p => by rw [hr n p]
    have hm2 : Measurable fun ω : E => (Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2 :=
      hrm.pow_const 2
    have hpt : ∀ ω : E, (Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2 ≤
        K1 ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) := fun ω => by
      rw [← hwsq', ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hrb ω) 2
    have hi : Integrable fun ω : E => (Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2 *
        (P.p1CovC L Kd x Δ).gD n ω := by
      refine ((hwsq.const_mul (K1 ^ 2)).const_mul C₀).mono'
        (hm2.mul ((P.p1CovC L Kd x Δ).measurable_gD n)).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hgD0 n ω))]
      calc _ ≤ (K1 ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) * C₀ :=
            mul_le_mul (hpt ω) (hgD n ω) (hgD0 n ω) (by positivity)
        _ = _ := by ring
    rw [hfun]
    have key := P1CovData.integral_fst_mul_chrW Wh n hm2.aestronglyMeasurable hi
    refine (le_of_eq key).trans ?_
    calc ∫ ω, (Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2 * (P.p1CovC L Kd x Δ).gD n ω
        ≤ ∫ ω : E, C₀ * (K1 ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) := by
          refine integral_mono hi ((hwsq.const_mul (K1 ^ 2)).const_mul C₀) fun ω => ?_
          calc _ ≤ (K1 ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) * C₀ :=
                mul_le_mul (hpt ω) (hgD n ω) (hgD0 n ω) (by positivity)
            _ = _ := by ring
      _ = C₀ * (K1 ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * γ'))) := by
          rw [integral_const_mul, integral_const_mul]

/-- **The field `c3` of `LikThm` (`LikNear`) for `repQ` with a nuisance set `H`**, when the paper's nuisance bound
`|ℓ_{ϑ₀,η} − ℓ_{ϑ₀,η₀}| ≤ C_ηw_{γ'}` (`2γ' > d`) holds on `H` and the design density is bounded. -/
theorem likC3_repQ (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (w : Fin q → E → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) (Θc : Set (Fin q → ℝ)) (H : Set (P2Vec r)) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) {Cη γ' : ℝ}
    (hγ' : (d : ℝ) < 2 * γ')
    (hdec : ∀ η ∈ H, ∀ ω, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ Cη * GaussianLean.R1.wP γ' ω)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀) :
    ∀ η, HypC ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ w b RΘ CF BH Θc H kl₁ kl₂) η →
      MutContig (Pb ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
        ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.η₀)
        (Pb ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper η) :=
  fun η hH => P.mutContig_p1CovC_eta L Kd x Δ hx Wh hγ' (hdec η hH.2.2.2.2) hdens

end NlBetaFamily

end MLEJets.NlBeta
