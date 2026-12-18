import MLEJets.DeriveTailHS
import MLEJets.Bridge.ConditionsInputs
import MLEJets.Bridge.ConditionsInputsKL
import MLEJets.GaussianF

/-!
# `LkNuisBdd` from the paper's hypotheses (`sup_{η∈H}|Lₙ(0,η)| = O_P(1)`)

The named hypothesis `LkNuisBdd` (`MLEJets.GaussianF`; the nuisance part of (d3): `sup_{η∈H}|Lₙ(0,η)| = O_P(1)`
under `P₀`) is derived for the Gaussian experiment from `PaperHyp0`, `RepMatches` and `AllMatches`. With the
decomposition `Lₙ = 𝒱 - 𝒦` (`CovData.logLik_eq_chaos_sub_kl`):

* **the Kullback–Leibler part** `𝒦ₙ(0,η)` is bounded uniformly on `H` (`klM_zero_abs_le_of_fin`): by (F1) and
  `lem:lk-quad` (`klPart_le_of_eigen`), `0 ≤ 𝒦ₙ(0,η) ≤ C‖E_{0,η}‖²_HS`; and `‖E_{0,η}‖²_HS ≤ 2‖E_{0,η₀}‖²_HS +
  2‖E_{0,η} - E_{0,η₀}‖²_HS`, where `E_{0,η₀} = 0` (`𝒦ₙ(0,η₀) = 0`, so `klPart_ge_of_eigen` forces
  `‖E_{0,η₀}‖_HS = 0`) and the difference is bounded by (F3), (F5), (N) (`FinRep.trace_sq_sub_le`);
* **the chaos part** `sup_{η∈H}|𝒱(0,η)|` is bounded in probability (`zero_chaos_le_within`): the non-asymptotic
  within-`K` Morrey–Markov bound (`measure_exists_whitenedQuad_within_le`) on the one cylinder
  `(a + [-½,½]^q) × H'` of the Step 2 lattice that contains `{0} × H'` (`‖a‖ ≤ ½`), in the affine parametrization
  of `H` (`MLEJets.AffineParam`), with the Hilbert–Schmidt bounds `tr N² ≤ C(1+‖u‖)²`, `tr(∂N)² ≤ C` of
  `LkTailHS` (derived from (N), (F1), (F3), (F5): `lkTailHS_of_paperHyps`), which make the cylinder moments bounded
  uniformly in `n`.

## Main results

* `klM_zero_abs_le_of_fin`: `|𝒦ₙ(0,η)| ≤ K` on `H`, eventually (finite hypotheses).
* `zero_chaos_le_within`: `P₀(∃ η ∈ Hc, t ≤ |𝒱ₙ(0,η)|) ≤ ε` for some `t`, eventually.
* `lkNuisBdd_of_paperHyps`: **`LkNuisBdd X R`** from `IsCovExper X C`, `PaperHyp0 C F V`, `RepMatches X R C F`,
  `AllMatches X R C F`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (chaosMom dirMat MatC1On basisConst trace_mul_self_eq_sum_sq)
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-! ### The Kullback–Leibler part at `u = 0` -/

/-- `𝒦ₙ(0,η₀) = 0`: the whitened perturbation at the truth vanishes. -/
lemma CovData.klM_zero_base (C : CovData m q N) (n : ℕ) : C.klM n 0 C.η₀ = 0 := by
  have h : C.Ef n 0 C.η₀ = 0 := by rw [CovData.Ef, C.wh_whiten, sub_self]
  simp [CovData.klM, CovData.chaosMat, h]

/-- **The Kullback–Leibler part at `u = 0` is bounded on `H`** (finite hypotheses): if `F` represents `C`
(`F.WhitensCov C.Sig V`, `F.η₀ = C.η₀`), eventually `0 ∈ 𝒰ₙ`, (F1) holds on `𝒰ₙ × H` (`c₁ > 0`), and (F3), (F5),
the nuisance envelope and first-order (N) hold on `𝒰ₙ × H` with `H` convex, bounded and containing `η₀`, then
`|𝒦ₙ(0,η)| ≤ K` for `η ∈ H`, eventually. -/
theorem klM_zero_abs_le_of_fin [NormedAddCommGroup N] [NormedSpace ℝ N]
    {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : F.WhitensCov C.Sig V) (hη0 : F.η₀ = C.η₀) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (h𝒰 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n) (hH : Convex ℝ H) (h0 : F.η₀ ∈ H) {D : ℝ}
    (hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ D) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : F.SpecOn 𝒰 H c₁ C₁)
    {lam : ∀ n, Fin (F.K n) → ℝ} {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h3 : F.HF3) (h5 : F.HF5 lam C₀ d)
    (hw : F.HW w lam) (hN : F.HN1on w 𝒰 H) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |C.klM n 0 η| ≤ K := by
  obtain ⟨Cd, hCd⟩ := F.trace_sq_sub_le hH h0 hD h3 h5 hw hN
  set b := max C₁ c₁ with hb
  have hb0 : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set den := 2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2) with hden
  set ku := 2 * (c₁ ^ 2 * b⁻¹) with hku
  have hden0 : 0 < den := by positivity
  have hku0 : 0 < ku := by positivity
  refine ⟨2 * Cd / ku, ?_⟩
  filter_upwards [h𝒰, hF1, hCd] with n h0n hF1n hCdn η hη
  have hsp : ∀ η' ∈ H, ∀ i, c₁ ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n 0 η')).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n 0 η')).eigenvalues i ≤ b := fun η' hη' i =>
    ⟨(hF1n 0 h0n η' hη' i).1, (hF1n 0 h0n η' hη' i).2.trans (le_max_left _ _)⟩
  have hlow := klPart_ge_of_eigen (symMat_isHermitian (F.Φ n) (F.r n 0 η)) hc₁ (hsp η hη)
  have hlow₀ := klPart_ge_of_eigen (symMat_isHermitian (F.Φ n) (F.r n 0 F.η₀)) hc₁ (hsp F.η₀ h0)
  have hup := klPart_le_of_eigen (symMat_isHermitian (F.Φ n) (F.r n 0 η)) hc₁ (hsp η hη)
  rw [← C.klM_eq_klPart_symMat hW hη0] at hlow hlow₀ hup
  rw [show C.klM n 0 F.η₀ = 0 by rw [hη0]; exact C.klM_zero_base n] at hlow₀
  set S := symMat (F.Φ n) (F.r n 0 η)
  set S₀ := symMat (F.Φ n) (F.r n 0 F.η₀)
  have hS₀ : (S₀ * S₀).trace ≤ 0 := by
    have := (div_le_iff₀ hden0).1 hlow₀; simpa using this
  have hSnn : 0 ≤ (S * S).trace := by
    rw [AsymptoticStats.trace_mul_self_eq_sum_sq (symMat_isHermitian (F.Φ n) (F.r n 0 η))]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdiff := trace_sq_ge_half_sub (symMat_transpose (F.Φ n) (F.r n 0 F.η₀))
    (symMat_transpose (F.Φ n) (F.r n 0 η))
  have hneg : ((S₀ - S) * (S₀ - S)).trace = ((S - S₀) * (S - S₀)).trace := by
    rw [← neg_sub S S₀, neg_mul_neg]
  rw [hneg] at hdiff
  have hCdu := hCdn 0 h0n η hη
  have hS : (S * S).trace ≤ 2 * Cd := by linarith
  have hlo : 0 ≤ C.klM n 0 η := le_trans (div_nonneg hSnn hden0.le) hlow
  rw [abs_of_nonneg hlo]
  calc C.klM n 0 η ≤ (S * S).trace / ku := hup
    _ ≤ 2 * Cd / ku := by gcongr

/-! ### The chaos part at `u = 0` -/

section Chaos

variable [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- **The chaos part at `u = 0` is bounded in probability, uniformly on `Hc`** (`lem:lk-sup` on one cylinder):
if `Hc` is convex compact with nonempty interior, `s > max 1 (q + dim N)`, and eventually there is a centre `a` with
`‖a‖ ≤ ½` such that the chaos matrix is `C¹` within the cylinder `(a + [-½,½]^q) × Hc` with the Hilbert–Schmidt
bounds `tr N² ≤ C_g(1+‖u‖)²`, `tr(∂_{bᵢ}N)² ≤ C_g` there, then for every `ε > 0` there is `t > 0` with, eventually,
`P₀(∃ η ∈ Hc, t ≤ |½((By)ᵀNₙ(0,η)(By) - tr Nₙ(0,η))|) ≤ ε`. -/
theorem zero_chaos_le_within {C : CovData m q N} {ν : Measure N} [ν.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    {bE : Module.Basis ι ℝ ((Fin q → ℝ) × N)} {Hc : Set N} {s : ℝ}
    {Np' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ} {Cg : ℝ}
    (hcv : Convex ℝ Hc) (hcp : IsCompact Hc) (hint : (interior Hc).Nonempty) (hs1 : 1 < s)
    (hdim : ((q + Module.finrank ℝ N : ℕ) : ℝ) < s)
    (hloc : ∀ᶠ n in atTop, ∃ a : Fin q → ℝ, ‖a‖ ≤ 1 / 2 ∧
      MatC1On (cyl a Hc) (fun w => C.chaosMat n w.1 w.2) (Np' n) (fun _ => 0) (fun _ => 0) ∧
      ∀ w ∈ cyl a Hc, (C.chaosMat n w.1 w.2 * C.chaosMat n w.1 w.2).trace ≤ Cg * (1 + ‖w.1‖) ^ 2 ∧
        ∀ i, (dirMat (Np' n w) (bE i) * dirMat (Np' n w) (bE i)).trace ≤ Cg) :
    ∀ ε > (0 : ℝ≥0∞), ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, multivariateGaussian 0 (C.Sig n 0 C.η₀)
      {y | ∃ η ∈ Hc, t ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n 0 η * C.wh n C.η₀) y -
        (C.chaosMat n 0 η).trace)|} ≤ ε := by
  intro ε hε
  have hp0 : 0 < s := by linarith
  obtain ⟨d, hgeo⟩ := cyl_props (q := q) ν hcv hcp hint
  have hν0 := (hgeo 0).2.2.2.1
  have hνt := (hgeo 0).2.2.2.2.1
  have hsk : (Module.finrank ℝ ((Fin q → ℝ) × N) : ℝ) < s := by
    rw [AsymptoticStats.finrank_fun_prod]; exact hdim
  set A : ℝ≥0∞ := morreyChaosConst (ν Hc) d s (Module.finrank ℝ ((Fin q → ℝ) × N)) (basisConst bE)
    (Fintype.card ι) with hA
  have hA_top : A ≠ ⊤ := by
    simp only [hA, morreyChaosConst]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) (ENNReal.inv_ne_top.2 hν0))
      (AsymptoticStats.whMomConst_ne_top hs1.le)) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _))
  set G : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (8 * |Cg|)) ^ s with hG
  set K0 : ℝ≥0∞ := (1 + Fintype.card ι) * G with hK0
  set Kt : ℝ≥0∞ := ν Hc * K0 with hKt
  have hKt_top : Kt ≠ ⊤ := ENNReal.mul_ne_top hνt (ENNReal.mul_ne_top (by simp)
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))
  set ε' : ℝ≥0∞ := min ε 1 with hε'
  have hε'0 : ε' ≠ 0 := (lt_min hε one_pos).ne'
  have hε't : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set X : ℝ := (A * Kt / ε').toReal + 1 with hX
  have hX0 : 0 < X := by positivity
  set t : ℝ := X ^ s⁻¹ with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hX0 _
  have hts : ENNReal.ofReal t ^ s = ENNReal.ofReal X := by
    rw [ENNReal.ofReal_rpow_of_nonneg ht0.le hp0.le, ht, Real.rpow_inv_rpow hX0.le hp0.ne']
  have hfin : A * Kt / ε' ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top hA_top hKt_top) hε'0
  have hbound : A * Kt / ENNReal.ofReal t ^ s ≤ ε := by
    rw [hts]
    refine (ENNReal.div_le_of_le_mul ?_).trans (min_le_left ε 1)
    calc A * Kt = ε' * (A * Kt / ε') := (ENNReal.mul_div_cancel hε'0 hε't).symm
      _ = ε' * ENNReal.ofReal (A * Kt / ε').toReal := by rw [ENNReal.ofReal_toReal hfin]
      _ ≤ ε' * ENNReal.ofReal X := by gcongr; linarith
  refine ⟨t, ht0, ?_⟩
  filter_upwards [hloc] with n ⟨a, ha, hreg, hg⟩
  obtain ⟨hKc, hKm, hKμ, -, -, hKd⟩ := hgeo a
  have hMorrey := measure_exists_whitenedQuad_within_le ((volume : Measure (Fin q → ℝ)).prod ν) bE
    (C.Sig_pd n 0 C.η₀).posSemidef (C.wh_whiten n C.η₀) hKc hKm (by rw [hKμ]; exact hν0)
    (by rw [hKμ]; exact hνt) hKd hreg hs1 hsk ht0
  rw [hKμ] at hMorrey
  have hpt : ∀ w ∈ cyl a Hc, chaosMom s (C.chaosMat n w.1 w.2) 0 +
      ∑ i, chaosMom s (dirMat (Np' n w) (bE i)) 0 ≤ K0 := by
    intro w hw
    have hw1 : ‖w.1‖ ≤ 1 := by
      have hd' : ‖w.1 - a‖ ≤ 1 / 2 := by
        refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
        have hi := hw.1 i (Set.mem_univ i)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hi.1, hi.2]
      have hins := norm_le_insert' w.1 a
      linarith
    have hle : ∀ L : ℝ, L ≤ 4 * |Cg| → ENNReal.ofReal (Real.sqrt (2 * L)) ^ s ≤ G := by
      intro L hL
      rw [hG]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))) hp0.le
    have hm : chaosMom s (C.chaosMat n w.1 w.2) 0 ≤ G := by
      refine (chaosMom_zero_le hp0 ((hg w hw).1)).trans (hle _ ?_)
      have h1 : (1 + ‖w.1‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w.1]
      have h2 : Cg * (1 + ‖w.1‖) ^ 2 ≤ |Cg| * (1 + ‖w.1‖) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      nlinarith [abs_nonneg Cg]
    have hd : ∀ i, chaosMom s (dirMat (Np' n w) (bE i)) 0 ≤ G := fun i =>
      (chaosMom_zero_le hp0 ((hg w hw).2 i)).trans (hle _ (by linarith [le_abs_self Cg, abs_nonneg Cg]))
    calc chaosMom s (C.chaosMat n w.1 w.2) 0 + ∑ i, chaosMom s (dirMat (Np' n w) (bE i)) 0
        ≤ G + ∑ _i : ι, G := add_le_add hm (Finset.sum_le_sum fun i _ => hd i)
      _ = K0 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK0]; ring
  have hJ : (∫⁻ w in cyl a Hc, chaosMom s (C.chaosMat n w.1 w.2) 0
        ∂((volume : Measure (Fin q → ℝ)).prod ν)) +
      ∫⁻ w in cyl a Hc, ∑ i, chaosMom s (dirMat (Np' n w) (bE i))
        ((fun _ => (0 : ((Fin q → ℝ) × N) →L[ℝ] ℝ)) w (bE i)) ∂((volume : Measure (Fin q → ℝ)).prod ν) ≤ Kt := by
    calc _ ≤ ∫⁻ w in cyl a Hc, (chaosMom s (C.chaosMat n w.1 w.2) 0 +
          ∑ i, chaosMom s (dirMat (Np' n w) (bE i)) 0) ∂((volume : Measure (Fin q → ℝ)).prod ν) := by
          simpa using le_lintegral_add
            (μ := ((volume : Measure (Fin q → ℝ)).prod ν).restrict (cyl a Hc))
            (fun w => chaosMom s (C.chaosMat n w.1 w.2) 0) (fun w => ∑ i, chaosMom s (dirMat (Np' n w) (bE i)) 0)
      _ ≤ ∫⁻ _ in cyl a Hc, K0 ∂((volume : Measure (Fin q → ℝ)).prod ν) :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall fun w hw => hpt w hw)
      _ = Kt := by rw [setLIntegral_const, hKμ, hKt, mul_comm]
  have h0a : (0 : Fin q → ℝ) ∈ AsymptoticStats.box (fun i => a i - 1 / 2) 1 :=
    mem_box_of_norm_sub_le (by rwa [zero_sub, norm_neg])
  calc _ ≤ multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ w ∈ cyl a Hc,
        t ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n w.1 w.2 * C.wh n C.η₀) y -
          (C.chaosMat n w.1 w.2).trace) + (fun _ => (0 : ℝ)) w|} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨η, hη, h⟩ := hy
        exact ⟨((0 : Fin q → ℝ), η), ⟨h0a, hη⟩, by simpa using h⟩
    _ ≤ _ := hMorrey
    _ ≤ A * Kt / ENNReal.ofReal t ^ s := by gcongr
    _ ≤ ε := hbound

end Chaos

/-! ### `LkNuisBdd` -/

section Main

variable [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {d : ℕ}

/-- **`LkNuisBdd` from the paper's hypotheses**: for the Gaussian experiment of `C` (`IsCovExper`), under
`PaperHyp0 C F V` and the links `RepMatches`, `AllMatches`, `sup_{η∈H}|Lₙ(0,η)| = O_P(1)` under `P₀` for every
admissible `(U, 𝒰, H, H₁)`: `Lₙ(0,η) = 𝒱ₙ(0,η) - 𝒦ₙ(0,η)` with `|𝒦ₙ(0,·)| ≤ K` on `H` (`klM_zero_abs_le_of_fin`,
(F1), (F3), (F5), (N) through `AllMatches`) and `sup_H|𝒱ₙ(0,·)|` bounded in probability (`zero_chaos_le_within` on
the cylinder of `LkTailHS` (applied with `H₁ := H`, `lkTailHS_of_paperHyps`) containing `{0} × H'`, transferred from
the affine parameter to `H` by `CovData.comp_wh_base`, `CovData.comp_chaosMat`). -/
theorem lkNuisBdd_of_paperHyps (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) {R : Rep q N d}
    (hM : RepMatches X R C F) (hA : AllMatches X R C F) : LkNuisBdd X R := by
  intro U 𝒰 H H₁ hAll ε hε
  have hAllH := AllHyp.self hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, -, h5, -, hN1, -, -, -⟩ := hAll
  have hηF : F.η₀ = X.η₀ := h0.η₀_eq.trans hX.η₀_eq.symm
  have h0H : F.η₀ ∈ H := hηF ▸ hP.2.2.2.2.2.2.1
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.2.2.2.2.1.isBounded
  have hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  have h𝒰0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n := by
    filter_upwards [hP.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hU0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  obtain ⟨lam, w, C₀, d', h5', hW', hN'⟩ := hA.nuis 𝒰 H h5 hN1
  obtain ⟨K, hK⟩ := klM_zero_abs_le_of_fin h0.whitens h0.η₀_eq h𝒰0 hP.2.2.2.2.2.1 h0H hD hc₁
    (hF1.mono fun n hn u hu η hη => hA.f1 c₁ C₁ n u η (hn u hu η hη))
    (h3.mono fun n hn => hM.bessel n hn) h5' hW' hN'
  obtain ⟨r, L, H₁', Hc, s, ctr, Np', Cg, hH₁, hH₁c, hcv, hcp, hint, hs1, hsk, hcov, hreg, hg, -⟩ :=
    lkTailHS_of_paperHyps hX h0 hM hA U 𝒰 H H hAllH
  have hψ : (fun p : EuclideanSpace ℝ (Fin r) => L p + C.η₀) 0 = C.η₀ := by simp
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  have hloc : ∀ᶠ n in atTop, ∃ a : Fin q → ℝ, ‖a‖ ≤ 1 / 2 ∧
      MatC1On (cyl a Hc) (fun w => C'.chaosMat n w.1 w.2) (Np' n) (fun _ => 0) (fun _ => 0) ∧
      ∀ w ∈ cyl a Hc, (C'.chaosMat n w.1 w.2 * C'.chaosMat n w.1 w.2).trace ≤ Cg * (1 + ‖w.1‖) ^ 2 ∧
        ∀ i, (dirMat (Np' n w) (stdBasis q r i) * dirMat (Np' n w) (stdBasis q r i)).trace ≤ Cg := by
    filter_upwards [hcov, hreg, hg, hU0] with n hc hr hgn h0n
    obtain ⟨j, hj⟩ := hc 0 h0n
    exact ⟨ctr n j, by rwa [zero_sub, norm_neg] at hj, hr j, hgn j⟩
  obtain ⟨t, -, hT⟩ := zero_chaos_le_within (C := C') (ν := (volume : Measure (EuclideanSpace ℝ (Fin r))))
    hcv hcp hint hs1 (by simpa using hsk) hloc ε hε
  refine ⟨t + K, ?_⟩
  filter_upwards [hT, hK] with n hn hKn
  have hS : C'.Sig n 0 C'.η₀ = C.Sig n 0 C.η₀ := by simp only [hC', CovData.comp, hψ]
  have hPb : Pb X X.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  rw [hS] at hn
  rw [hPb]
  refine le_trans (measure_mono fun y hy => ?_) hn
  obtain ⟨η, hη, hLy⟩ := hy
  have hk := hKn η hη
  obtain ⟨p, hp, rfl⟩ := hH₁ hη
  refine ⟨p, hH₁c hp, ?_⟩
  rw [hC', C.comp_wh_base (fun p => L p + C.η₀) hψ, C.comp_chaosMat (fun p => L p + C.η₀) hψ]
  have hdec := C.logLik_eq_chaos_sub_kl n 0 (L p + C.η₀) y
  rw [hX.L_eq] at hLy
  rw [hdec] at hLy
  have h1 := abs_sub (1 / 2 * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n 0 (L p + C.η₀) * C.wh n C.η₀) y -
    (C.chaosMat n 0 (L p + C.η₀)).trace)) (C.klM n 0 (L p + C.η₀))
  linarith

end Main

end MLEJets.Bridge
