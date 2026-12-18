import MLEJets.Bridge.P3MleL2Paper
import MLEJets.DeriveP3RemlKL
import GaussianLean.Matrices.L2Coisometry

/-!
# The REML inputs of `thm:mle`(e) on the `L²` route: the contrast data in `L²(C_h)` form

Counterpart of `MLEJets.DeriveP3Reml` (`p3Reml_inputs`) and `MLEJets.DeriveP3RemlKL` (`p3RemlKL_of_paperHyps`) for the
paper's `L²` representation `V ⊂ L²(νₙ)` (`L2Rep`) instead of a finite one. If `R` whitens `Σ` by `V`
(`V⁻¹ΣV⁻ᵀ = I + ΠR_{u,η}Π`), then with the co-isometry `Q = (AᵀΣ₀A)^{-1/2}AᵀV` (`QQᵀ = I`) the contrast data `Aᵀy`
are whitened by `Wᴬ = (AᵀΣ₀A)^{1/2}` with the **compressed orthonormal family** `Qφ` (`L2Rep.contr`; same measure,
symbols, derivatives, envelopes and radius), since `l2Mat(Qφ, r) = Q l2Mat(φ, r) Qᵀ` (`l2Mat_coMap`). This is the
paper's `V_A ⊂ V` of codimension `r₀` (proof of `thm:lk-main`(e)). The hypotheses transfer:

* (F1) `specOn_contr` (spectrum of a compression, `eigen_compress`); (F2) `hF2_contr` (`‖QXQᵀ‖ ≤ ‖X‖`);
* (F4) `hF4_contr`, (F5) `hF5_contr` (`Π_{Qφ} ≤ Π_φ` pointwise, `chrW_coMap_le`; for (F5) with `Π_φ` bounded);
* (N), (E), `HW`, joint `C¹` and the regularity side conditions: literally the same (they do not involve `φ`);
* (K) at `η₀` for the contrasts: `𝒦ᴬ = klPart(QEQᵀ) ≥ 𝒦 - r₀((min c₁ 1)⁻¹ + max C₁ 1)` (`klPart_compress_ge`);
* `RemlOpCond` of `lem:remlfin` from (F2) at `η₀` (`remlOpCond_of_l2`, with `V⁻¹Σ'ₐV⁻ᵀ = Dₙₐ`, `repD_of_localM`).

Main results: `L2Rep.whitens_contr`, `p3Reml_inputs_l2` ((d3) for the REML criterion, `Zᴬ = O_P(1)`, rate of the REML
maximisers) and `P3_reml_expand_l2` (every REML maximiser satisfies `Δₙ⁻¹(θ̂-θ₀) = Γₙ⁻¹Zₙ + o_P(1)`), from
`P3CovLik`, the `L²` links `P3RepMatchesL2`, `P3AllMatchesL2`, `P3RegMatchesL2` and the side conditions
`L2RemlSide` (integrable symbols, bounded Christoffel weight, `Reg`, measurable envelopes and derivatives, `LocalM`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression Set GaussianLean.Skeleton.LK
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped Matrix.Norms.L2Operator ENNReal

set_option linter.unusedSectionVars false

/-! ### The compressed representation -/

namespace L2Rep

variable {q : ℕ} {N : Type*} {m k : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- **The compressed `L²` representation** `Qφ` (same measure, symbols, derivatives, envelopes, radius). -/
noncomputable def contr (Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ) (hQ : ∀ n, Q n * (Q n)ᵀ = 1) :
    L2Rep q N k X where
  ν := R.ν
  φ n := coMap (Q n) (R.φ n)
  ortho n := (R.ortho n).coMap (hQ n)
  η₀ := R.η₀
  r := R.r
  r_zero := R.r_zero
  Dr := R.Dr
  D2r := R.D2r
  M := R.M
  ρ := R.ρ

/-- Every `gφₐφ_b` is integrable. -/
def IntSymb (n : ℕ) (g : X → ℝ) : Prop :=
  ∀ a b, Integrable (fun x => g x * (R.φ n a x * R.φ n b x)) (R.ν n)

lemma intSymb_of_bdd {n : ℕ} {g : X → ℝ} {B : ℝ} (hg : BddSymb (R.ν n) g B) : R.IntSymb n g := fun a b => by
  have h := (memLp_symb_mul (R.ortho n) hg ((R.ortho n).memLp a)).integrable_mul ((R.ortho n).memLp b)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply]; ring

variable {Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ} {hQ : ∀ n, Q n * (Q n)ᵀ = 1}

lemma contr_l2Mat {n : ℕ} {g : X → ℝ} (hg : R.IntSymb n g) :
    l2Mat ((R.contr Q hQ).ν n) ((R.contr Q hQ).φ n) g = Q n * l2Mat (R.ν n) (R.φ n) g * (Q n)ᵀ :=
  l2Mat_coMap _ _ hg

lemma contr_chrW_le (n : ℕ) (x : X) : chrW ((R.contr Q hQ).φ n) x ≤ chrW (R.φ n) x :=
  chrW_coMap_le (hQ n) _ x

/-- Eigenvalues of equal Hermitian matrices agree. -/
lemma eigenvalues_congr {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : hA.eigenvalues = hB.eigenvalues := by
  subst h; rfl

/-- `‖QXQᵀ‖ ≤ ‖X‖` for `QQᵀ = I`. -/
lemma norm_coiso_conj_le {a b : ℕ} {Q : Matrix (Fin a) (Fin b) ℝ} (hQ : Q * Qᵀ = 1) (Y : Matrix (Fin b) (Fin b) ℝ) :
    ‖Q * Y * Qᵀ‖ ≤ ‖Y‖ := by
  have h1 := opNorm_transpose_le_one hQ
  have h2 : ‖Q‖ ≤ 1 := by
    have e : ‖Q‖ = ‖Qᵀ‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    rw [e]; exact h1
  calc ‖Q * Y * Qᵀ‖ ≤ ‖Q * Y‖ * ‖Qᵀ‖ := l2_opNorm_mul _ _
    _ ≤ (‖Q‖ * ‖Y‖) * 1 := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ (1 * ‖Y‖) * 1 := by gcongr
    _ = ‖Y‖ := by ring

/-- **(F1) for the compression**. -/
theorem specOn_contr {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c C : ℝ} (hint : ∀ n u η, R.IntSymb n (R.r n u η))
    (h : R.SpecOn 𝒰 H c C) : (R.contr Q hQ).SpecOn 𝒰 H c C := by
  filter_upwards [h] with n hn u hu η hη j
  have hX := l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)
  have e : l2Mat (R.ν n) (coMap (Q n) (R.φ n)) (R.r n u η) = Q n * l2Mat (R.ν n) (R.φ n) (R.r n u η) * (Q n)ᵀ :=
    l2Mat_coMap _ _ (hint n u η)
  have hXc : (Q n * l2Mat (R.ν n) (R.φ n) (R.r n u η) * (Q n)ᵀ).IsHermitian :=
    e ▸ l2Mat_isHermitian _ _
  have hc := eigen_compress (hQ n) hX hXc (fun i => hn u hu η hη i) j
  have kj := congrFun (eigenvalues_congr e (l2Mat_isHermitian (ν := R.ν n) (coMap (Q n) (R.φ n))
    (R.r n u η)) hXc) j
  show c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (coMap (Q n) (R.φ n)) (R.r n u η)).eigenvalues j ∧
    1 + (l2Mat_isHermitian (ν := R.ν n) (coMap (Q n) (R.φ n)) (R.r n u η)).eigenvalues j ≤ C
  rw [kj]; exact hc

/-- **(F2) at `η₀` for the compression** (the derivative symbols are bounded by the envelopes under (E)). -/
theorem hF2_contr (h2 : R.HF2 {R.η₀}) (hE : ∀ T : ℝ, R.HE (fun _ => Metric.closedBall 0 T) {R.η₀})
    (hMb : ∀ᶠ n in atTop, ∀ a, ∃ B, ∀ x, R.M n a x ≤ B)
    (hdm : ∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n)) :
    (R.contr Q hQ).HF2 {(R.contr Q hQ).η₀} := by
  intro T ε hε
  filter_upwards [h2 T ε hε, hE T, hMb] with n h2n hEn hMn u hu η hη a
  rw [mem_singleton_iff.1 hη]
  obtain ⟨B, hB⟩ := hMn a
  have hb : BddSymb (R.ν n) (R.dr n a u R.η₀) B :=
    ⟨hdm n a u, ae_of_all _ fun x =>
      ((hEn u (by simpa using hu) R.η₀ rfl x).2.2.1 a).trans (hB x)⟩
  show ‖l2Mat ((R.contr Q hQ).ν n) ((R.contr Q hQ).φ n) (R.dr n a u R.η₀)‖ ≤ ε
  rw [R.contr_l2Mat (R.intSymb_of_bdd hb)]
  exact (norm_coiso_conj_le (hQ n) _).trans (h2n u hu R.η₀ rfl a)

/-- **(F4) for the compression** (`Π_{Qφ} ≤ Π_φ`, with the integrability of `Reg`). -/
theorem hF4_contr (h4 : R.HF4) (hR : R.Reg) : (R.contr Q hQ).HF4 := by
  obtain ⟨h0, ⟨C, hC⟩, h4t, hsup⟩ := h4
  have hle : ∀ (p : ℕ) n a, Integrable (fun x => R.M n a x ^ p * chrW (R.φ n) x) (R.ν n) →
      ∫ x, R.M n a x ^ p * chrW ((R.contr Q hQ).φ n) x ∂R.ν n ≤ ∫ x, R.M n a x ^ p * chrW (R.φ n) x ∂R.ν n :=
    fun p n a hi => by
      have hp : ∀ x, 0 ≤ R.M n a x ^ p := fun x => pow_nonneg (h0 n a x) p
      exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hp x) (chrW_nonneg _ x)) hi
        (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (R.contr_chrW_le n x) (hp x))
  refine ⟨h0, ⟨C, ?_⟩, fun a => ?_, hsup⟩
  · filter_upwards [hC, hR.2.2] with n hn hr a
    exact (hle 2 n a (hr a).2.1).trans (hn a)
  · refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x =>
      mul_nonneg (pow_nonneg (h0 n a x) 4) (chrW_nonneg _ x)) ?_ (h4t a)
    filter_upwards [hR.2.2] with n hr
    exact hle 4 n a (hr a).2.2

/-- **(F5) for the compression**, when `Π_φ` is bounded (the low-frequency part through the constant symbol, the
high-frequency part through `Π_{Qφ} ≤ Π_φ`). -/
theorem hF5_contr {C₀ : ℝ} {d : ℕ} (h5 : R.HF5 C₀ d) (hρ : ∀ n, Measurable (R.ρ n)) {Cv : ℝ}
    (hchr : ∀ᶠ n in atTop, ∀ x, chrW (R.φ n) x ≤ Cv) : (R.contr Q hQ).HF5 C₀ d := by
  refine ⟨h5.1, ?_⟩
  filter_upwards [h5.2, hchr] with n hn hc A hA
  obtain ⟨hlo, hhi⟩ := hn A hA
  have hS : MeasurableSet {x | R.ρ n x ≤ A} := measurableSet_le (hρ n) measurable_const
  have hS' : MeasurableSet {x | A < R.ρ n x} := measurableSet_lt measurable_const (hρ n)
  have hint := integrable_chrW (R.ortho n)
  refine ⟨fun g B hB hg => ?_, fun g hg => ?_⟩
  · have h1 := hlo (fun _ => B) B hB fun x _ => by rw [abs_of_nonneg hB]
    refine le_trans ?_ h1
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (chrW_nonneg _ x))
      (hint.restrict.const_mul |B|) ((ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_))
    rw [abs_of_nonneg hB]
    exact mul_le_mul (hg x hx) (R.contr_chrW_le n x) (chrW_nonneg _ x) hB
  · refine le_trans ?_ (hhi g hg)
    have hi : Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) ((R.ν n).restrict {x | A < R.ρ n x}) :=
      hg.mul_bdd (c := Cv) (aestronglyMeasurable_chrW (R.ortho n)).restrict
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (chrW_nonneg _ x)]; exact hc x)
    exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) hi
      (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (R.contr_chrW_le n x) (sq_nonneg _))

end L2Rep

/-! ### The whitening of the contrast data -/

section Whiten

open scoped MatrixOrder

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Type*} [MeasurableSpace X] (C : CovData m q N)
  (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
  {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- `QQᵀ = I` for `Q = (AᵀΣ₀A)^{-1/2}AᵀV`, `VVᵀ = Σ₀` (`L²` form of `contrQ_mul_transpose`). -/
lemma contrQ_mul_transpose_l2 (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (n : ℕ) :
    contrQ C A hA V n * (contrQ C A hA V n)ᵀ = 1 := by
  have hVV : V n * (V n)ᵀ = C.Sig n 0 C.η₀ := hη ▸ (hW n).2.1
  set G := (contrCov C A hA).Sig n 0 C.η₀ with hGdef
  have e : contrQ C A hA V n * (contrQ C A hA V n)ᵀ =
      invSqrt G * ((A n)ᵀ * (V n * (V n)ᵀ) * A n) * (invSqrt G)ᵀ := by
    simp only [contrQ, ← hGdef, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [e, hVV]
  exact invSqrt_whiten ((contrCov C A hA).Sig_pd n 0 C.η₀)

/-- Unwhitening: `Σ = V(I + E)Vᵀ`. -/
lemma sig_eq_of_whitens_l2 (hW : R.WhitensCov C.Sig V) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    C.Sig n u η = V n * (1 + R.Eη n u η) * (V n)ᵀ := by
  obtain ⟨hV, -, h⟩ := hW n
  rw [← h u η]
  have e1 : ((V n)⁻¹)ᵀ * (V n)ᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hV, transpose_one]
  calc C.Sig n u η = V n * (V n)⁻¹ * C.Sig n u η * (((V n)⁻¹)ᵀ * (V n)ᵀ) := by
        rw [e1, mul_nonsing_inv _ hV, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The contrast data are whitened by `Wᴬ` with the compressed representation** (`L²` form of
`finContr_whitens`). -/
theorem L2Rep.whitens_contr (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀)
    (hint : ∀ n u η, R.IntSymb n (R.r n u η)) :
    (R.contr (contrQ C A hA V) (contrQ_mul_transpose_l2 C A hA hW hη)).WhitensCov (contrCov C A hA).Sig
      (contrW C A hA) := by
  intro n
  have hG := (contrCov C A hA).Sig_pd n 0 C.η₀
  set G := (contrCov C A hA).Sig n 0 C.η₀ with hGdef
  refine ⟨isUnit_det_sqrt hG, ?_, fun u η => ?_⟩
  · show CFC.sqrt G * (CFC.sqrt G)ᵀ = (contrCov C A hA).Sig n 0 R.η₀
    rw [transpose_sqrt, cfcSqrt_mul_cfcSqrt hG, hη]
  · show (CFC.sqrt G)⁻¹ * ((A n)ᵀ * C.Sig n u η * A n) * ((CFC.sqrt G)⁻¹)ᵀ =
      1 + l2Mat ((R.contr (contrQ C A hA V) (contrQ_mul_transpose_l2 C A hA hW hη)).ν n)
        ((R.contr (contrQ C A hA V) (contrQ_mul_transpose_l2 C A hA hW hη)).φ n) (R.r n u η)
    rw [R.contr_l2Mat (hint n u η), sig_eq_of_whitens_l2 C hW n u η]
    have hQ := contrQ_mul_transpose_l2 C A hA hW hη n
    calc _ = contrQ C A hA V n * (1 + R.Eη n u η) * (contrQ C A hA V n)ᵀ := by
          simp only [contrQ, invSqrt, ← hGdef, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ]; rfl

end Whiten

/-! ### `RemlOpCond` from (F2) at `η₀`, `L²` form -/

section OpCond

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]

/-- **The matrix condition of `lem:remlfin` from the local `L²` hypotheses**: `Dₙₐ = V⁻¹Σ'ₐV⁻ᵀ` eventually
(`repD_of_localM`), and `‖Dₙₐ‖ → 0` by (F2) at `η₀`, with the factor `B = Vᵀ` of `Σ₀ = VVᵀ`. -/
theorem remlOpCond_of_l2 {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hd : C.IsDeriv) (hL : R.LocalM) (hR : R.Reg)
    (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n)) : MLEJets.RemlFin.RemlOpCond C := by
  have hrep := R.repD_of_localM hL hR hMm hW (S' := fun n a => C.dSig n C.η₀ a)
    (fun n a => by rw [hη]; exact hd n C.η₀ a)
  refine ⟨fun n => ∑ a, ‖R.D n a‖, ?_, ?_⟩
  · simpa using tendsto_finsetSum Finset.univ fun a _ => R.tendsto_norm_D hL.1 a
  · filter_upwards [hrep] with n hn
    have hV := (hW n).1
    refine ⟨(V n)ᵀ, by rwa [det_transpose], ?_, fun a => ?_⟩
    · rw [transpose_transpose, ← hη, (hW n).2.1]
    · have e : AsymptoticStats.Contrast.whiten (V n)ᵀ (C.dSig n C.η₀ a) = R.D n a := by
        rw [AsymptoticStats.Contrast.whiten, transpose_nonsing_inv, transpose_transpose,
          show ((V n)ᵀ)⁻¹ = ((V n)⁻¹)ᵀ from (transpose_nonsing_inv _).symm]
        exact hn a
      rw [e]
      exact Finset.single_le_sum (f := fun a => ‖R.D n a‖) (fun a _ => norm_nonneg _) (Finset.mem_univ a)

end OpCond

/-! ### Side conditions -/

/-- **Side conditions of the `L²` REML transfer** (satisfied by the concrete representation of the folded model):
the products `r_{u,η}φₐφ_b` are integrable, the Christoffel weight `Π_φ` is bounded, the regularity side conditions
`Reg`, measurable envelopes and `u`-derivatives of the symbol at `η₀`, and the local hypotheses `LocalM`. -/
structure L2RemlSide {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X) :
    Prop where
  intR : ∀ n u η, R.IntSymb n (R.r n u η)
  chr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ x, chrW (R.φ n) x ≤ Cv
  reg : R.Reg
  Mm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n)
  dm : ∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n)
  loc : R.LocalM

/-! ### Part 3: the REML inputs and the REML expansion, `L²` route -/

section P3Reml

variable {q r : ℕ} {k : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {M : P3Model q r}
  {C : CovData M.N q (P3Vec r)} {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {nobs : ℕ → ℝ}

/-- **The REML inputs of `thm:lk-main`(e), `L²` route** (counterpart of `p3Reml_inputs`): (d3) on `H₁` for the REML
criterion with the REML score and information, `Zᴬ = O_P(1)`, and `ûₙ = O_P(1)` for every asymptotic REML maximizer,
from `P3CovLik`, the `L²` links of the full data and `L2RemlSide`, for contrasts `Aₙ` of full column rank and
codimension `r₀` with `P3RemlPath` (REML is the contrast log-likelihood ratio); (K) for the contrasts is derived
(`klPart_compress_ge`). Contiguity of the contrast laws at one `η₁ ∈ H₁` is assumed (trivial for `H₁ = {η₀}`). -/
theorem p3Reml_inputs_l2 (hCv : P3CovLik M C) (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R)
    (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R)
    {r₀ : ℕ} (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (hAinj : ∀ n, Function.Injective (A n).mulVec)
    (hk : ∀ n, k n + r₀ = M.N n) (hLreml : P3RemlPath M C A hAinj)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    {η₁ : P3Vec r} (hη₁ : η₁ ∈ H1)
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 M.η0)))
    {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r} (hmax : M.IsAsMax M.Lreml U H1 uh eh) :
    UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω - M.Lreml n 0 η ω)
        (fun n ω => (P3RemlScore M C A n ω).ofLp)
        (fun n => MLEJets.RemlFin.contrInfo C A n C.η₀) H1 ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n ω => ‖(P3RemlScore M C A n ω).ofLp‖) ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(uh n ω).ofLp‖) := by
  set CA := contrCov C A hAinj with hCA
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  -- `EigBdd` of `Γᴬ` (`lem:remlfin`)
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc0 hev
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo C A n C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto C hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  have hEigA := MLEJets.MeanE.eigBdd_of_tendsto_sub hEig hΓA
  -- the hypotheses of the full data in `L²` form
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, h2, -, h4, h5, hE, hN, -, -⟩ := id hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, hmix, hder⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  -- the compressed representation of the contrast data
  have hQ := contrQ_mul_transpose_l2 C A hAinj hM.whitens hM.η₀_eq
  set Rc := R.contr (contrQ C A hAinj V) hQ with hRc
  have hWc : Rc.WhitensCov CA.Sig (contrW C A hAinj) := L2Rep.whitens_contr C A hAinj hM.whitens hM.η₀_eq hS.intR
  have hηc : Rc.η₀ = CA.η₀ := hM.η₀_eq
  obtain ⟨Cv, hCv'⟩ := hS.chr
  have h2c : Rc.HF2 {Rc.η₀} := R.hF2_contr (hM.hf2 hP.η0_mem h2) hS.loc.2.2
    (hS.reg.2.2.mono fun n hn a => (hn a).1) hS.dm
  have h4c : Rc.HF4 := R.hF4_contr (hM.hf4 h4) hS.reg
  have h5c : Rc.HF5 C₀ d' := R.hF5_contr h5' hreg.1 hCv'
  have hspecc : Rc.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ := R.specOn_contr hS.intR hspec
  have hwc : Rc.HW w := hw
  have hregc : Rc.RegEnv w := hreg
  have hbddc : Rc.BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hbdd
  have hN1c : Rc.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hN1
  have hEc : Rc.HE (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hE'
  have hC1c : Rc.HC1on (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hC1
  have hmixc : Rc.HNmixOn w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη := hmix
  have hderc : Rc.RegDer (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη := hder
  have hη₀ : CA.η₀ ∈ H := hM.η₀_M ▸ hP.η0_mem
  -- (d3) for the contrast experiment
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := lkSupMatWithin_l2 hWc hηc (contrCov_isDeriv C A hAinj hM.deriv) h2c
    (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball) hP.H_convex
    hP.H_compact hη₀ hP.H1_sub hc₁ hspecc h4c h5c hwc hregc hbddc hN1c hEc hC1c hmixc hderc
  have hd3E := unifQuadApproxOn_of_lkSupMatCondWithin_comp CA.isCovExper_toExper _ (by simp [hCA]) hH₁ hs
  -- (K) at `η₀` for the contrast data, from (K) for the full data by `klPart_compress_ge`
  obtain ⟨cF, CF, hcF, hKF⟩ := p3LkKLMat_of_l2 nobs hM.whitens hM.η₀_eq hM.η₀_M hA calU U H H1 hAll
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  have hC0H : C.η₀ ∈ H := hη₀
  have hK' : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n,
      c * ‖u‖ ^ 2 - CK ≤ CA.klM n u CA.η₀ := by
    refine ⟨cF, CF + r₀ * ((min c₁ 1)⁻¹ + max C₁ 1), hcF, ?_⟩
    filter_upwards [hKF, hspec, hU] with n hKn hspn hUn u hu
    have hfull := hKn (WithLp.toLp 2 u) hu C.η₀ hC0H
    have hS0 := l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)
    have hcmp := klPart_compress_ge (hk n) hS0 (hQ n) hc₁ fun i =>
      ⟨(hspn _ (hUn hu) _ (hM.η₀_eq ▸ hC0H) i).1, (hspn _ (hUn hu) _ (hM.η₀_eq ▸ hC0H) i).2⟩
    have e1 : C.klM n u C.η₀ = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := by
      rw [C.klM_eq_klPart_l2Mat hM.whitens hM.η₀_eq, ← hM.η₀_eq]; rfl
    have e2 : CA.klM n u CA.η₀ = klPart (contrQ C A hAinj V n * l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀) *
        (contrQ C A hAinj V n)ᵀ) := by
      rw [CA.klM_eq_klPart_l2Mat hWc hηc, ← hηc]
      exact congrArg klPart (R.contr_l2Mat (hS.intR n u R.η₀))
    have h2' : cF * ‖u‖ ^ 2 ≤ cF * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_toLp u) 2) hcF.le
    have hfull' : cF * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CF ≤ C.klM n u C.η₀ := hfull
    rw [e2]
    rw [e1] at hfull'
    linarith
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - Rc.η₀‖ ≤ Db + ‖Rc.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  obtain ⟨cL, CL, hcL, hevL⟩ := klM_lower_of_l2 hWc hηc hU hP.H_convex (hηc ▸ hη₀) hD hc₁ hspecc hK' h5c hwc
    hregc hbddc hN1c
  obtain ⟨Kn, hK0, hKu⟩ := exists_sq_norm_toLp_le q
  have hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H1, cL / Kn ^ 2 * ‖u‖ ^ 2 - CL ≤ CA.klM n u.ofLp η :=
    hevL.mono fun n hn v hv η hη =>
      kl_lower_euclid (f := fun u => CA.klM n u η) hcL hK0 hKu (fun u hu => hn u hu η (hP.H1_sub hη)) v hv
  -- the far-region chaos bound
  have ht := lkTailHS_l2 hWc hηc (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball)
    (hP.U_cubes.mono fun n hn => (cubeHull_toLp_subset_p3 (U n)).trans fun x hx => hn hx)
    hP.H_compact hP.H_convex hη₀ hP.H1_sub hc₁ hspecc h4c h5c hwc hregc hbddc hN1c hEc hC1c
  -- the contrast data on `Ω`
  set y : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (k n)) := fun n ω => matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω))
    with hy
  have hdm : ∀ n, AEMeasurable (fun ω => WithLp.toLp 2 (M.data n ω)) (M.QM M.η0) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hCv.data_meas n)
  have hym : ∀ n, AEMeasurable (y n) (M.QM M.η0) := fun n =>
    (matCLM (A n)ᵀ).continuous.measurable.comp_aemeasurable (hdm n)
  have hlaw : ∀ n, (M.QM M.η0).map (y n) = multivariateGaussian 0 (CA.Sig n 0 CA.η₀) := fun n => by
    rw [show y n = matCLM (A n)ᵀ ∘ (fun ω => WithLp.toLp 2 (M.data n ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (matCLM (A n)ᵀ).continuous.measurable.aemeasurable (hdm n),
      hCv.map_data n, AsymptoticStats.map_multivariateGaussian_rect _ _ (C.Sig_pd n 0 C.η₀).posSemidef,
      map_zero, transpose_transpose]
    rfl
  exact covPath_inputs_of_far CA (M.QM M.η0) y hym hlaw hP.U_ball (Lik := M.Lreml)
    (fun n => ae_of_all _ fun ω u η _ => hLreml n u η ω) (Z := P3RemlScore M C A)
    (fun n => ae_of_all _ fun ω => rfl) (Γ := fun n => MLEJets.RemlFin.contrInfo C A n C.η₀)
    (fun n => rfl) hEigA hmax hd3E (by positivity) hkl (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁
    (by rw [← hCv.η₀_eq] at hcontig; exact hcontig)

/-- **`thm:lk-main`(e) for REML, `L²` route** (`H = H₁ = {η₀}`): every maximiser `ûₙ` of the REML criterion over `Uₙ`
satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` (`MLEJets.MeanE.expand_euclid` with the inputs of `p3Reml_inputs_l2`,
`Γᴬ - Γₙ → 0` and `Zᴬ - Zₙ = o_P(1)` from `lem:remlfin` under `RemlOpCond`, derived by `remlOpCond_of_l2`). -/
theorem P3_reml_expand_l2 (hCv : P3CovLik M C) (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R)
    (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R)
    {r₀ : ℕ} (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (hAinj : ∀ n, Function.Injective (A n).mulVec)
    (hk : ∀ n, k n + r₀ = M.N n) (hLreml : P3RemlPath M C A hAinj)
    {calU U : ℕ → Set (P3Vec q)} (hAll : M.AllHyp nobs calU U {M.η0} {M.η0})
    (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r) (hmax : M.IsMax M.Lreml U {M.η0} uh eh) :
    M.Expand uh M.η0 := by
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo C A n C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto C hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  have hm := M.isAsMax_of_max hmax
  obtain ⟨hd3A, hZA, hrateA⟩ := p3Reml_inputs_l2 hCv hM hA hR hS A hAinj hk hLreml hAll
    (Set.mem_singleton M.η0) (fun _ h => h) hm
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  exact MLEJets.MeanE.expand_euclid (M.QM M.η0) M.η0 hAll.1.U_ball hm hd3A hZA hrateA
    (Eventually.of_forall fun n => MLEJets.RemlFin.contrInfo_isSymm C A n C.η₀)
    (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hΓA (hCv.convP_remlScore_sub hAinj hk hop)

end P3Reml

end MLEJets.Bridge
