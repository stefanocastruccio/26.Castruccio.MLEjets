import MLEJets.DeriveTailHS
import MLEJets.DeriveP23Sup

/-!
# Step 2 of the proof of (d) for Parts 2 and 3: `P2LkTailHS`, `P3LkTailHS` from the paper's hypotheses

The Part 2/3 analogue of `lkTailHS_of_paperHyps` (`MLEJets.DeriveTailHS`) and of `lkFarChaos_of_lkTailHS`
(`MLEJets.DeriveScoreTail`). The Hilbert–Schmidt growth form of Step 2 (`TailHSBody`, the body of Part 1's `LkTailHS`
for one admissible `(U, H₁)`) is derived from the finite hypotheses by the Part 1 analysis, reused verbatim
(`lkTailHS_fin`: the proof of `lkTailHS_of_paperHyps` with the skeleton's atoms replaced by their finite forms), and
gives the far-region chaos bound (`farChaos_of_tailHSBody`, as `lkFarChaos_of_lkTailHS`), which is what the (d1)
assembly `expand_of_covPath_of_far` (`MLEJets.GaussianD1P23`) consumes.

## Main results

* `TailHSBody C U H₁`: the Hilbert–Schmidt growth condition (affine parametrization of the nuisance, cube cover,
  `C¹` of the chaos matrix on cylinders, `tr N² ≤ C(1+‖u‖)²`, `tr (∂N)² ≤ C`, lattice tail); `LkTailHS X R C` is
  `∀ …, AllHyp X R U 𝒰 H H₁ → TailHSBody C U H₁`.
* `lkTailHS_fin`: `TailHSBody C U H₁` from `PaperHyp0 C F V`, (P), (F1) on `𝒰ₙ × H`, (F3), (F4), and the outputs of
  `AllMatches.reg`.
* `farChaos_of_tailHSBody`: the far-region chaos bound from `TailHSBody`.
* `P2LkTailHS`, `P3LkTailHS` (the Part 2/3 forms of `LkTailHS`, coordinates `u.ofLp`), and
  **`p2LkTailHS_of_paperHyps`, `p3LkTailHS_of_paperHyps`** from `P*IsCovModel`, `P*PaperHyp0`, `P*RepMatches`,
  `P*AllMatches` (no interior condition on `H`).
* `cubeHull_toLp_subset_p2`, `cubeHull_toLp_subset_p3`: the cube hull in the coordinates `Fin q → ℝ`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory Set GaussianLean GaussianLean.Skeleton.LK
open AsymptoticStats (dirMat MatC1On)
open MLEJets.HSAnalysis AsymptoticStats
open scoped ENNReal

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Step 2 in Hilbert–Schmidt growth form for one admissible `(U, H₁)`** (the body of `LkTailHS`): an affine
parametrization `ψ(p) = L p + η₀` of the nuisance by `ℝ^r`, `H₁ ⊆ ψ(H₁')`, a convex compact `Hc ⊇ H₁'` with nonempty
interior, `s > max 1 (q + r)`, centres `cⱼ` whose unit cubes cover `Uₙ`, the chaos matrix of `C.comp ψ 0` `C¹` on the
cylinders `(cⱼ + [-½,½]^q) × Hc`, `tr N'² ≤ C_g(1+‖u‖)²`, `tr (∂ᵢN')² ≤ C_g` there, and the lattice tail. -/
def TailHSBody (C : CovData m q N) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) : Prop :=
  ∃ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) (H₁' Hc : Set (EuclideanSpace ℝ (Fin r))) (s : ℝ)
      (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
        ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ) (Cg : ℝ),
      H₁ ⊆ (fun p => L p + C.η₀) '' H₁' ∧ H₁' ⊆ Hc ∧ Convex ℝ Hc ∧ IsCompact Hc ∧ (interior Hc).Nonempty ∧
      1 < s ∧ ((q + r : ℕ) : ℝ) < s ∧
      (∀ᶠ n in atTop, ∀ u ∈ U n, ∃ j, ‖u - ctr n j‖ ≤ 1 / 2) ∧
      (∀ᶠ n in atTop, ∀ j, MatC1On (cyl (ctr n j) Hc)
        (fun w => (C.comp (fun p => L p + C.η₀) 0).chaosMat n w.1 w.2) (Np' n) (fun _ => 0) (fun _ => 0)) ∧
      (∀ᶠ n in atTop, ∀ j, ∀ w ∈ cyl (ctr n j) Hc,
        ((C.comp (fun p => L p + C.η₀) 0).chaosMat n w.1 w.2 *
          (C.comp (fun p => L p + C.η₀) 0).chaosMat n w.1 w.2).trace ≤ Cg * (1 + ‖w.1‖) ^ 2 ∧
        ∀ i, (dirMat (Np' n w) (stdBasis q r i) * dirMat (Np' n w) (stdBasis q r i)).trace ≤ Cg) ∧
      (∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop,
        ∑' j, (if T ≤ ‖ctr n j‖ then (ENNReal.ofReal ‖ctr n j‖ ^ s)⁻¹ else 0) ≤ ε)

/-- **The far-region chaos bound from `TailHSBody`** (as `lkFarChaos_of_lkTailHS`): the reparametrized data satisfy
`LkTailMatCondWithin` on `H₁'` (`tail_of_hs_growth`), so `far_chaos_le_within` bounds the far-region chaos for
`C.comp ψ 0` on `H₁'`, which is the bound for `C` on `ψ(H₁') ⊇ H₁`. -/
theorem farChaos_of_tailHSBody {C : CovData m q N} {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}
    (h : TailHSBody C U H₁) {c : ℝ} (hc : 0 < c) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ n in atTop, multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁,
      c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
        (C.chaosMat n u η).trace)|} ≤ ε := by
  obtain ⟨r, L, H₁', Hc, s, ctr, Np', Cg, hH₁, hH₁c, hcv, hcp, hint, hs1, hsk, hcov, hreg, hg, hlat⟩ := h
  have hψ : (fun p : EuclideanSpace ℝ (Fin r) => L p + C.η₀) 0 = C.η₀ := by simp
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  have hcond : LkTailMatCondWithin C' U H₁' (volume : Measure (EuclideanSpace ℝ (Fin r))) (stdBasis q r) Hc s ctr
      Np' :=
    { cover_H := hH₁c, convex := hcv, compact := hcp, interior_nonempty := hint, cover_U := hcov, reg := hreg,
      one_lt := hs1, dim_lt := by simpa using hsk,
      tail := tail_of_hs_growth hcp.measure_lt_top.ne (by linarith) hg hlat }
  obtain ⟨T, hT⟩ := far_chaos_le_within hcond hc hε
  refine ⟨T, ?_⟩
  filter_upwards [hT] with n hn
  have hS : C'.Sig n 0 C'.η₀ = C.Sig n 0 C.η₀ := by simp only [hC', CovData.comp, hψ]
  rw [hS] at hn
  refine le_trans (measure_mono ?_) hn
  rintro y ⟨u, hu, hTu, η, hη, hcu⟩
  obtain ⟨p, hp, rfl⟩ := hH₁ hη
  refine ⟨u, hu, hTu, p, hp, ?_⟩
  rwa [hC', C.comp_wh_base (fun p => L p + C.η₀) hψ, C.comp_chaosMat (fun p => L p + C.η₀) hψ]

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- **`TailHSBody` from the finite hypotheses** (the proof of `lkTailHS_of_paperHyps`, with the skeleton's atoms
replaced by their finite forms): `PaperHyp0 C F V`; (P): `𝒰ₙ` convex containing the balls and the cube hull of `Uₙ`,
`H` compact convex with `η₀ ∈ H`, `H₁ ⊆ H`; (F1) on `𝒰ₙ × H` (`F.SpecOn`), (F3), (F4); and the outputs of
`AllMatches.reg` ((F5), `HW`, (N), (E), joint `C²`). -/
theorem lkTailHS_fin {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) (hHk : IsCompact H) (hHc : Convex ℝ H) (hC0 : C.η₀ ∈ H)
    (hH₁ : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : F.SpecOn 𝒰 H c₁ C₁) (hF3 : F.HF3) (hF4 : F.HF4)
    {lam : ∀ n, Fin (F.K n) → ℝ} {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ}
    (h5' : F.HF5 lam C₀ d') (hW' : F.HW w lam) (hN1' : F.HN1on w 𝒰 H) (hE' : F.HE 𝒰 H) (hC1' : F.HC2on 𝒰 H) :
    TailHSBody C U H₁ := by
  have hηF : F.η₀ = C.η₀ := h0.η₀_eq
  have h0H : F.η₀ ∈ H := hηF ▸ hC0
  obtain ⟨r, L, hL⟩ := exists_affParam hHc hHk hC0
  have hψ : L 0 + C.η₀ = F.η₀ := by simp [hηF]
  set H' : Set (EuclideanSpace ℝ (Fin r)) := {p | L p + C.η₀ ∈ H} with hH'
  set F' := DeriveSup.finComp F (fun p => L p + C.η₀) 0 hψ with hF'
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  have hW : F'.WhitensCov C'.Sig V := DeriveSup.finComp_whitens h0.whitens (fun p => L p + C.η₀) hψ
  have hηF' : F'.η₀ = C'.η₀ := rfl
  have hC1F' : F'.HC1on 𝒰 H' := DeriveSup.hC1on_finComp L C.η₀ hψ (fun p hp => hp) hC1'.hC1on
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hHk.isBounded
  have hD : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  obtain ⟨K, -, hK⟩ := F.abs_r_sub_le_of_HN1on (fun x => (hW'.1 x).1) hHc h0H hD hN1'
  obtain ⟨Cd, hCd⟩ := F.sum_sq_mu_le_of_env h5' hW' K
  obtain ⟨Cw, hCw⟩ := F.sum_sq_mu_le_of_env h5' hW' 1
  obtain ⟨hM0all, ⟨CM, hCM⟩, -⟩ := hF4
  obtain ⟨Cn, hCn⟩ := hN1'
  set Cn' : ℝ := |Cn| * ‖L‖ with hCn'
  have hCn'0 : 0 ≤ Cn' := by positivity
  set bE := stdBasis q r
  set B := ∑ i, ‖bE i‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  set s : ℝ := ((q + r : ℕ) : ℝ) + 2 with hs
  have hsN : (0 : ℝ) ≤ ((q + r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (q : ℝ) < s := by
    have : (q : ℝ) ≤ ((q + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right q _
    linarith
  set Q : ℝ := q * (q * |CM|) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Cg : ℝ := c₁⁻¹ ^ 2 * (2 * |Cd| + 2 * Q) + c₁⁻¹ ^ 4 * (2 * Q * B ^ 2 + 2 * B ^ 2 * (Cn' ^ 2 * |Cw|))
    with hCg
  have hc2 : 0 ≤ c₁⁻¹ ^ 2 := by positivity
  have hc4 : 0 ≤ c₁⁻¹ ^ 4 := by positivity
  have hA1 : 0 ≤ c₁⁻¹ ^ 2 * (2 * |Cd| + 2 * Q) := by positivity
  have hA2 : 0 ≤ c₁⁻¹ ^ 4 * (2 * Q * B ^ 2 + 2 * B ^ 2 * (Cn' ^ 2 * |Cw|)) := by positivity
  refine ⟨r, L, {p | L p + C.η₀ ∈ H₁}, H', s, fun n j => GaussianLean.TailLattice.ctrOf (U n) j, chaosDerT C' F' V 𝒰 H', Cg,
    ?_, fun p hp => hH₁ hp, hL.convex, hL.compact, hL.interior_nonempty, by linarith, by linarith,
    Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu, ?_, ?_, ?_⟩
  · intro η hη
    obtain ⟨p, hp⟩ := hL.onto η (hH₁ hη)
    exact ⟨p, by simpa [hp] using hη, hp⟩
  · filter_upwards [matC1On_chaosMat hW hηF' hC1F', h𝒰b 1, hhull] with n hn hb hh j
    exact hn.mono (cyl_ctrOf_subset hb hh H' j)
  · filter_upwards [hF1, hF3, hK, hCd, hCw, hCM, hCn, hE', hC1F', h𝒰b 1, hhull] with n hF1n hF3n hKn hCdn hCwn
      hCMn hCnn hEn hC1n hb hh j x hx
    have hx' := cyl_ctrOf_subset hb hh H' j hx
    have hx2 : L x.2 + C.η₀ ∈ H := hx'.2
    have hBes := hF3n
    have hμ : ∀ j, 0 ≤ F.μ n j := F.μ_nonneg_of_F3 hBes
    have hsp : ∀ i, c₁ ≤ 1 + (symMat_isHermitian (F'.Φ n) (F'.r n x.1 x.2)).eigenvalues i := fun i =>
      (hF1n x.1 hx'.1 _ hx2 i).1
    have h0𝒰 : (0 : Fin q → ℝ) ∈ 𝒰 n := hb (Metric.mem_closedBall_self zero_le_one)
    constructor
    · have h1 := trace_chaosMat_sq_le (V := V) hW hηF' hc₁ hsp fun g => (hBes g).1
      have h2 := sum_r_sq_mu_le F hμ (hKn x.1 hx'.1 _ hx2) (hCdn) (fun t ht =>
        hEn (t • x.1) ((h𝒰c n).smul_mem_of_zero_mem h0𝒰 hx'.1 ht) F.η₀ h0H) hCMn
      have h3 : 2 * Cd + 2 * (q * (q * CM)) * ‖x.1‖ ^ 2 ≤ (2 * |Cd| + 2 * Q) * (1 + ‖x.1‖) ^ 2 := by
        have e1 : Cd ≤ |Cd| := le_abs_self _
        have e2 : q * (q * CM) ≤ Q := by
          rw [hQ]; gcongr; exact le_abs_self _
        nlinarith [abs_nonneg Cd, sq_nonneg ‖x.1‖, norm_nonneg x.1]
      calc (C'.chaosMat n x.1 x.2 * C'.chaosMat n x.1 x.2).trace
          ≤ c₁⁻¹ ^ 2 * ∑ j, F'.r n x.1 x.2 j ^ 2 * F'.μ n j := h1
        _ ≤ c₁⁻¹ ^ 2 * ((2 * |Cd| + 2 * Q) * (1 + ‖x.1‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) hc2
        _ ≤ Cg * (1 + ‖x.1‖) ^ 2 := by
            rw [← mul_assoc, hCg]; nlinarith [sq_nonneg (1 + ‖x.1‖)]
    · intro i
      set v := bE i
      have hv : ‖v‖ ≤ B := Finset.single_le_sum (f := fun i => ‖bE i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
      have h1 := trace_dirMat_chaosDerT_sq_le (V := V) (𝒰 := 𝒰) (H := H') hW hηF' x v hc₁ hsp
        fun g => (hBes g).1
      have hUi : (interior (𝒰 n)).Nonempty := ⟨0, mem_interior.2 ⟨Metric.ball 0 1,
        Metric.ball_subset_closedBall.trans hb, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩⟩
      have hder : ∀ j, |rDerT F' 𝒰 H' n j x v| ≤ ‖v‖ * ∑ a, F.M n a j + ‖v‖ * (Cn' * w (F.ρ n j)) := by
        intro j
        obtain ⟨Lf, hLf⟩ := hCnn x.1 hx'.1 j
        have hcomp : HasFDerivWithinAt (fun e => F'.r n x.1 e j) ((Lf (L x.2 + C.η₀)).comp L) H' x.2 :=
          HasFDerivWithinAt.comp (g := fun e => F.r n x.1 e j) (f := fun p => L p + C.η₀) x.2 (hLf _ hx2).1
            (L.hasFDerivAt.add_const C.η₀).hasFDerivWithinAt (fun p hp => hp)
        have hb' := abs_der_le F' (h𝒰c n) hUi hL.convex hL.interior_nonempty hx'.1 hx'.2
          ((rDerT_spec (hC1n j)).1 x hx') (hEn x.1 hx'.1 _ hx2) hcomp v
        have hw0 : 0 ≤ w (F.ρ n j) := (hW'.1 _).1
        have hM0 : 0 ≤ ∑ a, F.M n a j := Finset.sum_nonneg fun a _ => hM0all n a j
        have hLn : ‖(Lf (L x.2 + C.η₀)).comp L‖ ≤ Cn' * w (F.ρ n j) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have := (hLf _ hx2).2.trans (mul_le_mul_of_nonneg_right (le_abs_self Cn) hw0)
          calc ‖Lf (L x.2 + C.η₀)‖ * ‖L‖ ≤ |Cn| * w (F.ρ n j) * ‖L‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg _)
            _ = Cn' * w (F.ρ n j) := by rw [hCn']; ring
        refine hb'.trans (add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le v) hM0) ?_)
        rw [mul_comm ‖v‖]
        exact mul_le_mul hLn (norm_snd_le v) (norm_nonneg _) (by positivity)
      have hs1 := sum_sq_mu_le_of_abs_le (g := fun j => rDerT F' 𝒰 H' n j x v) hμ hder
      have hs2 := sum_sq_mul_sumM_le F hμ hCMn ‖v‖
      have hs3 : ∑ j, (‖v‖ * (Cn' * w (F.ρ n j))) ^ 2 * F.μ n j ≤ ‖v‖ ^ 2 * (Cn' ^ 2 * Cw) := by
        have := hCwn (fun j => w (F.ρ n j)) fun j => by
          rw [abs_of_nonneg (hW'.1 _).1, one_mul]
        have e : ∑ j, (‖v‖ * (Cn' * w (F.ρ n j))) ^ 2 * F.μ n j =
            ‖v‖ ^ 2 * Cn' ^ 2 * ∑ j, w (F.ρ n j) ^ 2 * F.μ n j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [e, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg _)) (sq_nonneg _)
      have hvB : ‖v‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      have hQ' : q * (q * CM) ≤ Q := by rw [hQ]; gcongr; exact le_abs_self _
      have hCw' : Cn' ^ 2 * Cw ≤ Cn' ^ 2 * |Cw| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      have h4 : ∑ j, rDerT F' 𝒰 H' n j x v ^ 2 * F.μ n j ≤ 2 * Q * B ^ 2 + 2 * B ^ 2 * (Cn' ^ 2 * |Cw|) := by
        have e5 : q * (q * CM) * ‖v‖ ^ 2 ≤ Q * B ^ 2 := by
          calc q * (q * CM) * ‖v‖ ^ 2 ≤ Q * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hQ' (sq_nonneg _)
            _ ≤ Q * B ^ 2 := mul_le_mul_of_nonneg_left hvB hQ0
        have e6 : ‖v‖ ^ 2 * (Cn' ^ 2 * Cw) ≤ B ^ 2 * (Cn' ^ 2 * |Cw|) :=
          (mul_le_mul_of_nonneg_left hCw' (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hvB (by positivity))
        refine hs1.trans ((add_le_add (mul_le_mul_of_nonneg_left (hs2.trans e5) zero_le_two)
          (mul_le_mul_of_nonneg_left (hs3.trans e6) zero_le_two)).trans (le_of_eq ?_))
        ring
      calc _ ≤ c₁⁻¹ ^ 4 * ∑ j, rDerT F' 𝒰 H' n j x v ^ 2 * F'.μ n j := h1
        _ ≤ c₁⁻¹ ^ 4 * (2 * Q * B ^ 2 + 2 * B ^ 2 * (Cn' ^ 2 * |Cw|)) := mul_le_mul_of_nonneg_left h4 hc4
        _ ≤ Cg := by rw [hCg]; linarith
  · intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n => (GaussianLean.TailLattice.tsum_ctrOf_le (U n) (by linarith)).trans hT⟩


end Generic

/-! ### Part P2 -/

section PartP2

open GaussianLean.Skeleton

variable {q r : ℕ}

/-- The cube hull in the coordinates `Fin q → ℝ` lies in the coordinates of the Part P2 cube hull. -/
lemma cubeHull_toLp_subset_p2 (S : Set (P2Vec q)) :
    cubeHull {u : Fin q → ℝ | WithLp.toLp 2 u ∈ S} ⊆ {u | WithLp.toLp 2 u ∈ P2cubeHull S} := by
  rintro x ⟨k, hx, y, hy, hyk⟩
  exact ⟨k, ⟨WithLp.toLp 2 y, hy, hyk⟩, hx⟩

/-- **Step 2 in Hilbert–Schmidt growth form for Part P2** (the analogue of `LkTailHS`; replaces `P2LkTailMatD1` in the
`_paper` theorems, and is derived, `p2LkTailHS_of_paperHyps`): under `AllHyp`, `TailHSBody` for the covariance data
`C` with the sets `Uₙ` in the coordinates `u.ofLp`. -/
def P2LkTailHS (M : P2Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P2Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    TailHSBody C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H1

variable {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- **`P2LkTailHS` from the paper's hypotheses** (Step 2 of the proof of (d), Part P2; the analogue of
`lkTailHS_of_paperHyps`): (P) gives the sets in the coordinates `Fin q → ℝ` (`𝒰ₙ` convex with the balls, the cube hull
of `Uₙ` in `𝒰ₙ`), (F1) through `P2AllMatches.specLo_le`/`le_specHi`, (F3), (F4) through `P2RepMatches`, and (F5), (E),
(N) through `P2AllMatches.reg`; the analysis is `lkTailHS_fin`. No interior condition on `H`. -/
theorem p2LkTailHS_of_paperHyps (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (hM : P2RepMatches M nobs SigN dSigN F V) (hA : P2AllMatches M hc.cov F) : P2LkTailHS M nobs hc.cov := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, h4, h5, hE, hN, -, -⟩ := hAll
  obtain ⟨lam, w, C₀, d', Lη, h5', hw, hN1, hE', hC2, -, -⟩ := hA.reg calU H h5 hE hN
  have hspec : F.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  exact lkTailHS_fin (paperHyp0_of_p2 hc h0 hM) (fun n => convex_toLp_preimage (hP.calU_convex n))
    (ball_toLp_preimage hP.calU_ball)
    (hP.U_cubes.mono fun n hn => (cubeHull_toLp_subset_p2 (U n)).trans fun x hx => hn hx)
    hP.H_compact hP.H_convex hP.η0_mem hP.H1_sub hc₁ hspec
    (h3.mono fun n hn => hM.bessel n hn) (hM.hf4 h4) h5' hw hN1 hE' hC2

end PartP2

/-! ### Part P3 -/

section PartP3

open GaussianLean.Skeleton

variable {q r : ℕ}

/-- The cube hull in the coordinates `Fin q → ℝ` lies in the coordinates of the Part P3 cube hull. -/
lemma cubeHull_toLp_subset_p3 (S : Set (P3Vec q)) :
    cubeHull {u : Fin q → ℝ | WithLp.toLp 2 u ∈ S} ⊆ {u | WithLp.toLp 2 u ∈ P3cubeHull S} := by
  rintro x ⟨k, hx, y, hy, hyk⟩
  exact ⟨k, ⟨WithLp.toLp 2 y, hy, hyk⟩, hx⟩

/-- **Step 2 in Hilbert–Schmidt growth form for Part P3** (the analogue of `LkTailHS`; replaces `P3LkTailMatD1` in the
`_paper` theorems, and is derived, `p3LkTailHS_of_paperHyps`): under `AllHyp`, `TailHSBody` for the covariance data
`C` with the sets `Uₙ` in the coordinates `u.ofLp`. -/
def P3LkTailHS (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    TailHSBody C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H1

variable {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- **`P3LkTailHS` from the paper's hypotheses** (Step 2 of the proof of (d), Part P3; the analogue of
`lkTailHS_of_paperHyps`): (P) gives the sets in the coordinates `Fin q → ℝ` (`𝒰ₙ` convex with the balls, the cube hull
of `Uₙ` in `𝒰ₙ`), (F1) through `P3AllMatches.specLo_le`/`le_specHi`, (F3), (F4) through `P3RepMatches`, and (F5), (E),
(N) through `P3AllMatches.reg`; the analysis is `lkTailHS_fin`. No interior condition on `H`. -/
theorem p3LkTailHS_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hA : P3AllMatches M hc.cov F) : P3LkTailHS M nobs hc.cov := by
  intro calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3, h4, h5, hE, hN, -, -⟩ := hAll
  obtain ⟨lam, w, C₀, d', Lη, h5', hw, hN1, hE', hC2, -, -⟩ := hA.reg calU H h5 hE hN
  have hspec : F.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  exact lkTailHS_fin (paperHyp0_of_p3 hc h0 hM) (fun n => convex_toLp_preimage (hP.calU_convex n))
    (ball_toLp_preimage hP.calU_ball)
    (hP.U_cubes.mono fun n hn => (cubeHull_toLp_subset_p3 (U n)).trans fun x hx => hn hx)
    hP.H_compact hP.H_convex hP.η0_mem hP.H1_sub hc₁ hspec
    (h3.mono fun n hn => hM.bessel n hn) (hM.hf4 h4) h5' hw hN1 hE' hC2

end PartP3

end MLEJets.Bridge
