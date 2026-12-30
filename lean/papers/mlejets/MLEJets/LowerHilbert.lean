import MLEJets.LowerBand
import GaussianLean.Lattice.IndicatorL2

/-!
# `gd-thm:lower`, Step *Efficient information*: the Hilbert-space inputs on `L²(ℝ^d)`

Paper: `supp/part1.tex`, Assumption `gd-ass:boundary` and the proof of Theorem `gd-thm:lower` (steps *Trace bound*
and *Efficient information*).

* `BoundaryScoreAss`: the score part of Assumption `gd-ass:boundary` (bounded differentiable score symbols,
  gradient bounds, `|ω|^ds_J² → A`, `|s_j| ≤ Cw_{γ_j}`, `b_j(K) ≥ cK^{d/2-γ_j}`, the normalised Gram matrix
  in `L²({1≤|ω|≤K})` bounded below); `BoundaryDensityAss`: the spectral-density part (two-sided power bound,
  `2β > d`, `ass:tr-density`(ii)).
* `cutLp K g`: the cut-off `1_{1≤|ω|≤K}g` as an element of `L²(ℝ^d)`; `norm_sq_cut_comb`: the Lp norm identity
  `‖s_J + ∑x_iw_i‖² = ∫_{1≤|ω|≤K}s_v²` (`w_i = s_i/b_i(K)` cut off, `x_i = v_ib_i(K)`, `v_J = 1`).
* `lowerStepInputs_of_boundary`: an instance of `LowerStepInputs` on `H = L²(ℝ^d)` with `V = {v_J = 1}`, from
  `BoundaryScoreAss`, the design (`K = h^{-(1-a)}`, `log(1/h) ≥ (1/d-o)log n`), `ρ → ∞` with `log ρ = o(log n)`,
  and **one** named hypothesis, the trace link (`htrace`, item 4: `vᵀI_nv` bounded below by the trace bound
  `pa-eq:trace` with `I_v = ∫_{ρ≤|ω|≤K}s_v²`, `E_lat = ElatC`, `E_diag = EdiagC`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1
open scoped Matrix InnerProductSpace

/-- `b_a(K) = (∫_{|ω|≤K} s_a²)^{1/2}` (Assumption `gd-ass:boundary`). -/
def bPaper {d q : ℕ} (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (a : Fin q) (K : ℝ) : ℝ :=
  Real.sqrt (∫ ω in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K, s a ω ^ 2)

/-- **Assumption `gd-ass:boundary`, score part** (coordinate `θ_J` at the boundary order `γ_J = d/2`, the others at
orders `γ_j ∈ [0, d/2)`): the score symbols are bounded and differentiable with `|∇s_a| ≤ Cw_{γ_a+1}`,
`|ω|^ds_J(ω)² → A` as `|ω| → ∞`, `|s_j| ≤ Cw_{γ_j}` (`j ≠ J`), `b_j(K) ≥ cK^{d/2-γ_j}` for large `K`, and the Gram
matrix of `(s_j/b_j(K))_{j≠J}` in `L²({1≤|ω|≤K})` has eigenvalues at least `c_G > 0` for large `K`. -/
structure BoundaryScoreAss (d q : ℕ) (J : Fin q) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ)
    (A : ℝ) : Prop where
  diff : ∀ a, Differentiable ℝ (s a)
  bdd : ∃ C, ∀ a ω, |s a ω| ≤ C
  γJ : γ J = (d : ℝ) / 2
  γa : ∀ a, a ≠ J → 0 ≤ γ a ∧ γ a < (d : ℝ) / 2
  grad : ∃ C, ∀ a ω, ‖fderiv ℝ (s a) ω‖ ≤ C * wP (γ a + 1) ω
  limJ : ∀ η > 0, ∃ R : ℝ, ∀ ω, R ≤ ‖ω‖ → |‖ω‖ ^ d * s J ω ^ 2 - A| ≤ η
  env : ∃ C, ∀ a, a ≠ J → ∀ ω, |s a ω| ≤ C * wP (γ a) ω
  blow : ∃ c > 0, ∀ᶠ K in atTop, ∀ a, a ≠ J → c * K ^ ((d : ℝ) / 2 - γ a) ≤ bPaper s a K
  gram : ∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin q // i ≠ J} → ℝ,
    cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))),
      (∑ i, x i * (s i ω / bPaper s i K)) ^ 2

/-- **Assumption `gd-ass:boundary`, spectral-density part**: `c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}`, `2β > d`, and
`ass:tr-density`(ii) (`sup{f(ω)/f(ω+ζ) : |ω| ≥ ρ, |ζ| ≤ R} → 1`). `ass:tr-density`(iii) concerns the parametric
family and enters only the trace link. Neither part is used in this file outside the Matérn check. -/
structure BoundaryDensityAss (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : Prop where
  two_beta : (d : ℝ) < 2 * β
  bounds : ∃ c C, 0 < c ∧ ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β))
  slow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : EuclideanSpace ℝ (Fin d), ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
    f ω / f (ω + ζ) ≤ 1 + ε

/-! ## Cut-offs as `L²` elements -/

/-- `1_{1≤|ω|≤K} g` as an element of `L²(ℝ^d)` (zero if it is not square integrable). -/
def cutLp {d : ℕ} (K : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  open Classical in
  if h : MemLp ((closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))).indicator g) 2 volume then h.toLp _ else 0

lemma memLp_cut {d : ℕ} (K : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    MemLp ((closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))).indicator g) 2 volume := by
  obtain ⟨C, hC⟩ := (closedAnnulus_isCompact (E := EuclideanSpace ℝ (Fin d)) 1 K).exists_bound_of_continuousOn
    hg.continuousOn
  exact memLp_two_indicator_of_bound (closedAnnulus_measurableSet _ _)
    (closedAnnulus_isCompact _ _).measure_lt_top.ne hg.aestronglyMeasurable fun x hx => by
      rw [← Real.norm_eq_abs]; exact hC x hx

lemma cutLp_ae {d : ℕ} (K : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    cutLp K g =ᵐ[volume] (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))).indicator g := by
  have h := memLp_cut K hg
  unfold cutLp
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.coeFn_toLp

/-- `c·1_Sg₀ + ∑x_i·1_Sg_i =ᵐ 1_S(cg₀ + ∑x_ig_i)` in `L²`. -/
lemma cut_comb_ae {d : ℕ} {ι : Type*} [Fintype ι] (K c : ℝ) {g₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hg₀ : Continuous g₀) (hg : ∀ i, Continuous (g i)) (x : ι → ℝ) :
    (c • cutLp K g₀ + ∑ i, x i • cutLp K (g i) : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
      (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun ω => c * g₀ ω + ∑ i, x i * g i ω) := by
  have hs : ∀ᵐ ω ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ i,
      (x i • cutLp K (g i)) ω = x i * (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))).indicator (g i) ω := by
    rw [ae_all_iff]; intro i
    filter_upwards [Lp.coeFn_smul (x i) (cutLp K (g i)), cutLp_ae K (hg i)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_add (c • cutLp K g₀) (∑ i, x i • cutLp K (g i)),
    Lp.coeFn_smul c (cutLp K g₀), cutLp_ae K hg₀, Lp_coeFn_finset_sum Finset.univ (fun i => x i • cutLp K (g i)),
    hs] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_apply, smul_eq_mul]
  simp only [h5]
  by_cases hω : ω ∈ (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d)))
  · simp [indicator_of_mem hω]
  · simp [indicator_of_notMem hω]

/-- **The Lp norm identity**: `‖c·1_Sg₀ + ∑x_i·1_Sg_i‖² = ∫_{1≤|ω|≤K}(cg₀ + ∑x_ig_i)²`. -/
theorem norm_sq_cut_comb {d : ℕ} {ι : Type*} [Fintype ι] (K c : ℝ) {g₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hg₀ : Continuous g₀) (hg : ∀ i, Continuous (g i)) (x : ι → ℝ) :
    ‖(c • cutLp K g₀ + ∑ i, x i • cutLp K (g i) : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))‖ ^ 2 =
      ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), (c * g₀ ω + ∑ i, x i * g i ω) ^ 2 :=
  norm_sq_Lp_eq_setIntegral (closedAnnulus_measurableSet _ _) (cut_comb_ae K c hg₀ hg x)

/-- `⟪1_Sg, 1_Sg'⟫ = ∫_{1≤|ω|≤K} gg'`. -/
theorem inner_cut {d : ℕ} (K : ℝ) {g g' : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (hg' : Continuous g') :
    ⟪cutLp K g, cutLp K g'⟫_ℝ = ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), g ω * g' ω :=
  inner_Lp_eq_setIntegral (closedAnnulus_measurableSet _ _) (cutLp_ae K hg) (cutLp_ae K hg')

/-! ## Consequences of `gd-ass:boundary` -/

lemma Vd_pos {d : ℕ} (hd : 0 < d) : 0 < Vd d := by
  unfold Vd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) := Metric.measure_ball_pos _ _ one_pos
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := ENNReal.toReal_pos h1.ne' h2
  have : (0 : ℝ) < d := Nat.cast_pos.2 hd
  positivity

lemma continuous_score {d q : ℕ} {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (a : Fin q) : Continuous (s a) := (hB.diff a).continuous

/-- The envelope `|s_J| ≤ Cw_{d/2}` follows from boundedness and `|ω|^ds_J² → A` (the paper's
"`|s_a| ≤ Cw_{γ_a}`" in the step *Trace bound*). -/
theorem BoundaryScoreAss.envJ {d q : ℕ} {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ}
    {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) : ∃ C, 0 ≤ C ∧ ∀ ω, |s J ω| ≤ C * wP (γ J) ω := by
  obtain ⟨Cb, hCb⟩ := hB.bdd
  obtain ⟨R₀, hR₀⟩ := hB.limJ 1 one_pos
  set R := max R₀ 1
  set M := max ((|A| + 1) * 2 ^ d) (Cb ^ 2 * (1 + R) ^ d)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, fun ω => ?_⟩
  set t := 1 + ‖ω‖
  have ht : 0 < t := by positivity
  have hkey : s J ω ^ 2 * t ^ d ≤ M := by
    by_cases hω : R ≤ ‖ω‖
    · have h1 : 1 ≤ ‖ω‖ := le_trans (le_max_right _ _) hω
      have hl := hR₀ ω (le_trans (le_max_left _ _) hω)
      have hA1 : ‖ω‖ ^ d * s J ω ^ 2 ≤ |A| + 1 := by
        have := (abs_le.1 hl).2; linarith [le_abs_self A]
      have ht2 : t ^ d ≤ (2 * ‖ω‖) ^ d := pow_le_pow_left₀ ht.le (by simp only [t]; linarith) d
      calc s J ω ^ 2 * t ^ d ≤ s J ω ^ 2 * (2 * ‖ω‖) ^ d := mul_le_mul_of_nonneg_left ht2 (sq_nonneg _)
        _ = 2 ^ d * (‖ω‖ ^ d * s J ω ^ 2) := by rw [mul_pow]; ring
        _ ≤ 2 ^ d * (|A| + 1) := mul_le_mul_of_nonneg_left hA1 (by positivity)
        _ ≤ M := by rw [mul_comm]; exact le_max_left _ _
    · push Not at hω
      have hs2 : s J ω ^ 2 ≤ Cb ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCb J ω) 2
      have ht2 : t ^ d ≤ (1 + R) ^ d := pow_le_pow_left₀ ht.le (by simp only [t]; linarith) d
      calc s J ω ^ 2 * t ^ d ≤ Cb ^ 2 * (1 + R) ^ d :=
            mul_le_mul hs2 ht2 (by positivity) (sq_nonneg _)
        _ ≤ M := le_max_right _ _
  have hw : wP (γ J) ω ^ 2 = (t ^ d)⁻¹ := by
    rw [wP_sq, hB.γJ, show -(2 * ((d : ℝ) / 2)) = -(d : ℝ) by ring, Real.rpow_neg ht.le, Real.rpow_natCast]
  have hwn : 0 ≤ wP (γ J) ω := by unfold wP; positivity
  have hs : s J ω ^ 2 ≤ M * wP (γ J) ω ^ 2 := by
    rw [hw, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact hkey
  calc |s J ω| = Real.sqrt (s J ω ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (M * wP (γ J) ω ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt M * wP (γ J) ω := by rw [Real.sqrt_mul hM0, Real.sqrt_sq hwn]

/-- `|s_a| ≤ Cw_{γ_a}` for every coordinate. -/
theorem BoundaryScoreAss.envAll {d q : ℕ} {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) : ∃ C, 0 ≤ C ∧ ∀ a ω, |s a ω| ≤ C * wP (γ a) ω := by
  obtain ⟨C1, hC1, h1⟩ := hB.envJ
  obtain ⟨C2, h2⟩ := hB.env
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), fun a ω => ?_⟩
  have hw : 0 ≤ wP (γ a) ω := by unfold wP; positivity
  by_cases ha : a = J
  · subst ha; exact (h1 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · exact (h2 a ha ω).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

/-- `∫_{1≤|ω|≤K}(1+|ω|)^{-p} ≤ d|B₁|2^dK^{d-p}/(d-p)` for `0 ≤ p < d`, `K ≥ 1`. -/
theorem integral_wpow_annulus_le_pow {d : ℕ} (hd : 0 < d) {p K : ℝ} (hp0 : 0 ≤ p) (hpd : p < d) (hK : 1 ≤ K) :
    ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-p) ≤
      Vd d * 2 ^ d * K ^ ((d : ℝ) - p) / ((d : ℝ) - p) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have h := integral_wpow_sub_le (E := EuclideanSpace ℝ (Fin d)) volume (γ := p / 2) (by linarith)
    (by rw [hfin]; linarith) hK
  rw [hfin, show 2 * (p / 2) = p by ring, Real.one_rpow] at h
  have he : 0 < (d : ℝ) - p := by linarith
  have h1 : (K + 1) ^ ((d : ℝ) - p) ≤ 2 ^ d * K ^ ((d : ℝ) - p) := by
    calc (K + 1) ^ ((d : ℝ) - p) ≤ (2 * K) ^ ((d : ℝ) - p) :=
          Real.rpow_le_rpow (by linarith) (by linarith) he.le
      _ = 2 ^ ((d : ℝ) - p) * K ^ ((d : ℝ) - p) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 ^ d * K ^ ((d : ℝ) - p) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hV := Vd_nonneg d
  refine h.trans ?_
  unfold Vd at hV ⊢
  have h3 : ((K + 1) ^ ((d : ℝ) - p) - 1) / ((d : ℝ) - p) ≤ 2 ^ d * K ^ ((d : ℝ) - p) / ((d : ℝ) - p) :=
    div_le_div_of_nonneg_right (by linarith) he.le
  exact (mul_le_mul_of_nonneg_left h3 hV).trans (le_of_eq (by ring))

/-- `c_bb_{γ_a}(K)² ≤ b_a(K)²` for large `K` (`b_a ≥ cK^{d/2-γ_a}`, `∫_{1..K}w_{2γ_a} ≤ CK^{d-2γ_a}`). -/
theorem BoundaryScoreAss.hbt {d q : ℕ} (hd : 0 < d) {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) :
    ∃ cb > 0, ∀ᶠ K in atTop, ∀ a, a ≠ J → cb * bSqP d (γ a) K ≤ bPaper s a K ^ 2 := by
  obtain ⟨c, hc, hbl⟩ := hB.blow
  set S : ℝ := 1 + ∑ a, 1 / ((d : ℝ) - 2 * γ a)
  have hterm : ∀ a, 0 ≤ 1 / ((d : ℝ) - 2 * γ a) := fun a => by
    by_cases ha : a = J
    · subst ha; rw [hB.γJ, show (d : ℝ) - 2 * ((d : ℝ) / 2) = 0 by ring]; simp
    · have := (hB.γa a ha).2; exact (one_div_pos.2 (by linarith)).le
  have hS : ∀ a, a ≠ J → 1 / ((d : ℝ) - 2 * γ a) ≤ S := fun a _ => by
    have := Finset.single_le_sum (f := fun a => 1 / ((d : ℝ) - 2 * γ a)) (fun a _ => hterm a) (Finset.mem_univ a)
    simp only [S]; linarith
  have hS1 : 1 ≤ S := by
    have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => hterm a); simp only [S]; linarith
  have hV := Vd_pos hd
  refine ⟨c ^ 2 / (Vd d * 2 ^ d * S), by positivity, ?_⟩
  filter_upwards [hbl, eventually_ge_atTop 1] with K hK hK1 a ha
  obtain ⟨hγ0, hγd⟩ := hB.γa a ha
  have he : 0 < (d : ℝ) - 2 * γ a := by linarith
  have hb := integral_wpow_annulus_le_pow hd (by linarith : 0 ≤ 2 * γ a) (by linarith : 2 * γ a < d) hK1
  rw [← bSqP_eq] at hb
  have hKe : 0 < K ^ ((d : ℝ) - 2 * γ a) := Real.rpow_pos_of_pos (by linarith) _
  have hb2 : Vd d * 2 ^ d * K ^ ((d : ℝ) - 2 * γ a) / ((d : ℝ) - 2 * γ a) ≤
      Vd d * 2 ^ d * K ^ ((d : ℝ) - 2 * γ a) * S := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hS a ha) (by positivity)
  have hlow : c ^ 2 * K ^ ((d : ℝ) - 2 * γ a) ≤ bPaper s a K ^ 2 := by
    have h1 := hK a ha
    have h0 : 0 ≤ c * K ^ ((d : ℝ) / 2 - γ a) := by positivity
    have h2 := pow_le_pow_left₀ h0 h1 2
    refine le_trans (le_of_eq ?_) h2
    rw [mul_pow, sq (K ^ _), ← Real.rpow_add (by linarith)]
    congr 2; ring
  have hbS0 : 0 ≤ bSqP d (γ a) K := by
    rw [bSqP_eq]; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun x _ => by positivity
  calc c ^ 2 / (Vd d * 2 ^ d * S) * bSqP d (γ a) K
      ≤ c ^ 2 / (Vd d * 2 ^ d * S) * (Vd d * 2 ^ d * K ^ ((d : ℝ) - 2 * γ a) * S) :=
        mul_le_mul_of_nonneg_left (hb.trans hb2) (by positivity)
    _ = c ^ 2 * K ^ ((d : ℝ) - 2 * γ a) := by
        have hne : Vd d * 2 ^ d * S ≠ 0 := by positivity
        rw [show Vd d * 2 ^ d * K ^ ((d : ℝ) - 2 * γ a) * S = (Vd d * 2 ^ d * S) * K ^ ((d : ℝ) - 2 * γ a) by ring,
          ← mul_assoc, div_mul_cancel₀ _ hne]
    _ ≤ bPaper s a K ^ 2 := hlow

/-- `|∫_{1≤|ω|≤K} s_Js_i/b_i(K)| ≤ D` for large `K` (the paper's `|ε_j|(∫s_J²)^{1/2} ≤ C`). -/
theorem BoundaryScoreAss.inner_bdd {d q : ℕ} (hd : 0 < d) {J : Fin q} {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) :
    ∃ D, ∀ᶠ K in atTop, ∀ i, i ≠ J →
      |∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), s J ω * (s i ω / bPaper s i K)| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := hB.envAll
  obtain ⟨c, hc, hbl⟩ := hB.blow
  set S : ℝ := 1 + ∑ a, 1 / ((d : ℝ) / 2 - γ a)
  have hterm : ∀ a, 0 ≤ 1 / ((d : ℝ) / 2 - γ a) := fun a => by
    by_cases ha : a = J
    · subst ha; rw [hB.γJ]; simp
    · have := (hB.γa a ha).2; exact (one_div_pos.2 (by linarith)).le
  have hS : ∀ a, a ≠ J → 1 / ((d : ℝ) / 2 - γ a) ≤ S := fun a _ => by
    have := Finset.single_le_sum (f := fun a => 1 / ((d : ℝ) / 2 - γ a)) (fun a _ => hterm a) (Finset.mem_univ a)
    simp only [S]; linarith
  have hV := Vd_pos hd
  refine ⟨C ^ 2 * (Vd d * 2 ^ d * S) / c, ?_⟩
  filter_upwards [hbl, eventually_ge_atTop 1] with K hK hK1 i hi
  obtain ⟨hγ0, hγd⟩ := hB.γa i hi
  set e : ℝ := (d : ℝ) / 2 - γ i
  have he : 0 < e := by simp only [e]; linarith
  set p : ℝ := (d : ℝ) / 2 + γ i
  have hpe : (d : ℝ) - p = e := by simp only [p, e]; ring
  have hKe : 0 < K ^ e := Real.rpow_pos_of_pos (by linarith) _
  have hb : c * K ^ e ≤ bPaper s i K := hK i hi
  have hbpos : 0 < bPaper s i K := lt_of_lt_of_le (by positivity) hb
  have hI := integral_wpow_annulus_le_pow hd (p := p) (by simp only [p]; positivity) (by simp only [p]; linarith) hK1
  rw [hpe] at hI
  have hcont : Continuous fun ω => s J ω * (s i ω / bPaper s i K) :=
    (continuous_score hB J).mul ((continuous_score hB i).div_const _)
  have hint1 : IntegrableOn (fun ω => |s J ω * (s i ω / bPaper s i K)|)
      (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))) :=
    hcont.abs.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)
  have hint2 : IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) => C ^ 2 / bPaper s i K * (1 + ‖ω‖) ^ (-p))
      (closedAnnulus 1 K) := (integrableOn_wpow_closedAnnulus volume p 1 K).const_mul _
  have hpt : ∀ ω ∈ (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))),
      |s J ω * (s i ω / bPaper s i K)| ≤ C ^ 2 / bPaper s i K * (1 + ‖ω‖) ^ (-p) := fun ω _ => by
    have h1 := hC J ω
    have h2 := hC i ω
    rw [hB.γJ] at h1
    have hw : wP ((d : ℝ) / 2) ω * wP (γ i) ω = (1 + ‖ω‖) ^ (-p) := by
      unfold wP; rw [← Real.rpow_add (by positivity)]; congr 1; simp only [p]; ring
    rw [abs_mul, abs_div, abs_of_pos hbpos]
    calc |s J ω| * (|s i ω| / bPaper s i K) ≤ (C * wP ((d : ℝ) / 2) ω) * (C * wP (γ i) ω / bPaper s i K) :=
          mul_le_mul h1 (div_le_div_of_nonneg_right h2 hbpos.le) (by positivity)
            (le_trans (abs_nonneg _) h1)
      _ = C ^ 2 / bPaper s i K * (wP ((d : ℝ) / 2) ω * wP (γ i) ω) := by ring
      _ = C ^ 2 / bPaper s i K * (1 + ‖ω‖) ^ (-p) := by rw [hw]
  calc |∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), s J ω * (s i ω / bPaper s i K)|
      ≤ ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), |s J ω * (s i ω / bPaper s i K)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), C ^ 2 / bPaper s i K * (1 + ‖ω‖) ^ (-p) :=
        setIntegral_mono_on hint1 hint2 (closedAnnulus_measurableSet _ _) hpt
    _ = C ^ 2 / bPaper s i K * ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-p) :=
        integral_const_mul _ _
    _ ≤ C ^ 2 / bPaper s i K * (Vd d * 2 ^ d * K ^ e / e) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ C ^ 2 / (c * K ^ e) * (Vd d * 2 ^ d * K ^ e / e) := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hb) ?_
        positivity
    _ = C ^ 2 * (Vd d * 2 ^ d * (1 / e)) / c := by field_simp
    _ ≤ C ^ 2 * (Vd d * 2 ^ d * S) / c := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hc.le
        exact mul_le_mul_of_nonneg_left (hS i hi) (by positivity)

/-- `∫_{1≤|ω|≤K}s_J² ≥ (A|S^{d-1}| - ε)log K` for large `K` (`|ω|^ds_J² → A`, `|S^{d-1}| = d|B₁|`). -/
theorem BoundaryScoreAss.sJ_sq_lower {d q : ℕ} (hd : 0 < d) {J : Fin q}
    {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) :
    ∀ ε > 0, ∀ᶠ K in atTop, (A * Vd d - ε) * Real.log K ≤
      ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), s J ω ^ 2 := by
  intro ε hε
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hV := Vd_pos hd
  set η := ε / (2 * Vd d)
  have hη : 0 < η := by positivity
  obtain ⟨R, hR⟩ := hB.limJ η hη
  set R' := max R 1
  have hR'1 : 1 ≤ R' := le_max_right _ _
  set X := (A - η) * Vd d * Real.log R'
  filter_upwards [eventually_ge_atTop R', Real.tendsto_log_atTop.eventually_ge_atTop (2 * |X| / ε)]
    with K hK hlogK
  have hcont : Continuous fun ω => s J ω ^ 2 := (continuous_score hB J).pow 2
  have hsub : (annulus R' K : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedAnnulus 1 K := fun x hx =>
    ⟨le_trans hR'1 hx.1, hx.2.le⟩
  have hiS : IntegrableOn (fun ω => s J ω ^ 2) (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))) :=
    hcont.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)
  have h1 : ∫ ω in (annulus R' K : Set (EuclideanSpace ℝ (Fin d))), s J ω ^ 2 ≤
      ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), s J ω ^ 2 :=
    setIntegral_mono_set hiS (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun x hx => hsub hx)
  have hi2 : IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) => (A - η) * ‖ω‖ ^ (-(d : ℝ)))
      (annulus R' K) := (integrableOn_annulus_rpow volume (by linarith) (by positivity)).const_mul _
  have h2 : ∫ ω in (annulus R' K : Set (EuclideanSpace ℝ (Fin d))), (A - η) * ‖ω‖ ^ (-(d : ℝ)) ≤
      ∫ ω in (annulus R' K : Set (EuclideanSpace ℝ (Fin d))), s J ω ^ 2 := by
    refine setIntegral_mono_on hi2 (hiS.mono_set hsub) (measurableSet_annulus _ _) fun ω hω => ?_
    have hω1 : 1 ≤ ‖ω‖ := le_trans hR'1 hω.1
    have hl := (abs_le.1 (hR ω (le_trans (le_max_left _ _) hω.1))).1
    have hpos : 0 < ‖ω‖ ^ d := by positivity
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  have h3 : ∫ ω in (annulus R' K : Set (EuclideanSpace ℝ (Fin d))), (A - η) * ‖ω‖ ^ (-(d : ℝ)) =
      (A - η) * Vd d * (Real.log K - Real.log R') := by
    rw [integral_const_mul]
    have := integral_annulus_inv_dim (E := EuclideanSpace ℝ (Fin d)) volume (by linarith : (0 : ℝ) < R') hK
    rw [hfin] at this
    rw [this, Real.log_div (by linarith : (0 : ℝ) < K).ne' (by linarith : (0 : ℝ) < R').ne']
    unfold Vd; ring
  have hηV : η * Vd d = ε / 2 := by
    simp only [η]; generalize Vd d = v at hV ⊢; field_simp
  have hX : X ≤ ε / 2 * Real.log K := by
    have := (div_le_iff₀ hε).1 hlogK
    have hXa := le_abs_self X
    nlinarith
  have hfin2 : (A * Vd d - ε) * Real.log K ≤ (A - η) * Vd d * (Real.log K - Real.log R') := by
    have e : (A - η) * Vd d * (Real.log K - Real.log R') = A * Vd d * Real.log K - η * Vd d * Real.log K - X := by
      simp only [X]; ring
    rw [e, hηV]; nlinarith
  linarith

/-- From `∀ε>0, eventually (A' - ε)L ≤ G` (`L > 0` eventually) to one `o ≥ 0`, `o → 0`, with `(A' - o)L ≤ G`. -/
lemma exists_o_of_forall_eventually {A' : ℝ} {L G : ℕ → ℝ} (hL : ∀ᶠ n in atTop, 0 < L n)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, (A' - ε) * L n ≤ G n) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ (∀ n, 0 ≤ o n) ∧ ∀ᶠ n in atTop, (A' - o n) * L n ≤ G n := by
  refine ⟨fun n => max 0 (A' - G n / L n), ?_, fun n => le_max_left _ _, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (le_max_left _ _), fun b hb => ?_⟩
    filter_upwards [hL, h (b / 2) (by positivity)] with n hLn hn
    have : A' - b / 2 ≤ G n / L n := (le_div_iff₀ hLn).2 hn
    exact lt_of_le_of_lt (max_le (by linarith) (by linarith) : max 0 (A' - G n / L n) ≤ b / 2) (by linarith)
  · filter_upwards [hL] with n hLn
    have h1 : A' - G n / L n ≤ max 0 (A' - G n / L n) := le_max_right _ _
    calc (A' - max 0 (A' - G n / L n)) * L n ≤ (A' - (A' - G n / L n)) * L n :=
          mul_le_mul_of_nonneg_right (by linarith) hLn.le
      _ = G n := by field_simp; ring

lemma dot_self_nonneg' {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- **The trace link (item 4 of `gd-thm:lower`), the one named input**: `pa-eq:trace` for `T' ⊂ T_n` combined with
`I_{T_n} ⪰ I_{T'}`, i.e. eventually, for all `v` with `v_J = 1`,
`X_j(1 - a' - o_n){(1-η)(∫_{ρ≤|ω|≤K}s_v² - E_lat) - η⁻¹E_diag} ≤ vᵀI_nv`, with the concrete `E_lat = ElatC`,
`E_diag = EdiagC` of `lem:tv-sum` for the power envelope system `m = C₀∑|v_a|w_{γ_a}`, `o = mw_1`. -/
def TraceLinkHyp {d q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q)
    (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (C Cd C₀ r R τ a' Xj η : ℝ) (K ρ ε' : ℕ → ℝ) :
    Prop :=
  ∃ oT : ℕ → ℝ, Tendsto oT atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
    Xj * (1 - a' - oT n) * ((1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
        (∑ b, v b * s b ω) ^ 2) -
      ElatC d C r (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)) -
      η⁻¹ * EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)) ≤
      v ⬝ᵥ (I n *ᵥ v)

/-- **The design inputs**: `K = h^{-(1-a)}` and `log(1/h) ≥ (1/d - o)log n` give `log K ≥ (1-a)/(2d)·log n`
eventually; with `ρ → ∞` and `log ρ = o(log n)`, `log ρ/log K → 0`, `K → ∞` and `r < ρ ≤ K` eventually. -/
theorem design_inputs {d : ℕ} (hd : 0 < d) {a r : ℝ} (ha : a < 1) {h K ρ oh : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hKh : ∀ n, K n = h n ^ (-(1 - a))) (hoh : Tendsto oh atTop (𝓝 0))
    (hdes : ∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n))
    (hρ1 : ∀ n, 1 ≤ ρ n) (hρ : Tendsto ρ atTop atTop)
    (hρlog : Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0)) :
    (∀ n, 0 < K n) ∧ (∀ n, Real.log (K n) = (1 - a) * Real.log (1 / h n)) ∧
    Tendsto (fun n => Real.log (K n)) atTop atTop ∧ Tendsto K atTop atTop ∧
    Tendsto (fun n => Real.log (ρ n) / Real.log (K n)) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, r < ρ n ∧ ρ n ≤ K n := by
  have hKpos : ∀ n, 0 < K n := fun n => by rw [hKh]; exact Real.rpow_pos_of_pos (hh n) _
  have hlogK : ∀ n, Real.log (K n) = (1 - a) * Real.log (1 / h n) := fun n => by
    rw [hKh, Real.log_rpow (hh n), one_div, Real.log_inv]; ring
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set cK := (1 - a) / (2 * d)
  have hcK : 0 < cK := div_pos (by linarith) (by positivity)
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hKlow : ∀ᶠ n : ℕ in atTop, cK * Real.log n ≤ Real.log (K n) := by
    filter_upwards [hdes, hoh.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * d))),
      hlogn.eventually_ge_atTop 0] with n h1 h2 h3
    rw [hlogK]
    have h4 : 1 / (2 * (d : ℝ)) * Real.log n ≤ (1 / (d : ℝ) - oh n) * Real.log n := by
      refine mul_le_mul_of_nonneg_right ?_ h3
      have : 1 / (d : ℝ) = 2 * (1 / (2 * d)) := by field_simp
      linarith
    have h5 := mul_le_mul_of_nonneg_left (h4.trans h1) (by linarith : (0 : ℝ) ≤ 1 - a)
    refine le_trans (le_of_eq ?_) h5
    simp only [cK]; field_simp
  have hLK : Tendsto (fun n => Real.log (K n)) atTop atTop :=
    tendsto_atTop_mono' _ hKlow (hlogn.const_mul_atTop hcK)
  have hK : Tendsto K atTop atTop :=
    (Real.tendsto_exp_atTop.comp hLK).congr fun n => by simp [Real.exp_log (hKpos n)]
  have hρK : Tendsto (fun n => Real.log (ρ n) / Real.log (K n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => Real.log (ρ n) / Real.log n / cK) atTop (𝓝 0) := by
      simpa using hρlog.div_const cK
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [hLK.eventually_gt_atTop 0] with n hn
      exact div_nonneg (Real.log_nonneg (hρ1 n)) hn.le
    · filter_upwards [hKlow, hlogn.eventually_gt_atTop 0] with n h1 h2
      rw [div_div, mul_comm (Real.log n)]
      exact div_le_div_of_nonneg_left (Real.log_nonneg (hρ1 n)) (by positivity) h1
  refine ⟨hKpos, hlogK, hLK, hK, hρK, ?_⟩
  filter_upwards [hρ.eventually_gt_atTop r, hρK.eventually (ge_mem_nhds one_pos), hLK.eventually_gt_atTop 0]
    with n h1 h2 h3
  refine ⟨h1, ?_⟩
  have : Real.log (ρ n) ≤ Real.log (K n) := by rwa [div_le_one h3] at h2
  exact (Real.log_le_log_iff (by linarith [hρ1 n]) (hKpos n)).1 this

set_option maxHeartbeats 1000000 in
/-- **An instance of `LowerStepInputs` on `H = L²(ℝ^d)` from Assumption `gd-ass:boundary`** (item 3 of D5):
`s_J ↦ 1_{1≤|ω|≤K_n}s_J`, `w_j ↦ 1_{1≤|ω|≤K_n}s_j/b_j(K_n)`, `b = (b_j(K_n))_j`, `L = log K_n`,
`I_v = ∫_{ρ≤|ω|≤K}s_v²`, `E_lat = ElatC`, `E_diag = EdiagC`, `V = {v_J = 1}`, `ℓ = 0`, `A' = A|S^{d-1}|`,
`c₁ = c_G/2`, `q_c = q`, `C_R = C'R²·2d|B₁|`, `T = C'max(2d|B₁|, c_b⁻¹)τ²`. Hypotheses: the score part of
`gd-ass:boundary` with `A > 0`; the design (`K = h^{-(1-a)}`, `a < 1`, `log(1/h) ≥ (1/d - o)log n`); `ρ ≥ 1`,
`ρ → ∞`, `log ρ = o(log n)`; `ε' → 0` (Lemma `gd-lem:close`); `I_n ⪰ 0`; and the trace link `TraceLinkHyp`. -/
theorem lowerStepInputs_of_boundary {d q : ℕ} (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {C Cd C₀ : ℝ} (hC : 0 ≤ C)
    (hCd : 0 ≤ Cd) :
    ∃ c₁ > 0, ∃ C' ≥ 0, ∃ cb > 0, ∀ (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (a a' Xj η R τ r : ℝ)
      (h K ρ ε' oh : ℕ → ℝ), a < 1 → a' < 1 → 0 ≤ Xj → 0 ≤ r →
      (∀ n, 0 < h n) → (∀ n, K n = h n ^ (-(1 - a))) → Tendsto oh atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) →
      (∀ n, 1 ≤ ρ n) → Tendsto ρ atTop atTop → Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) →
      Tendsto ε' atTop (𝓝 0) → (∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v)) →
      TraceLinkHyp I J s γ C Cd C₀ r R τ a' Xj η K ρ ε' →
      LowerStepInputs I J (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) {v | v J = 1} d a a' 0 Xj
        (A * Vd d) c₁ q (C' * R ^ 2 * (2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)))
        (C' * max (2 * Vd d) cb⁻¹ * τ ^ 2) η := by
  obtain ⟨cG, hcG, hgram⟩ := hB.gram
  obtain ⟨cb, hcb, hbtK⟩ := hB.hbt hd
  obtain ⟨Cs, _, hCs⟩ := hB.envAll
  obtain ⟨cbl, hcbl, hbl⟩ := hB.blow
  obtain ⟨C', hC', h3⟩ := lower_step3_power_logK hd J γ hB.γJ hB.γa (C₀ := C₀) hC hCd
  obtain ⟨D, hD⟩ := hB.inner_bdd hd
  refine ⟨cG / 2, by positivity, C', hC', cb, hcb, fun I a a' Xj η R τ r h K ρ ε' oh ha ha' hXj hr hh hKh hoh
    hdes hρ1 hρ hρlog hε' hPSD htr => ?_⟩
  obtain ⟨hKpos, hlogK, hLK, hK, hρK, hrρK⟩ := design_inputs (r := r) hd ha hh hKh hoh hdes hρ1 hρ hρlog
  set bt : ℕ → Fin q → ℝ := fun n b => bPaper s b (K n)
  have hbt : ∀ᶠ n in atTop, ∀ b, b ≠ J → cb * bSqP d (γ b) (K n) ≤ bt n b ^ 2 := hK.eventually hbtK
  obtain ⟨o3, ho3, h3n⟩ := h3 K ρ ε' r bt R τ cb hr hcb hK hρ1 hrρK hbt hε'
  obtain ⟨ob, hob, hbn⟩ := lower_band_power hd J γ hB.γJ hB.γa s (fun b ω _ => hCs b ω) K ρ bt cb hcb hK hρ1
    (hρ.eventually_ge_atTop 2) hρK hbt
  set F : ℕ → ℝ := fun n => ∫ ω in (closedAnnulus 1 (K n) : Set (EuclideanSpace ℝ (Fin d))), s J ω ^ 2
  obtain ⟨oA, hoA, hoA0, hAn⟩ := exists_o_of_forall_eventually (A' := A * Vd d) (L := fun n => Real.log (K n))
    (G := F) (hLK.eventually_gt_atTop 0) (fun ε hε => hK.eventually (hB.sJ_sq_lower hd ε hε))
  obtain ⟨oT, hoT, hTn⟩ := htr
  set sJ : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun n => cutLp (K n) (s J)
  set w : ℕ → {i : Fin q // i ≠ J} → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n i => cutLp (K n) (fun ω => s i ω / bPaper s i (K n))
  have hcs := continuous_score hB
  have hcw : ∀ n (i : {i : Fin q // i ≠ J}), Continuous fun ω => s i ω / bPaper s i (K n) :=
    fun n i => (hcs i).div_const _
  have hnormJ : ∀ n, ‖sJ n‖ ^ 2 = F n := fun n =>
    norm_sq_Lp_eq_setIntegral (closedAnnulus_measurableSet _ _) (cutLp_ae _ (hcs J))
  -- `‖s_J‖ → ∞`
  have hV := Vd_pos hd
  have hFlow : ∀ᶠ n in atTop, A * Vd d / 2 * Real.log (K n) ≤ F n := by
    filter_upwards [hK.eventually (hB.sJ_sq_lower hd (A * Vd d / 2) (by positivity))] with n hn
    exact le_trans (le_of_eq (by ring)) hn
  have hsJT : Tendsto (fun n => ‖sJ n‖) atTop atTop := by
    have h1 : Tendsto (fun n => Real.sqrt (A * Vd d / 2 * Real.log (K n))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hLK.const_mul_atTop (by positivity))
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hFlow] with n hn
    rw [← Real.sqrt_sq (norm_nonneg (sJ n)), hnormJ]
    exact Real.sqrt_le_sqrt hn
  set oe : ℕ → ℝ := fun n => |D| / ‖sJ n‖
  have hoe : Tendsto oe atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsJT
  set o : ℕ → ℝ := fun n => |oA n| + |oe n| + |ob n| + |o3 n| + |oT n| + |oh n|
  have ho : Tendsto o atTop (𝓝 0) := by
    have := (((((hoA.abs.add hoe.abs).add hob.abs).add ho3.abs).add hoT.abs).add hoh.abs)
    simpa [o] using this
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨o, fun n => Real.log (K n), sJ, w, bt,
    fun n v => ∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))), (∑ b, v b * s b ω) ^ 2,
    fun n v => ElatC d C r (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ),
    fun n v => EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ),
    ho, ?_⟩
  filter_upwards [hdes, hAn, hK.eventually hgram, hK.eventually hD, hK.eventually hbl, hK.eventually_ge_atTop 1,
    hsJT.eventually_gt_atTop 0, h3n, hbn, hTn, hrρK, hLK.eventually_ge_atTop 0, hlogn.eventually_ge_atTop 0,
    ho.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < 1 - a'))]
    with n hdes_n hA_n hgram_n hD_n hbl_n hK1 hsJpos h3_n hb_n hT_n hrρK_n hL0 hlogn0 hosmall
  have a1 := abs_nonneg (oA n)
  have a2 := abs_nonneg (oe n)
  have a3 := abs_nonneg (ob n)
  have a4 := abs_nonneg (o3 n)
  have a5 := abs_nonneg (oT n)
  have a6 := abs_nonneg (oh n)
  have hoe_le : |oe n| ≤ o n := by simp only [o]; linarith
  have hob_le : |ob n| ≤ o n := by simp only [o]; linarith
  have ho3_le : |o3 n| ≤ o n := by simp only [o]; linarith
  have hoT_le : |oT n| ≤ o n := by simp only [o]; linarith
  have hoh_le : |oh n| ≤ o n := by simp only [o]; linarith
  have hoA_le : |oA n| ≤ o n := by simp only [o]; linarith
  have hbpos : ∀ i, i ≠ J → 0 < bt n i := fun i hi =>
    lt_of_lt_of_le (mul_pos hcbl (Real.rpow_pos_of_pos (by linarith) _)) (hbl_n i hi)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- design
    have h1 : (1 - a) * (1 / (d : ℝ) - o n) * Real.log n ≤ (1 - a) * ((1 / (d : ℝ) - oh n) * Real.log n) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hlogn0
      linarith [le_abs_self (oh n)]
    have h2 := mul_le_mul_of_nonneg_left hdes_n (by linarith : (0 : ℝ) ≤ 1 - a)
    rw [hlogK n]; linarith
  · -- `‖s_J‖² ≥ (A' - o)log K`
    rw [hnormJ]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hL0) hA_n
    linarith [le_abs_self (oA n)]
  · -- Gram
    intro x
    have e := norm_sq_cut_comb (K n) 0 (hcs J) (hcw n) x
    rw [zero_smul, zero_add] at e
    simp only [zero_mul, zero_add] at e
    rw [e]
    have := hgram_n x
    linarith
  · -- `|⟪s_J, w_j⟫| ≤ o‖s_J‖`
    intro i
    rw [inner_cut (K n) (hcs J) (hcw n i)]
    refine (hD_n i.1 i.2).trans ?_
    have h1 : |D| = oe n * ‖sJ n‖ := by simp only [oe]; field_simp
    calc D ≤ |D| := le_abs_self D
      _ = oe n * ‖sJ n‖ := h1
      _ ≤ o n * ‖sJ n‖ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hoe_le) (norm_nonneg _)
  · intro v hv
    set x := xco (J := J) (bt n) v
    have hX : 0 ≤ x ⬝ᵥ x := dot_self_nonneg' x
    have hLX : 0 ≤ Real.log (K n) + x ⬝ᵥ x := by linarith
    obtain ⟨hE1, hE2⟩ := h3_n v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- band
      have e := norm_sq_cut_comb (K n) 1 (hcs J) (hcw n) x
      rw [one_smul] at e
      have hint : ∀ ω, 1 * s J ω + ∑ i, x i * (s i ω / bPaper s i (K n)) = ∑ b, v b * s b ω := fun ω => by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ J, hv, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : bPaper s i.1 (K n) ≠ 0 := (hbpos i.1 i.2).ne'
        simp only [x, xco, bt]
        field_simp
      simp only [hint] at e
      change ‖sJ n + ∑ i, x i • w n i‖ ^ 2 - o n * (Real.log (K n) + x ⬝ᵥ x) ≤ _
      rw [e]
      have hcv : Continuous fun ω => (∑ b, v b * s b ω) ^ 2 :=
        (continuous_finsetSum _ fun b _ => continuous_const.mul (hcs b)).pow 2
      have hsplit := setIntegral_closedAnnulus_split_le (E := EuclideanSpace ℝ (Fin d)) volume
        (f := fun ω => (∑ b, v b * s b ω) ^ 2) (fun ω => sq_nonneg _)
        (hcv.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)) (hρ1 n) hrρK_n.2
      have hb2 := hb_n v hv
      have hb3 : ob n * (Real.log (K n) + x ⬝ᵥ x) ≤ o n * (Real.log (K n) + x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hob_le) hLX
      linarith
    · -- `E_lat`
      exact hE1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ho3_le) hLX)
    · -- `E_diag`
      refine hE2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
      have h1 : o3 n ≤ o n := (le_abs_self _).trans ho3_le
      have := mul_le_mul_of_nonneg_right h1 hL0
      have := mul_le_mul_of_nonneg_right h1 hX
      nlinarith
    · -- the trace link, with `o ≥ o_T`
      have hT := hT_n v hv
      set B := (1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
          (∑ b, v b * s b ω) ^ 2) -
        ElatC d C r (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)) -
        η⁻¹ * EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)
      have hcoef : 0 ≤ Xj * (1 - a' - o n) := mul_nonneg hXj (by linarith)
      by_cases hB0 : 0 ≤ B
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hB0) hT
        exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (oT n)]) hXj
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hcoef (by linarith)) (hPSD n v)

end MLEJets.Part1Lower
