import MLEJets.Bridge.NlSparseClass_56c
import MLEJets.GridTaper.FarGridCube
import MLEJets.GridTaper.FarBlockDataGrid
import GaussianLean.Lattice.BandLatticeSet

/-!
# `lem:far-sparse` (supp/tool_far.tex), full statement

Grid data on `G_h = hℤ^d ∩ D`, `D` any set (the points are listed as `h·m_j`, `m` injective, `h·z ∈ D ↔ z ∈ range m`);
taper `χ ∈ C_c^∞(D°)`, `χ ≢ 0`; `X_k = h^d∑_{t ∈ G_h} χ(t)e^{-i⟨k,t⟩}Y(t)`; `𝒦_R = (2πR/L_χ)ℤ^d ∩ B_h` in the lexicographically
positive half-space, `B_h = {π/(4h) ≤ |ω| ≤ π/(2h)}` (`KG`); `𝒢_h` = `ClassGh`: even, continuous, two-sided bound with some
`b ∈ [(β₋+d/2)/2, β₊]`, `C¹` off the origin with `|∇ log g| ≤ Cw₁` there; `φ_g = g_h` (`foldEu h g`, all of `ℝ^d`, Euclidean
norms), `κ = kapG χ = ½(2π)^d‖χ‖₂²`. `statG` is the matrix of `𝐗 = (Re X_k, Im X_k)`, so `A[g] = statG Σ[g] statGᵀ`.

| paper | `lem_far_sparse_paper_56c` |
|---|---|
| variances of `Re X_k`, `Im X_k` are `κg_h(k){1+O(h)}` | conjunct 1 (constant independent of `M`, `R`) |
| (FR2) with `ε_n = C_M(R^{-M}+h^M)+Ch`, `ε'_n = 0`, every `M`, uniformly in `R ≥ 1`, `g ∈ 𝒢_h` | conjunct 2 |
| `|∇ log g_h| ≤ Ch` on `B'_h = {π/(8h) ≤ |ω| ≤ 3π/(4h)}` | conjunct 3 (with differentiability) |

No `sorry`, no `axiom`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid
  Metric Filter Topology
open scoped Matrix.Norms.L2Operator

namespace MLEJets.Far56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The class `𝒢_h`** of `lem:far-sparse`: smoothness `b ∈ [b₋, β₊]`. -/
def ClassGh (d : ℕ) (βlo βhi c C : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ b, bMin d βlo ≤ b ∧ b ≤ βhi ∧ ClassGb b c C g

/-- `𝒦_R`. -/
def KG (d : ℕ) (Lχ : ℝ) (R : ℕ) (h : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  bandPts d (2 * π * R / Lχ) (π / (2 * h)) (lexHalf d)

/-- `κ = ½(2π)^d‖χ‖₂²`. -/
def kapG (χ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := (2 * π) ^ d * (∫ x, χ x ^ 2) / 2

/-- The rows of `𝐗 = (Re X_k, Im X_k)_{k ∈ S}`, `X_k = h^d∑_jχ(t_j)e^{-i⟨k,t_j⟩}Y(t_j)`. -/
def statG {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (S : Finset (EuclideanSpace ℝ (Fin d)))
    (t : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (S ⊕ S) (Fin n) ℝ :=
  Matrix.of (Sum.elim (fun k j => h ^ d * χ (t j) * Real.cos (inner ℝ (k : EuclideanSpace ℝ (Fin d)) (t j)))
    (fun k j => -(h ^ d * χ (t j) * Real.sin (inner ℝ (k : EuclideanSpace ℝ (Fin d)) (t j)))))

/-- The nominal variances `κg_h(k)`, each for `Re X_k` and `Im X_k`. -/
def DG (χ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (S : Finset (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : S ⊕ S → ℝ :=
  Sum.elim (fun k => kapG χ * foldEu h g k) (fun k => kapG χ * foldEu h g k)

/-- `t` lists `G_h = hℤ^d ∩ D`. -/
def IsGrid {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ m : Fin n → Fin d → ℤ, Function.Injective m ∧ (∀ j, t j = h • zE (m j)) ∧
    ∀ z : Fin d → ℤ, h • zE z ∈ D ↔ z ∈ Set.range m

/-! ### Links with the library's grid statistic -/

/-- `e^{i⟨k,t⟩}` form of the rows. -/
lemma statG_eq {n : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (S : Finset (EuclideanSpace ℝ (Fin d)))
    {t : Fin n → EuclideanSpace ℝ (Fin d)} {m : Fin n → Fin d → ℤ} (hm : ∀ j, t j = h • zE (m j)) :
    statG χ h S t = Wgrid h χ m S := by
  have key : ∀ (k : EuclideanSpace ℝ (Fin d)) (j : Fin n), gridVec h χ k (m j) =
      ((h ^ d * χ (t j) : ℝ) : ℂ) * ((Real.cos (inner ℝ k (t j)) : ℝ) + (Real.sin (inner ℝ k (t j)) : ℝ) * Complex.I) := by
    intro k j
    unfold gridVec
    rw [← hm j, Complex.exp_mul_I]
    push_cast; ring
  ext i j
  rcases i with k | k
  · simp only [statG, Wgrid, realRows, xRows, Matrix.of_apply, Sum.elim_inl, key, Complex.conj_re, Complex.re_ofReal_mul,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  · simp only [statG, Wgrid, realRows, xRows, Matrix.of_apply, Sum.elim_inr, key, Complex.conj_im, Complex.im_ofReal_mul,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    ring

lemma specCov_eq_gridSig {n : ℕ} {h : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)} {m : Fin n → Fin d → ℤ}
    (hm : ∀ j, t j = h • zE (m j)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    specCov volume t g = gridSig (dotB d) h m fun η => g (WithLp.toLp 2 η) := by
  rw [specCov_eq_covMat_dot]
  have : (fun i => WithLp.ofLp (t i)) = fun i => h • intVec (m i) := by
    funext i; rw [hm i]; ext j; simp [zE, intVec]
  rw [this]

/-- `𝒢_h` in the sup-norm form of the library, constants uniform in `b`. -/
lemma ClassGb.inFarClass {b βhi c C : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ClassGb b c C g) (hc : 0 < c) (hC : 0 < C)
    (hb : (d : ℝ) / 2 < b) (hbb : b ≤ βhi) :
    InFarClass (c * (max 1 √d) ^ (-(2 * βhi))) C (C * max 1 √d) (2 * b) fun η => g (WithLp.toLp 2 η) := by
  have hpos : ∀ ω, 0 < g ω := fun ω => lt_of_lt_of_le (by positivity) (hg.lower ω)
  have hd : ∀ y : E, y ≠ 0 → HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hg.c1 y hy).differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inFarClass_of_euclid (f := fun η => g (WithLp.toLp 2 η)) (c := c) (C := C) (A := C)
    (s := 2 * b) hc.le hC.le (by linarith) (fun η => hg.lower _) (fun η => hg.upper _)
    (hg.cont.comp (PiLp.continuous_toLp 2 _)).measurable (fun η => hg.even _) (fun y => fderiv ℝ g y) (fun y hy => hd y hy)
    (fun y hy => by
      have h0 := hg.grad y hy
      have h7 : fderiv ℝ (fun x => Real.log (g x)) y = (g y)⁻¹ • fderiv ℝ g y := ((hd y hy).log (hpos y).ne').fderiv
      rw [h7, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos y)), inv_mul_le_iff₀ (hpos y)] at h0
      show _ ≤ C * (1 + ‖y‖)⁻¹ * g y
      linarith)
  refine ⟨h1, fun η => le_trans ?_ (h2 η), h3, h4, h5, h6⟩
  have hK : (1 : ℝ) ≤ max 1 √d := le_max_left _ _
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.le) (by positivity)
  exact rpow_le_rpow_of_exponent_le hK (by linarith)

/-- `#𝒦_R ≤ C h^{-d}`, uniformly in `R ≥ 1`. -/
lemma KG_card_le (hd : 1 ≤ d) {Lχ : ℝ} (hL : 0 < Lχ) :
    ∃ Cc ≥ (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h, 0 < h → h ≤ h₀ → ∀ R : ℕ, 1 ≤ R → ((KG d Lχ R h).card : ℝ) ≤ Cc * h ^ (-(d : ℝ)) := by
  set a := 2 * π / Lχ
  have ha : 0 < a := by positivity
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hsd : 0 < a * √d / 2 + 1 := by positivity
  refine ⟨π ^ d * V / a ^ d, by positivity, π / (2 * (a * √d / 2 + 1)), by positivity, fun h hh hh0 R hR => ?_⟩
  have hsub : (KG d Lχ R h) ⊆ bandPts d a (π / (2 * h)) (lexHalf d) := by
    intro k hk
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    obtain ⟨m, rfl, h1, h2, h3⟩ := mem_bandPts (by positivity) hk
    have e : lcPt d (2 * π * R / Lχ) m = lcPt d a (fun i => (R : ℤ) * m i) := by
      ext i; simp only [lcPt, a]; push_cast; ring
    rw [e] at h1 h2 h3 ⊢
    exact Finset.mem_image_of_mem _ ((mem_bandIdx ha _).2 ⟨⟨h1, h2⟩, h3⟩)
  have hc := bandIdx_card_le (d := d) (K := π / (2 * h)) ha (by
    rw [le_div_iff₀ (by positivity)] at hh0 ⊢
    nlinarith) (lexHalf d)
  have h1 : ((KG d Lχ R h).card : ℝ) ≤ (bandIdx d a (π / (2 * h)) (lexHalf d)).card := by
    rw [← bandPts_card ha.ne']; exact_mod_cast Finset.card_le_card hsub
  refine h1.trans ?_
  have e : (2 * (π / (2 * h))) ^ d = π ^ d * h ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hh.le, Real.rpow_natCast, show 2 * (π / (2 * h)) = π / h by field_simp, div_pow]; rfl
  rw [e] at hc
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The hypotheses of the taper lemmas for `F_h = g_h`, uniformly over `𝒢_h` (from the proof of `far_sparse_fold_range`). -/
lemma gridHyp_range {c C sm sp : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hsm : (d : ℝ) < sm) (hsp : sm ≤ sp) :
    ∃ Cf > (0 : ℝ), ∃ c0 > (0 : ℝ), ∃ CI ≥ (0 : ℝ), ∀ s, sm ≤ s → s ≤ sp → ∀ f : (Fin d → ℝ) → ℝ,
      (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) → (∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) → Measurable f →
      GridHyp (fun h => foldE (d := d) h f) (sp / 2) Cf c0 CI := by
  have hC : 0 < C := hc.trans_le hcC
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set B := C + C * π ^ (-sp) * (1 + π) ^ sp * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm)
  have hCB : C ≤ B := by
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm) := tsum_nonneg fun q => Real.rpow_nonneg (norm_nonneg _) _
    have := pi_pos
    have : 0 ≤ C * π ^ (-sp) * (1 + π) ^ sp * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm) := by positivity
    linarith
  set I := ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-sm)
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (by positivity) _
  refine ⟨B / c, div_pos (hC.trans_le hCB) hc, c * (1 + π) ^ (-sp), by have := pi_pos; positivity, B * I,
    mul_nonneg (hC.le.trans hCB) hI0, fun s hs1 hs2 f hlo hhi hmeas => ?_⟩
  have hs : (d : ℝ) < s := hsm.trans_le hs1
  have hB := foldOneConst_le_range hC.le hsm hs1 hs2
  have hInt : ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s) ≤ I :=
    integral_mono (integrable_one_add_norm (by simpa using hs)) (integrable_one_add_norm (by simpa using hsm))
      (fun x => rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith))
  exact (gridHyp_foldE hc hlo hhi hs hmeas).mono (by linarith) (div_le_div_of_nonneg_right hB hc.le)
    (by have := pi_pos; positivity)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith [pi_pos]) (by linarith)) hc.le)
    (mul_le_mul hB hInt (integral_nonneg fun x => Real.rpow_nonneg (by positivity) _) (hC.le.trans hCB))

/-! ### The gradient of `log g_h` -/

/-- **`|∇ log g_h| ≤ Ch` on `B'_h`.** -/
theorem grad_log_fold {b₀ B c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hb₀ : (d : ℝ) / 2 < b₀) (hB : b₀ ≤ B) :
    ∃ C' ≥ (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ b, b₀ ≤ b → b ≤ B → ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ClassGb b c C g →
      ∀ h, 0 < h → h ≤ h₀ → ∀ ω : EuclideanSpace ℝ (Fin d), π / (8 * h) ≤ ‖ω‖ → ‖ω‖ ≤ 3 * π / (4 * h) →
        DifferentiableAt ℝ (foldEu h g) ω ∧ ‖fderiv ℝ (fun x => Real.log (foldEu h g x)) ω‖ ≤ C' * h := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨c', hc', C'', hC'', Cg, Λ, hΛ, hsm⟩ := exists_smoothing (d := d) (c := c) (C := C) (B := B) hc hC (by linarith)
  set K := max 1 √(d : ℝ)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := by linarith
  set A := |Cg| * K
  refine ⟨K * A * (8 / π), by positivity, π / (32 * K), by positivity, fun b hb1 hb2 g hg h hh hh0 ω h1 h2 => ?_⟩
  have hπ := pi_pos
  obtain ⟨g₁, g₂, hi, -⟩ := hsm b (by linarith) hb2 g hg
  obtain ⟨k1, k2, k3, k4, k5⟩ := hi 0
  simp only [Matrix.cons_val_zero] at k1 k2 k3 k4 k5
  have hs : (d : ℝ) < 2 * b := by linarith
  set f : (Fin d → ℝ) → ℝ := fun η => g₁ (WithLp.toLp 2 η)
  obtain ⟨hlo, hhi⟩ := supBounds_of_euclid (f := f) hc'.le (by linarith : 0 ≤ 2 * b) (fun η => k3 _) (fun η => k4 _)
  have hpos : ∀ ω, 0 < g₁ ω := fun ω => lt_of_lt_of_le (by positivity) (k3 ω)
  set T : (Fin d → ℝ) →L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hT : ∀ x, T x = WithLp.toLp 2 x := fun x => rfl
  have hTn : ‖T‖ ≤ K := T.opNorm_le_bound (by positivity) fun x => by
    rw [hT]; exact (norm_toLp_le_sqrt x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hf : ∀ η, HasFDerivAt f ((fderiv ℝ g₁ (WithLp.toLp 2 η)).comp T) η := fun η =>
    (k1.diff (WithLp.toLp 2 η)).hasFDerivAt.comp η T.hasFDerivAt
  have hf' : ∀ η, ‖(fderiv ℝ g₁ (WithLp.toLp 2 η)).comp T‖ ≤ A * wEnv 1 η * f η := by
    intro y
    set y' : E := WithLp.toLp 2 y
    have h0 := k1.grad y'
    have h7 : fderiv ℝ (fun x => Real.log (g₁ x)) y' = (g₁ y')⁻¹ • fderiv ℝ g₁ y' :=
      ((k1.diff y').hasFDerivAt.log (hpos y').ne').fderiv
    rw [h7, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos y')), inv_mul_le_iff₀ (hpos y')] at h0
    have hw : (1 + ‖y'‖)⁻¹ ≤ wEnv 1 y := by
      rw [wEnv, rpow_neg_one]
      exact inv_anti₀ (by positivity) (by linarith [(norm_compare y).1])
    have hw0 : 0 < (1 + ‖y'‖)⁻¹ := by positivity
    calc _ ≤ ‖fderiv ℝ g₁ y'‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (g₁ y' * (|Cg| * wEnv 1 y)) * K := by
          refine mul_le_mul (h0.trans ?_) hTn (norm_nonneg _) (by have := hpos y'; have := hw0.trans_le hw; positivity)
          refine mul_le_mul_of_nonneg_left ?_ (hpos y').le
          exact mul_le_mul (le_abs_self _) hw hw0.le (abs_nonneg _)
      _ = _ := by simp only [A, f, y']; ring
  have hGG := gridGrad_foldE (f := f) (C := C'') (s := 2 * b) (by positivity) hlo hhi hs (by positivity : 0 ≤ A) hf hf'
  -- near `ω` the foldings of `g` and `g₁` agree
  have hloc : foldEu h g =ᶠ[𝓝 ω] foldE h f := by
    have hop : ball ω 1 ∈ 𝓝 ω := ball_mem_nhds ω one_pos
    have hh32 : 4 ≤ π / (8 * h * K) := by
      rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ (by positivity)] at hh0; linarith
    filter_upwards [hop] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    refine tsum_congr fun q => ?_
    show g _ = g₁ _
    refine (k5 _ ?_).symm
    set η := WithLp.ofLp x
    -- the alias is at sup norm at least `1`
    have hx1 : ‖x‖ ≤ ‖ω‖ + 1 := by linarith [norm_sub_norm_le x ω]
    have hx2 : ‖ω‖ - 1 ≤ ‖x‖ := by have := norm_sub_norm_le ω x; rw [norm_sub_rev] at this; linarith
    have hηs : ‖x‖ ≤ K * ‖η‖ :=
      (norm_toLp_le_sqrt η).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hη1 : 2 ≤ ‖η‖ := by
      have e : π / (8 * h) = π / (8 * h * K) * K := by field_simp
      have : 4 * K ≤ π / (8 * h) := by rw [e]; exact mul_le_mul_of_nonneg_right hh32 hK.le
      by_contra hcon; push Not at hcon
      have : K * ‖η‖ < K * 2 := mul_lt_mul_of_pos_left hcon hK
      linarith
    have hηi : ∀ i, |η i| ≤ π / h := fun i => by
      have h3 : |η i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
      have h4 : 4 ≤ π / (8 * h) := by
        refine hh32.trans (div_le_div_of_nonneg_left hπ.le (by positivity) ?_)
        nlinarith
      have h5 : π / h = 8 * (π / (8 * h)) := by field_simp
      have h6 : 3 * π / (4 * h) = 6 * (π / (8 * h)) := by field_simp; norm_num
      linarith
    have h7 := norm_le_norm_add_alias hh hηi q
    have h8 := (norm_compare (η + (2 * π / h) • intVec q)).1
    have e : x + WithLp.toLp 2 ((2 * π / h) • intVec q) = WithLp.toLp 2 (η + (2 * π / h) • intVec q) := rfl
    rw [e]; linarith
  have hdiff := hGG.diff h hh ω
  refine ⟨hdiff.congr_of_eventuallyEq hloc, ?_⟩
  have hl2 : (fun x => Real.log (foldEu h g x)) =ᶠ[𝓝 ω] fun x => Real.log (foldE h f x) := by
    filter_upwards [hloc] with x hx; rw [hx]
  rw [hl2.fderiv_eq]
  refine (hGG.grad h hh ω).trans ?_
  have hωC : ω ∈ Ch h := fun i => by
    have h3 : |ω i| ≤ ‖ω‖ := by simpa using PiLp.norm_apply_le ω i
    have : 3 * π / (4 * h) ≤ π / h := by
      rw [div_le_div_iff₀ (by positivity) hh]; nlinarith
    linarith
  have hdist := norm_le_distH_of_mem_Ch hh hωC
  have h9 : (1 + distH h ω)⁻¹ ≤ 8 / π * h := by
    rw [inv_le_comm₀ (by linarith [distH_nonneg h ω]) (by positivity)]
    have e : (8 / π * h)⁻¹ = π / (8 * h) := by field_simp
    rw [e]; linarith
  calc _ ≤ K * A * (8 / π * h) := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by ring

/-! ### The lemma -/

/-- The diagonal of `½ realCov(C,P)`: the variances of the real and imaginary parts. -/
lemma half_realCov_diag {K : Type*} [Fintype K] [DecidableEq K] (A P : Matrix K K ℂ) (X : K → ℝ) {c₁ c₂ : ℝ}
    (h : ∀ k, |(A k k).re - X k| ≤ c₁ * X k ∧ ‖P k k‖ ≤ c₂ * X k) (i : K ⊕ K) :
    |((1 / 2 : ℝ) • realCov A P) i i - Sum.elim (fun k => X k / 2) (fun k => X k / 2) i| ≤
      (c₁ + c₂) * Sum.elim (fun k => X k / 2) (fun k => X k / 2) i := by
  rcases i with k | k
  all_goals
    obtain ⟨u1, u2⟩ := h k
    have hre := (Complex.abs_re_le_norm (P k k)).trans u2
    rw [abs_le] at u1 hre
    have e : (c₁ + c₂) * (X k / 2) = (c₁ * X k + c₂ * X k) / 2 := by ring
    simp only [Matrix.smul_apply, realCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Complex.add_re, Complex.sub_re]
    rw [e, abs_le]
    constructor <;> linarith [u1.1, u1.2, hre.1, hre.2]

lemma Pkl_self (F : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (l : EuclideanSpace ℝ (Fin d)) : Pkl F h χ l l = ((Nk F h χ l : ℝ) : ℂ) := by
  unfold Pkl Nk
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [Complex.conj_mul']; push_cast; ring

/-- `‖Φa^{-k}‖ = ‖Φa^k‖`. -/
lemma Nk_neg {n : ℕ} {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ∀ z, z ∉ Set.range m → χ (h • zE z) = 0) {f : (Fin d → ℝ) → ℝ}
    (hFD : FoldDens h f) (k : EuclideanSpace ℝ (Fin d)) : Nk (foldE h f) h χ (-k) = Nk (foldE h f) h χ k := by
  have e1 := covMat_grid_quad_gridVec (dotB d) hh (fun ω x => dotB_apply ω x) hm hχ hFD k k
  have e2 := covMat_grid_quad_gridVec (dotB d) hh (fun ω x => dotB_apply ω x) hm hχ hFD (-k) (-k)
  rw [Pkl_self] at e1 e2
  have : ((Nk (foldE h f) h χ (-k) : ℝ) : ℂ) = ((Nk (foldE h f) h χ k : ℝ) : ℂ) := by
    rw [← e1, ← e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← conj_gridVec, ← conj_gridVec, Complex.conj_conj, covMat_apply_symm _ _ _ _ j i]
    ring
  exact_mod_cast this

/-- **Lemma `lem:far-sparse`** (supp/tool_far.tex); see the module docstring. -/
theorem lem_far_sparse_paper_56c (hd : 1 ≤ d) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo)
    (hhi : βlo ≤ βhi) {D : Set (EuclideanSpace ℝ (Fin d))} {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) (hχD : tsupport χ ⊆ interior D) {Lχ : ℝ} (hL : 0 < Lχ) :
    -- 1. variances
    (∃ C' ≥ (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h, 0 < h → h ≤ h₀ → ∀ R : ℕ, 1 ≤ R →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), IsGrid D h t → ∀ g, ClassGh d βlo βhi c C g →
      ∀ i, |(statG χ h (KG d Lχ R h) t * specCov volume t g * (statG χ h (KG d Lχ R h) t)ᵀ) i i -
          DG χ h (KG d Lχ R h) g i| ≤ C' * h * DG χ h (KG d Lχ R h) g i) ∧
    -- 2. (FR2)
    (∃ C' ≥ (0 : ℝ), ∀ M : ℝ, ∃ CM ≥ (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h, 0 < h → h ≤ h₀ → ∀ R : ℕ, 1 ≤ R →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), IsGrid D h t → ∀ g, ClassGh d βlo βhi c C g →
      ‖diagonal (fun i => (√(DG χ h (KG d Lχ R h) g i))⁻¹) *
          (statG χ h (KG d Lχ R h) t * specCov volume t g * (statG χ h (KG d Lχ R h) t)ᵀ) *
          diagonal (fun i => (√(DG χ h (KG d Lχ R h) g i))⁻¹) - 1‖ ≤
        CM * ((R : ℝ) ^ (-M) + h ^ M) + C' * h) ∧
    -- 3. the gradient
    (∃ C' ≥ (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ g, ClassGh d βlo βhi c C g → ∀ h, 0 < h → h ≤ h₀ →
      ∀ ω : EuclideanSpace ℝ (Fin d), π / (8 * h) ≤ ‖ω‖ → ‖ω‖ ≤ 3 * π / (4 * h) →
        DifferentiableAt ℝ (foldEu h g) ω ∧ ‖fderiv ℝ (fun x => Real.log (foldEu h g x)) ω‖ ≤ C' * h) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hbm : (d : ℝ) / 2 < bMin d βlo := by unfold bMin; linarith
  have hbm' : bMin d βlo ≤ βhi := by unfold bMin; linarith
  set K := max 1 √(d : ℝ)
  have hK1 : 1 ≤ K := le_max_left _ _
  set c₁ := c * K ^ (-(2 * βhi))
  have hc₁ : 0 < c₁ := by positivity
  set C₁ := max C c₁
  have hC₁ : 0 < C₁ := hC.trans_le (le_max_left _ _)
  have hsm : (d : ℝ) < 2 * bMin d βlo := by linarith
  have hκ2 : twoKappa χ / 2 = kapG χ := rfl
  have hκ := twoKappa_pos hχ hne
  -- the class and the vanishing of `χ` off the design
  have hcl : ∀ g, ClassGh d βlo βhi c C g → ∃ s, 2 * bMin d βlo ≤ s ∧ s ≤ 2 * βhi ∧
      InFarClass c₁ C₁ (C * K) s fun η => g (WithLp.toLp 2 η) := by
    rintro g ⟨b, hb1, hb2, hg⟩
    exact ⟨2 * b, by linarith, by linarith, InFarClass.mono_C (hg.inFarClass hc hC (by linarith) hb2) (le_max_left _ _)⟩
  have hoff : ∀ {n : ℕ} {h : ℝ} {m : Fin n → Fin d → ℤ}, (∀ z : Fin d → ℤ, h • zE z ∈ D ↔ z ∈ Set.range m) →
      ∀ z, z ∉ Set.range m → χ (h • zE z) = 0 := by
    intro n h m hm z hz
    by_contra h0
    exact hz ((hm z).1 (interior_subset (hχD (subset_tsupport χ h0))))
  have hDG : ∀ (h : ℝ) (S : Finset E) (g : E → ℝ),
      DG χ h S g = dVec χ (foldE h fun η => g (WithLp.toLp 2 η)) S := by
    intro h S g; funext i
    rcases i with k | k <;> simp only [DG, dVec, Sum.elim_inl, Sum.elim_inr] <;> rw [← hκ2, foldEu_eq] <;>
      simp only [foldE] <;> ring
  have hdotB : ∀ ω x : Fin d → ℝ, dotB d ω x = ∑ j, ω j * x j := fun ω x => dotB_apply ω x
  have he2 : ∀ h : ℝ, π / (2 * h) / 2 = π / (4 * h) := fun h => by ring
  refine ⟨?_, ?_, ?_⟩
  · -- variances
    obtain ⟨Cs, hCs, Cd, hCd, h1, hh1, H1⟩ := far_sparse_fold_range hc₁ (le_max_right C c₁) hsm
      (by positivity : 0 ≤ C * K) hχ hne (sp := 2 * βhi) (M := (d : ℝ) + 1) (by linarith)
    obtain ⟨Cf, hCf, c0, hc0, CI, hCI, hGH⟩ := gridHyp_range (d := d) hc₁ (le_max_right C c₁) hsm
      (by linarith : 2 * bMin d βlo ≤ 2 * βhi)
    obtain ⟨C2, hC2, h2, hh2, H2⟩ := taper_two_unif (d := d) (β := 2 * βhi / 2) (by linarith) hCf hc0 hCI hχ hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) 1 zero_le_one
    set C3 := C2 * (2 / π) + C2
    refine ⟨Cd + (1 + Cd) * C3, by positivity, min (min h1 h2) (min 1 (1 / (2 * (Cd + 1)))), by positivity, fun h hh hh0 R hR n t ht g hg => ?_⟩
    have l1 : h ≤ h1 := hh0.trans ((min_le_left _ _).trans (min_le_left _ _))
    have l2 : h ≤ h2 := hh0.trans ((min_le_left _ _).trans (min_le_right _ _))
    have l3 : h ≤ 1 := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
    have l4 : Cd * h ≤ 1 / 2 := by
      have := hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    obtain ⟨m, hm, htm, hmD⟩ := ht
    obtain ⟨s, hs1, hs2, hs, k1, k2, k3, k4, f', k5, k6⟩ := hcl g hg
    set S := KG d Lχ R h
    set f : (Fin d → ℝ) → ℝ := fun η => g (WithLp.toLp 2 η)
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have ha : 0 < 2 * π * R / Lχ := by positivity
    have hband : ∀ k ∈ S, π / (4 * h) ≤ ‖k‖ ∧ ‖k‖ ≤ π / (2 * h) := fun k hk => by
      have := bandPts_band ha (lexHalf d) k hk; rwa [he2] at this
    have hNk := (H1 s hs1 hs2 f f' k1 k2 k3 k4 k5 k6 h hh l1 _ ha S hband
      (bandPts_diff ha (lexHalf d)) (bandPts_sum ha (halfSpaceLike_lex (by omega)))).1
    have hFD := foldDens_of_bounds hc₁ k1 k2 hs k3 k4 hh l3
    have hF : ∀ k : E, 0 < foldE h f k := fun k => foldSum_pos hc₁ k1 k2 hs hh _
    have hev : ∀ k : E, foldE h f (-k) = foldE h f k := fun k => foldE_neg_of_even k4 k
    -- one point
    have key : ∀ k ∈ S, |Nk (foldE h f) h χ k - twoKappa χ * foldE h f k| ≤ Cd * h * (twoKappa χ * foldE h f k) ∧
        ‖Pkl (foldE h f) h χ k (-k)‖ ≤ (1 + Cd) * C3 * h * (twoKappa χ * foldE h f k) := by
      intro k hk
      refine ⟨hNk k hk, ?_⟩
      obtain ⟨b1, b2⟩ := hband k hk
      have hkC : k ∈ Chd h (1 / 2) := fun i => by
        have : |k i| ≤ ‖k‖ := by simpa using PiLp.norm_apply_le k i
        have e : π / (2 * h) = (1 - 1 / 2) * π / h := by field_simp; ring
        linarith
      have hP := H2 (fun h => foldE h f) (hGH s hs1 hs2 f k1 k2 k3) h hh l2 k hkC (-k) (neg_mem_Chd hkC)
      -- `Nk(-k)`: a second use of the diagonal bound through `Nk` symmetric
      have hNneg := Nk_neg hh hm (hoff hmD) hFD k
      have hX : 0 < twoKappa χ * foldE h f k := mul_pos hκ (hF k)
      have hNle : Nk (foldE h f) h χ k ≤ (1 + Cd) * (twoKappa χ * foldE h f k) := by
        have := (abs_le.1 (hNk k hk)).2
        have h3 : Cd * h * (twoKappa χ * foldE h f k) ≤ Cd * 1 * (twoKappa χ * foldE h f k) := by gcongr
        linarith
      have hN0 : 0 ≤ Nk (foldE h f) h χ k :=
        setIntegral_nonneg (measurableSet_Ch h) fun ω _ => mul_nonneg (hF ω).le (sq_nonneg _)
      rw [hNneg, Real.sqrt_mul_self hN0] at hP
      have hrate : C2 * (1 + ‖k - -k‖) ^ (-(1 : ℝ)) + C2 * h ^ (1 : ℝ) ≤ C3 * h := by
        have e : ‖k - -k‖ = 2 * ‖k‖ := by rw [sub_neg_eq_add, ← two_smul ℝ k, norm_smul]; simp
        rw [e, Real.rpow_neg_one, Real.rpow_one]
        have : (1 + 2 * ‖k‖)⁻¹ ≤ 2 / π * h := by
          rw [inv_le_comm₀ (by positivity) (by positivity)]
          have e : (2 / π * h)⁻¹ = 2 * (π / (4 * h)) := by field_simp; norm_num
          rw [e]; linarith
        have := mul_le_mul_of_nonneg_left this hC2
        simp only [C3]; linarith
      have h0 : 0 < Nk (foldE h f) h χ k := by
        have := (abs_le.1 (hNk k hk)).1
        nlinarith
      rw [div_le_iff₀ h0] at hP
      calc _ ≤ _ := hP
        _ ≤ (C3 * h) * ((1 + Cd) * (twoKappa χ * foldE h f k)) :=
            mul_le_mul hrate hNle h0.le (by positivity)
        _ = _ := by ring
    intro i
    rw [statG_eq χ h S htm, specCov_eq_gridSig htm, hDG, Wgrid_cov (dotB d) hh hdotB hm (hoff hmD) hFD S]
    have := half_realCov_diag (Matrix.of fun k l : S => Pkl (foldE h f) h χ k l)
      (Matrix.of fun k l : S => Pkl (foldE h f) h χ k (-l)) (fun k : S => twoKappa χ * foldE h f k) (c₁ := Cd * h)
      (c₂ := (1 + Cd) * C3 * h) (fun k => ⟨by
        rw [Matrix.of_apply, Pkl_self, Complex.ofReal_re]; exact (key k k.2).1, (key k k.2).2⟩) i
    rw [show (Cd + (1 + Cd) * C3) * h = Cd * h + (1 + Cd) * C3 * h by ring]
    exact this
  · -- (FR2)
    obtain ⟨Cc, hCc, h3, hh3, hcard⟩ := KG_card_le hd hL
    obtain ⟨Cs0, hCs0, Cd, hCd, h10, hh10, H10⟩ := far_sparse_fold_range hc₁ (le_max_right C c₁) hsm
      (by positivity : 0 ≤ C * K) hχ hne (sp := 2 * βhi) (M := (d : ℝ) + 1) (by linarith)
    obtain ⟨Cf, hCf, c0, hc0, CI, hCI, hGH⟩ := gridHyp_range (d := d) hc₁ (le_max_right C c₁) hsm
      (by linarith : 2 * bMin d βlo ≤ 2 * βhi)
    refine ⟨Cd, hCd, fun M => ?_⟩
    set M' := max M 1 + d
    have hM'd : (d : ℝ) < M' := by have := le_max_right M 1; simp only [M']; linarith
    obtain ⟨Cm, hCm, h20, hh20, H20⟩ := far_sparse_matrices_unif (d := d) (β := 2 * βhi / 2) (by linarith) hCf hc0 hCI hχ hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hM'd
    set a₁ := 2 * π / Lχ
    have ha₁ : 0 < a₁ := by positivity
    set CM := 4 * (Cm * a₁ ^ (-M') + Cm * Cc)
    refine ⟨CM, by positivity, min (min h10 h20) (min (min h3 1) (1 / (2 * (Cd + 1)))), by positivity,
      fun h hh hh0 R hR n t ht g hg => ?_⟩
    have l1 : h ≤ h10 := hh0.trans ((min_le_left _ _).trans (min_le_left _ _))
    have l2 : h ≤ h20 := hh0.trans ((min_le_left _ _).trans (min_le_right _ _))
    have l3 : h ≤ h3 := hh0.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have l5 : h ≤ 1 := hh0.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have l4 : Cd * h ≤ 1 / 2 := by
      have := hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    obtain ⟨m, hm, htm, hmD⟩ := ht
    obtain ⟨s, hs1, hs2, hs, k1, k2, k3, k4, f', k5, k6⟩ := hcl g hg
    set S := KG d Lχ R h
    set f : (Fin d → ℝ) → ℝ := fun η => g (WithLp.toLp 2 η)
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have ha : 0 < 2 * π * R / Lχ := by positivity
    have hband : ∀ k ∈ S, π / (4 * h) ≤ ‖k‖ ∧ ‖k‖ ≤ π / (2 * h) := fun k hk => by
      have := bandPts_band ha (lexHalf d) k hk; rwa [he2] at this
    have hNk := (H10 s hs1 hs2 f f' k1 k2 k3 k4 k5 k6 h hh l1 _ ha S hband
      (bandPts_diff ha (lexHalf d)) (bandPts_sum ha (halfSpaceLike_lex (by omega)))).1
    have hFD := foldDens_of_bounds hc₁ k1 k2 hs k3 k4 hh l5
    have hF : ∀ k : E, 0 < foldE h f k := fun k => foldSum_pos hc₁ k1 k2 hs hh _
    have hev : ∀ k : E, foldE h f (-k) = foldE h f k := fun k => foldE_neg_of_even k4 k
    have hkC : ∀ k ∈ S, k ∈ Chd h (1 / 2) := fun k hk i => by
      have h1 : |k i| ≤ ‖k‖ := by simpa using PiLp.norm_apply_le k i
      have e : π / (2 * h) = (1 - 1 / 2) * π / h := by field_simp; ring
      linarith [(hband k hk).2]
    obtain ⟨g1, g2⟩ := H20 (fun h => foldE h f) (hGH s hs1 hs2 f k1 k2 k3) h hh l2 _ ha (Cd * h) (by positivity)
      (by linarith) S hkC (fun k _ => hev k)
      (fun k hk => ⟨hNk k hk, by rw [Nk_neg hh hm (hoff hmD) hFD, hev]; exact hNk k hk⟩)
      (bandPts_diff ha (lexHalf d)) (bandPts_sum ha (halfSpaceLike_lex (by omega)))
    rw [statG_eq χ h S htm, specCov_eq_gridSig htm, hDG, Wgrid_normalized (dotB d) hh hdotB hm (hoff hmD) hFD S
      fun k => (mul_pos hκ (hF k)).le]
    refine ((far_real _ _).1.trans (add_le_add g1 g2)).trans ?_
    -- the rate
    have r1 : (2 * π * R / Lχ) ^ (-M') ≤ a₁ ^ (-M') * (R : ℝ) ^ (-M) := by
      rw [show 2 * π * (R : ℝ) / Lχ = a₁ * R by simp only [a₁]; ring, Real.mul_rpow ha₁.le hR'.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 ?_) (by positivity)
      have := le_max_left M 1; simp only [M']; linarith
    have r2 : (S.card : ℝ) * h ^ M' ≤ Cc * h ^ M := by
      calc _ ≤ (Cc * h ^ (-(d : ℝ))) * h ^ M' := mul_le_mul_of_nonneg_right (hcard h hh l3 R hR) (by positivity)
        _ = Cc * h ^ (max M 1) := by rw [mul_assoc, ← Real.rpow_add hh]; congr 2; simp only [M']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh l5 (le_max_left _ _)) hCc
    set X := Cm * (2 * π * R / Lχ) ^ (-M') + Cm * S.card * h ^ M'
    have p1 : 0 < (R : ℝ) ^ (-M) := by positivity
    have p2 : 0 < h ^ M := by positivity
    have hX0 : 0 ≤ X := by positivity
    have hX : X ≤ (Cm * a₁ ^ (-M') + Cm * Cc) * ((R : ℝ) ^ (-M) + h ^ M) := by
      have q1 := mul_le_mul_of_nonneg_left r1 hCm
      have q2 := mul_le_mul_of_nonneg_left r2 hCm
      have q3 : 0 ≤ Cm * a₁ ^ (-M') * h ^ M := by positivity
      have q4 : 0 ≤ Cm * Cc * (R : ℝ) ^ (-M) := by positivity
      calc X = Cm * (2 * π * R / Lχ) ^ (-M') + Cm * (S.card * h ^ M') := by simp only [X]; ring
        _ ≤ Cm * (a₁ ^ (-M') * (R : ℝ) ^ (-M)) + Cm * (Cc * h ^ M) := add_le_add q1 q2
        _ ≤ _ := by linarith
    have h2X : (1 + Cd * h) * X ≤ 2 * X := mul_le_mul_of_nonneg_right (by linarith) hX0
    calc _ ≤ Cd * h + 4 * X := by linarith
      _ ≤ Cd * h + 4 * ((Cm * a₁ ^ (-M') + Cm * Cc) * ((R : ℝ) ^ (-M) + h ^ M)) := by linarith
      _ = _ := by simp only [CM]; ring
  · obtain ⟨C', hC', h₀, hh₀, H⟩ := grad_log_fold (d := d) hc hC hbm hbm'
    exact ⟨C', hC', h₀, hh₀, fun g ⟨b, hb1, hb2, hg⟩ h hh hh0 ω h1 h2 => H b hb1 hb2 g hg h hh hh0 ω h1 h2⟩

end MLEJets.Far56c

#print axioms MLEJets.Far56c.lem_far_sparse_paper_56c
