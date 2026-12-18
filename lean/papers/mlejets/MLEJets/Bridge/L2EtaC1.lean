import MLEJets.Bridge.L2TailHS
import MLEJets.Bridge.L2KLLower
import MLEJets.Bridge.L2PaperWrap
import AsymptoticStats.ChaosEquicont

/-!
# `η ↦ Lₙ(0,η)` is `C¹` within `H` with Hilbert–Schmidt bounded derivative (`L²(C_h)` form)

For the covariance data `C` with the paper's `L²` representation, the whitened covariance at `(0,η)` is
`S(η) = Q(I + ΠR_{0,η}Π)Qᵀ` (`Q = Σ₀^{-1/2}Vₙ` orthogonal), so on a convex `H` with nonempty interior:

* the chaos matrix `N(η) = I - S(η)⁻¹` has derivative `∂_vN = S⁻¹Q(Π(∂_vr)Π)QᵀS⁻¹` within `H`, with
  `tr (∂_vN)² ≤ c₁⁻⁴ C_N² C_w ‖v‖²` ((F1), (N) first order `|∂_ηr| ≤ C_N w(ρ)`, `∫w(ρ)²Π ≤ C_w`);
* the Kullback–Leibler part `𝒦(η) = ½(log det S - tr N)` (`CovData.klM`) has derivative
  `∂_v𝒦 = ½(tr(S⁻¹∂_vS) - tr ∂_vN) = ½ tr(∂_vN · E)` (Jacobi's formula `MatDerivWithin.hasFDerivWithinAt_logDet`),
  `E = S - I`, so `|∂_v𝒦| ≤ ½ ‖∂_vN‖_HS ‖E‖_HS ≤ C‖v‖` (Step 2 of (d): `‖E_{0,η}‖²_HS ≤ C`, `trace_sq_sub_le`).

So `η ↦ Lₙ(0,η) = ½((By)ᵀN(η)(By) - tr N(η)) - 𝒦(η)` is `C¹` within `H` with derivative
`½(xᵀ∂N x - tr ∂N) - ∂𝒦`, `x = By` (`MatC1On`), with directional moments bounded uniformly in large `n`.

* `etaC1_l2`: the statement above, from the `L²` hypotheses at `u = 0` (as in `lkTailHS_l2`, without the affine
  parametrization: `H` has nonempty interior);
* `P3EtaC1`, `p3EtaC1_of_l2`: the Part 3 form (for every admissible `(𝒰ₙ, Uₙ, H, H₁)` with `int H ≠ ∅`), from the
  `L²` links;
* `p3_asymEquicont_L_of_etaC1`: hence `η ↦ Lₙ(0,η)` is asymptotically equicontinuous in probability on `H`
  (`AsymptoticStats.asymEquicontInProb_whitenedQuad`, Morrey with `s = r + 2`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
open AsymptoticStats (dirMat MatC1On)
open MLEJets.HSAnalysis AsymptoticStats MLEJets.DeriveSup MLEJets.DeriveRes
open scoped ENNReal Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {X : Type*} [MeasurableSpace X]

/-- `det S > 0` for the whitened covariance `S = Σ₀^{-1/2}ΣΣ₀^{-1/2}`. -/
lemma CovData.det_St_pos (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) : 0 < (C.St n u η).det := by
  rw [CovData.St, det_mul, det_mul, det_transpose]
  have h1 := (C.isUnit_det_wh n C.η₀).ne_zero
  have h2 := (C.Sig_pd n u η).det_pos
  have : 0 < (C.wh n C.η₀).det * (C.wh n C.η₀).det := mul_self_pos.2 h1
  nlinarith

/-- `tr(S⁻¹A) - tr(S⁻¹AS⁻¹) = tr((S⁻¹AS⁻¹)(S - I))` for invertible `S`. -/
lemma trace_inv_mul_sub_sandwich {k : ℕ} (S A : Matrix (Fin k) (Fin k) ℝ) (hS : IsUnit S.det) :
    (S⁻¹ * A).trace - (1 * (S⁻¹ * A * S⁻¹)).trace = ((S⁻¹ * A * S⁻¹) * (S - 1)).trace := by
  rw [Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, trace_sub, Matrix.mul_assoc (S⁻¹ * A), nonsing_inv_mul _ hS,
    Matrix.mul_one]

/-- `invDer P S'` is symmetric when `P⁻¹` and `S'` are. -/
lemma invDer_symm' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S' : Fin k → Fin k → E →L[ℝ] ℝ) (hP : (P⁻¹)ᵀ = P⁻¹) (hS : ∀ c d, S' c d = S' d c) (a b : Fin k) :
    invDer P S' a b = invDer P S' b a := by
  simp only [invDer]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [hS d c]
  congr 2
  have h1 : P⁻¹ a d = P⁻¹ d a := by
    conv_lhs => rw [← hP]
    rfl
  have h2 : P⁻¹ c b = P⁻¹ b c := by
    conv_lhs => rw [← hP]
    rfl
  rw [h1, h2, mul_comm]

set_option maxHeartbeats 1000000 in
/-- **`η ↦ (Nₙ(0,η), -𝒦ₙ(0,η))` is `C¹` within `H` with bounded directional derivatives** (`L²` form): the
whitening `R.WhitensCov C.Sig V` (`R.η₀ = C.η₀`), `0 ∈ 𝒰ₙ` eventually, `H` convex compact with nonempty interior and
`η₀ ∈ H`, (F1) on `𝒰ₙ × H`, (F5), `HW`, `RegEnv`, `BddOn`, (N) first order and the joint `C¹` of the symbols on
`𝒰ₙ × H`. -/
theorem etaC1_l2 {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (h𝒰0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n) (hHk : IsCompact H) (hHc : Convex ℝ H)
    (hHi : (interior H).Nonempty) (hC0 : C.η₀ ∈ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : R.SpecOn 𝒰 H c₁ C₁)
    {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d') (hw : R.HW w) (hreg : R.RegEnv w) (hbdd : R.BddOn 𝒰 H)
    (hN1 : R.HN1on w 𝒰 H) (hC1 : R.HC1on 𝒰 H) :
    ∃ (Nη' : ∀ n, N → Fin (m n) → Fin (m n) → N →L[ℝ] ℝ) (kη' : ℕ → N → N →L[ℝ] ℝ) (Cg Ck : ℝ),
      (∀ᶠ n in atTop, MatC1On H (fun η => C.chaosMat n 0 η) (Nη' n) (fun η => -C.klM n 0 η) (kη' n)) ∧
      ∀ᶠ n in atTop, ∀ η ∈ H, ∀ v : N,
        (dirMat (Nη' n η) v * dirMat (Nη' n η) v).trace ≤ Cg * ‖v‖ ^ 2 ∧ |kη' n η v| ≤ Ck * ‖v‖ := by
  classical
  have h0H : R.η₀ ∈ H := hη ▸ hC0
  have hU : UniqueDiffOn ℝ H := uniqueDiffOn_convex hHc hHi
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC1
  have hex : ∀ n, ∃ (Dj : (Fin q → ℝ) × N → X → ((Fin q → ℝ) × N) →L[ℝ] ℝ) (B : ℝ), N₀ ≤ n →
      (∀ x, ∀ w ∈ 𝒰 n ×ˢ H,
        HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x) (Dj w x) (𝒰 n ×ˢ H) w) ∧
      (∀ x, ContinuousOn (fun w => Dj w x) (𝒰 n ×ˢ H)) ∧
      (∀ w ∈ 𝒰 n ×ˢ H, AEStronglyMeasurable (Dj w) (R.ν n)) ∧
      ∀ x, ∀ w ∈ 𝒰 n ×ˢ H, ‖Dj w x‖ ≤ B := fun n => by
    by_cases h : N₀ ≤ n
    · obtain ⟨Dj, B, hD⟩ := hN₀ n h
      exact ⟨Dj, B, fun _ => hD⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose Dj Bd hDj using hex
  set g : N → (Fin q → ℝ) × N := fun η => (0, η) with hgdef
  set G : N →L[ℝ] (Fin q → ℝ) × N := (0 : N →L[ℝ] (Fin q → ℝ)).prod (ContinuousLinearMap.id ℝ N) with hGdef
  have hg : ∀ x, HasFDerivAt g G x := fun x => (hasFDerivAt_const (0 : Fin q → ℝ) x).prodMk (hasFDerivAt_id x)
  have hgc : Continuous g := continuous_const.prodMk continuous_id
  set Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => C.wh n C.η₀ * V n with hQdef
  have hQ : ∀ n, IsOrth (Q n) := fun n => (C.Ef_eq_cj_l2 hW hη n 0 C.η₀).1
  have hEf : ∀ n η, C.Ef n 0 η = cj (Q n) (R.Eη n 0 η) := fun n η => (C.Ef_eq_cj_l2 hW hη n 0 η).2
  have hSt : ∀ n η, C.St n 0 η = Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n (g η).1 (g η).2)) * (Q n)ᵀ :=
    fun n η => by
      rw [C.St_eq, hEf, show Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n (g η).1 (g η).2)) * (Q n)ᵀ =
        cj (Q n) (1 + R.Eη n 0 η) from rfl, cj_add, cj_one (hQ n)]
  set stD : ∀ n, N → Fin (m n) → Fin (m n) → N →L[ℝ] ℝ :=
    fun n η => sDer2 (Q n) fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj n (g η) x).comp G) i l with hstD
  set Np' : ∀ n, N → Fin (m n) → Fin (m n) → N →L[ℝ] ℝ :=
    fun n η => -invDer (C.St n 0 η) (stD n η) with hNp
  set kη' : ℕ → N → N →L[ℝ] ℝ := fun n η =>
    -((1 / 2 : ℝ) • (trDer (C.St n 0 η)⁻¹ (stD n η) - trDer 1 (Np' n η))) with hkη
  -- constants
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hHk.isBounded
  have hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ Db + ‖R.η₀‖ := fun η hη' =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη'])
  obtain ⟨Cd, hCd⟩ := R.trace_sq_sub_le hHc h0H hD h5 hw hreg hbdd hN1
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le h5 hw hreg
  obtain ⟨Cn, hCn⟩ := hN1
  set Cg : ℝ := c₁⁻¹ ^ 4 * (2 * (Cn ^ 2 * |Cw|)) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  set Ck : ℝ := (1 / 2) * (Real.sqrt Cg * Real.sqrt |Cd|) with hCk
  -- the derivative of `S` and the `C¹` structure, for large `n`
  have hS : ∀ᶠ n in atTop, ∀ η ∈ H, MatDerivWithin (fun η => C.St n 0 η) (stD n η) H η := by
    filter_upwards [h𝒰0, eventually_ge_atTop N₀, hbdd] with n h0 hn hbn η hη
    obtain ⟨hd, -, hm, hBd⟩ := hDj n hn
    have hmap : MapsTo g H (𝒰 n ×ˢ H) := fun x hx => ⟨h0, hx⟩
    rw [show (fun η => C.St n 0 η) = fun η =>
      Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n (g η).1 (g η).2)) * (Q n)ᵀ from funext (hSt n)]
    exact L2Rep.matDeriv_conj (Q n) hd hm hBd hbn hHc g G hg hmap hη
  have hSc : ∀ᶠ n in atTop, ∀ a b, ContinuousOn (fun η => stD n η a b) H := by
    filter_upwards [h𝒰0, eventually_ge_atTop N₀] with n h0 hn a b
    obtain ⟨-, hc, hm, hBd⟩ := hDj n hn
    exact L2Rep.contOn_sDer2 (Q n) hc hm hBd g hgc G (fun x hx => ⟨h0, hx⟩) a b
  have hu : ∀ n η, IsUnit (C.St n 0 η).det := fun n η => C.isUnit_det_St n 0 η
  have hSinv_symm : ∀ n η, ((C.St n 0 η)⁻¹)ᵀ = (C.St n 0 η)⁻¹ := fun n η => by
    rw [transpose_nonsing_inv, C.St_symm]
  have hN : ∀ᶠ n in atTop, ∀ η ∈ H, MatDerivWithin (fun η => C.chaosMat n 0 η) (Np' n η) H η := by
    filter_upwards [hS] with n hSn η hη a b
    have h := ((hSn η hη).inv (hu n η)) a b
    have e : (fun η => C.chaosMat n 0 η a b) =
        fun η => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) a b - (C.St n 0 η)⁻¹ a b :=
      funext fun η => by rw [chaosMat_eq_one_sub_inv]; rfl
    rw [e]
    exact (h.const_sub _).congr_fderiv (by simp [hNp])
  have hC1' : ∀ᶠ n in atTop, MatC1On H (fun η => C.chaosMat n 0 η) (Np' n) (fun η => -C.klM n 0 η) (kη' n) := by
    filter_upwards [hS, hSc, hN] with n hSn hScn hNn
    have hinvc : ∀ a b, ContinuousOn (fun η => (C.St n 0 η)⁻¹ a b) H :=
      fun a b => continuousOn_inv_entry hSn (fun η _ => hu n η) a b
    have hNc : ∀ a b, ContinuousOn (fun η => Np' n η a b) H := fun a b => by
      have := continuousOn_invDer hSn (fun η _ => hu n η) hScn a b
      simpa [hNp] using this.neg
    refine
      { deriv_mat := fun a b η hη => hNn η hη a b
        deriv_const := fun η hη => ?_
        cont_mat := hNc
        cont_const := ?_
        symm := fun η _ => ?_
        symm' := fun η _ a b => ?_ }
    · have hlog := (hSn η hη).hasFDerivWithinAt_logDet (C.det_St_pos n 0 η)
      have htr := (hNn η hη).hasFDerivWithinAt_trace 1
      have e : (fun η => -C.klM n 0 η) =
          fun η => -((1 / 2 : ℝ) • (Real.log (C.St n 0 η).det - (1 * C.chaosMat n 0 η).trace)) :=
        funext fun η => by simp [CovData.klM, C.St_eq, smul_eq_mul]
      rw [e]
      exact ((hlog.sub htr).const_smul (1 / 2 : ℝ)).neg
    · have h1 := continuousOn_trDer hinvc hScn
      have h2 := continuousOn_trDer (G := fun _ => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ))
        (fun a b => continuousOn_const) hNc
      exact ((h1.sub h2).const_smul (1 / 2 : ℝ)).neg
    · rw [chaosMat_eq_one_sub_inv, transpose_sub, transpose_one, hSinv_symm]
    · show -(invDer (C.St n 0 η) (stD n η)) a b = -(invDer (C.St n 0 η) (stD n η)) b a
      exact congrArg Neg.neg (invDer_symm' _ _ (hSinv_symm n η)
        (fun c d => sDer2_symm (Q n) (fun i l => l2MatDer_symm _ i l) c d) a b)
  refine ⟨Np', kη', Cg, Ck, hC1', ?_⟩
  filter_upwards [hF1, h𝒰0, eventually_ge_atTop N₀, hbdd, hCw, hCn, hCd, hC1'] with n hF1n h0 hn hbn hCwn hCnn
    hCdn hC1n η hη v
  obtain ⟨hd, hc, hm, hBd⟩ := hDj n hn
  have hmap : MapsTo g H (𝒰 n ×ˢ H) := fun x hx => ⟨h0, hx⟩
  have hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)).eigenvalues i :=
    fun i => (hF1n 0 h0 η hη i).1
  have hw0 : ∀ x, 0 ≤ w (R.ρ n x) := fun x => (hw.1 _).1
  have hw1 : ∀ x, w (R.ρ n x) ≤ 1 := fun x => (hw.1 _).2
  have hmz := hm (g η) (hmap hη)
  set A := l2Mat (R.ν n) (R.φ n) (fun x => Dj n (g η) x (G v)) with hAdef
  have hAb : BddSymb (R.ν n) (fun x => Dj n (g η) x (G v)) (Bd n * ‖G v‖) :=
    ⟨hmz.apply_continuousLinearMap _, ae_of_all _ fun x => by
      rw [← Real.norm_eq_abs]
      exact ((Dj n (g η) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hBd x _ (hmap hη)) (norm_nonneg _))⟩
  have hdir : dirMat (Np' n η) v = (C.St n 0 η)⁻¹ * cj (Q n) A * (C.St n 0 η)⁻¹ := by
    have e : Matrix.of (fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj n (g η) x).comp G) i l v) = A := by
      ext i l
      rw [of_apply, l2MatDer_apply (R.ortho n) (L2Rep.aesm_comp_clm hmz G) (L2Rep.bddSymb_const _ (Bd n * ‖G‖))
        (ae_of_all _ fun x => (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hBd x _ (hmap hη)) (norm_nonneg _)))]
      rfl
    rw [hNp]
    simp only
    rw [dirMat_neg, dirMat_invDer, neg_neg, hstD]
    simp only
    rw [dirMat_sDer2, e]; rfl
  -- the pointwise bound `|∂_v r| ≤ C_N w(ρ) ‖v‖`, by uniqueness of the derivative within `H`
  have hpt : ∀ x, |Dj n (g η) x (G v)| ≤ ‖v‖ * |Cn| * w (R.ρ n x) := fun x => by
    obtain ⟨Lf, hLf⟩ := hCnn 0 h0 x
    have h1 : HasFDerivWithinAt (fun e => R.r n 0 e x) ((Dj n (g η) x).comp G) H η :=
      HasFDerivWithinAt.comp (g := fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x) (f := g) η
        (hd x (g η) (hmap hη)) (hg η).hasFDerivWithinAt hmap
    have he := (hU η hη).eq h1 (hLf η hη).1
    have e : Dj n (g η) x (G v) = Lf η v := by rw [← he]; rfl
    rw [e, ← Real.norm_eq_abs]
    refine ((Lf η).le_opNorm v).trans ?_
    calc ‖Lf η‖ * ‖v‖ ≤ |Cn| * w (R.ρ n x) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((hLf η hη).2.trans
            (mul_le_mul_of_nonneg_right (le_abs_self Cn) (hw0 x))) (norm_nonneg _)
      _ = _ := by ring
  have hwb : BddSymb (R.ν n) (fun x => (‖v‖ * |Cn|) * w (R.ρ n x)) (‖v‖ * |Cn|) :=
    ⟨(hreg.2.1 n).const_mul _, ae_of_all _ fun x => by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hw0 x)]
      exact mul_le_of_le_one_right (by positivity) (hw1 x)⟩
  have h3 := R.int_sq_le_of_abs_le hwb (L2Rep.bddSymb_const (R.ν n) 0) (fun x => by simpa using hpt x)
  rw [R.int_const_mul_sq n (‖v‖ * |Cn|) (fun x => w (R.ρ n x))] at h3
  have h0int : ∫ x, (fun _ : X => (0 : ℝ)) x ^ 2 * chrW (R.φ n) x ∂R.ν n = 0 := by simp
  rw [h0int, mul_zero, add_zero] at h3
  have h1 := trace_sandwich_sq_le_gen (hQ n) (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η))
    (l2Mat_transpose _ _) hc₁ hsp (hSt n η) (A := A)
  have h2 := R.hs2_l2Mat_le hAb
  have htr : (dirMat (Np' n η) v * dirMat (Np' n η) v).trace ≤ Cg * ‖v‖ ^ 2 := by
    rw [hdir]
    calc _ ≤ c₁⁻¹ ^ 4 * hs2 A := h1
      _ ≤ c₁⁻¹ ^ 4 * (2 * ((‖v‖ * |Cn|) ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ ≤ c₁⁻¹ ^ 4 * (2 * ((‖v‖ * |Cn|) ^ 2 * |Cw|)) := by
          gcongr; exact hCwn.trans (le_abs_self _)
      _ = Cg * ‖v‖ ^ 2 := by rw [hCg, mul_pow, sq_abs]; ring
  refine ⟨htr, ?_⟩
  -- `∂_v𝒦 = ½ tr(∂_vN · E)`
  set dN := dirMat (Np' n η) v with hdN
  have hdN' : dN = (C.St n 0 η)⁻¹ * dirMat (stD n η) v * (C.St n 0 η)⁻¹ := by
    rw [hdN, hNp]; simp only; rw [dirMat_neg, dirMat_invDer, neg_neg]
  have hk : kη' n η v = -((1 / 2) * (dN * C.Ef n 0 η).trace) := by
    have e1 : C.Ef n 0 η = C.St n 0 η - 1 := by rw [C.St_eq]; abel
    show -((1 / 2 : ℝ) * (trDer (C.St n 0 η)⁻¹ (stD n η) v - trDer 1 (Np' n η) v)) = _
    rw [trDer_apply, trDer_apply, ← hdN, hdN', trace_inv_mul_sub_sandwich _ _ (hu n η), e1]
  have hdNs : dN.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hC1n.dirMat_symm hη v
  have hEs : (C.Ef n 0 η).IsHermitian := by
    have e1 : C.Ef n 0 η = C.St n 0 η - 1 := by rw [C.St_eq]; abel
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, e1, transpose_sub, transpose_one, C.St_symm]
  have hE0 : R.Eη n 0 R.η₀ = 0 := by
    ext i l; simp [L2Rep.Eη, l2Mat, R.r_zero]
  have hEtr : (C.Ef n 0 η * C.Ef n 0 η).trace ≤ |Cd| := by
    rw [hEf, trace_mul_self_cj (hQ n)]
    have := hCdn 0 h0 η hη
    rw [hE0, sub_zero] at this
    exact this.trans (le_abs_self _)
  have hcs := AsymptoticStats.abs_trace_mul_le hdNs hEs
  rw [hk, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsq1 : √(dN * dN).trace ≤ √Cg * ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hCg0]
    exact Real.sqrt_le_sqrt htr
  have hsq2 : √(C.Ef n 0 η * C.Ef n 0 η).trace ≤ √|Cd| := Real.sqrt_le_sqrt hEtr
  calc 1 / 2 * |(dN * C.Ef n 0 η).trace| ≤ 1 / 2 * (√(dN * dN).trace * √(C.Ef n 0 η * C.Ef n 0 η).trace) :=
        by gcongr
    _ ≤ 1 / 2 * ((√Cg * ‖v‖) * √|Cd|) := by gcongr
    _ = Ck * ‖v‖ := by rw [hCk]; ring

section P3

open GaussianLean.Skeleton

variable {q r : ℕ} {X : Type*} [MeasurableSpace X] {M : P3Model q r} {nobs : ℕ → ℝ}
  {C : CovData M.N q (P3Vec r)} {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`η ↦ Lₙ(0,η)` is `C¹` within `H` with bounded derivatives, Part 3 form**: for every admissible
`(𝒰ₙ, Uₙ, H, H₁)` with `int H ≠ ∅`, the chaos matrix `Nₙ(0,·)` and `-𝒦ₙ(0,·)` are `C¹` within `H` (eventually),
with `tr (∂_vN)² ≤ C_g‖v‖²` and `|∂_v𝒦| ≤ C_k‖v‖` on `H`. -/
def P3EtaC1 (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 → (interior H).Nonempty →
    ∃ (Nη' : ∀ n, P3Vec r → Fin (M.N n) → Fin (M.N n) → P3Vec r →L[ℝ] ℝ) (kη' : ℕ → P3Vec r → P3Vec r →L[ℝ] ℝ)
      (Cg Ck : ℝ),
      (∀ᶠ n in atTop, MatC1On H (fun η => C.chaosMat n 0 η) (Nη' n) (fun η => -C.klM n 0 η) (kη' n)) ∧
      ∀ᶠ n in atTop, ∀ η ∈ H, ∀ v : P3Vec r,
        (dirMat (Nη' n η) v * dirMat (Nη' n η) v).trace ≤ Cg * ‖v‖ ^ 2 ∧ |kη' n η v| ≤ Ck * ‖v‖

/-- **`P3EtaC1` from the `L²` links** (the analysis is `etaC1_l2`). -/
theorem p3EtaC1_of_l2 (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R) (hR : P3RegMatchesL2 M R) :
    P3EtaC1 M nobs C := by
  intro calU U H H1 hAll hHi
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, -, h4, h5, hE, hN, -, -⟩ := hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, -, -⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hη₀ : C.η₀ ∈ H := hM.η₀_M ▸ hP.η0_mem
  exact etaC1_l2 hM.whitens hM.η₀_eq ((ball_toLp_preimage hP.calU_ball 1).mono fun n hn =>
      hn (Metric.mem_closedBall_self zero_le_one)) hP.H_compact hP.H_convex hHi hη₀ hc₁ hspec h5' hw hreg hbdd
    hN1 hC1

/-- **Asymptotic equicontinuity in probability of `η ↦ Lₙ(0,η)` on `H`** (the part of (d3) used by
`thm:lk-field`(iv)), from `P3EtaC1`, for a Gaussian model with pathwise likelihood: `Lₙ(0,η) = ½(xᵀNₙ(0,η)x -
tr Nₙ(0,η)) - 𝒦ₙ(0,η)` (`x = Σ₀^{-1/2}y ~ N(0,I)`) is `C¹` within `H` with derivative `½(xᵀ∂N x - tr ∂N) - ∂𝒦`, whose
`s`-th moments (`s = r + 2 > dim H`) are bounded on `H` uniformly in large `n`; Morrey's inequality and Markov's
inequality (`AsymptoticStats.asymEquicontInProb_whitenedQuad`) conclude. -/
theorem p3_asymEquicont_L_of_etaC1 (hC : P3CovLik M C) (hpath : P3LikPath M C) (hη : P3EtaC1 M nobs C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hHi : (interior H).Nonempty) :
    AsymptoticStats.AsymEquicontInProb (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n η ω => M.L n 0 η ω) H := by
  obtain ⟨Nη', kη', Cg, Ck, hC1, hbd⟩ := hη calU U H H1 hAll hHi
  set s : ℝ := (r : ℝ) + 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set bE := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis with hbE
  have hb1 : ∀ i, ‖bE i‖ = 1 := fun i => by simp [hbE]
  set Cm : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * |Cg|)) ^ s + ENNReal.ofReal |Ck| ^ s with hCm
  have hCm : Cm ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top⟩
  have hbd' : ∀ᶠ n in atTop, ∀ η ∈ H, ∀ i,
      AsymptoticStats.chaosMom s (dirMat (Nη' n η) (bE i)) (kη' n η (bE i)) ≤ Cm := by
    filter_upwards [hbd] with n hn η hη i
    obtain ⟨h1, h2⟩ := hn η hη (bE i)
    rw [hb1, one_pow, mul_one] at h1
    rw [hb1, mul_one] at h2
    refine add_le_add (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)) hs0)
      (ENNReal.rpow_le_rpow ?_ hs0)
    · nlinarith [le_abs_self Cg]
    · rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (h2.trans (le_abs_self _))
  have key := AsymptoticStats.asymEquicontInProb_whitenedQuad (P := fun _ => M.QM M.η0) (k := M.N)
    (y := fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n))
    (Sg := fun n => C.Sig n 0 C.η₀) (B := fun n => C.wh n C.η₀) hC.map_data
    (fun n => (C.Sig_pd n 0 C.η₀).posSemidef) (fun n => C.wh_whiten n C.η₀) volume bE hAll.1.H_convex
    hAll.1.H_compact hHi hC1 (s := s) (by rw [hs]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    (by rw [hs, finrank_euclideanSpace_fin]; linarith) hCm hbd'
  refine key.congr_ae fun n => ?_
  filter_upwards [hpath n] with ω hω η _
  rw [hω, C.logLik_eq_chaos_sub_kl]
  simp only [WithLp.ofLp_zero, sub_eq_add_neg]

end P3

end MLEJets.Bridge
