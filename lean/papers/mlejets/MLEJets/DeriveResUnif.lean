import MLEJets.DeriveResPoint
import MLEJets.DeriveSupReg
import MLEJets.DeriveSupInfo

/-!
# `LkResUnif` from the paper's hypotheses

The named uniform residual estimate `LkResUnif` (`MLEJets.DeriveSupReg`) is derived from the paper's hypotheses in
finite form (`PaperHyp0`, `RepMatches`, `AllMatches`), in the affine parametrization of `H`
(`MLEJets.AffineParam`):

* `res_of_der`: the residual itself is uniformly small once its derivatives are (mean value inequality along
  `t ↦ (tu, p)` from `u = 0`, where the residual vanishes; Hilbert–Schmidt form through `h(x) = tr(M(w) M(x))`);
* identification of the derivatives along the standard basis by uniqueness of derivatives within the convex sets
  `[-T',T']^q` and `H'` (nonempty interior): `dirMat S' (eₐ,0) = V Φᵀdiag(∂ₐr_{u,η})Φ Vᵀ`,
  `dirMat S' (0,f) = V Φᵀdiag(∂_η r_{u,η}(Lf))Φ Vᵀ` (and the same at `u = 0` for `S0'`);
* the whitened formulas of the derivatives of the residual (`white_dirMat`, `white_resConstDer`);
* the matrix core (`MLEJets.DeriveResCore`) and the symbol estimates (`MLEJets.DeriveResSymb`,
  `MLEJets.DeriveResPoint`) along sequences, and uniformity on `K_T` from sequences (`unif_of_seq`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveRes

open MeasureTheory Filter Topology Matrix Set MLEJets.Bridge GaussianLean.Skeleton.LK MLEJets.DeriveSup
open MLEJets.HSAnalysis AsymptoticStats GaussianLean
open AsymptoticStats (dirMat MatC1On basisConst)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ}

/-! ### The residual vanishes at `u = 0` -/

lemma resMat_zero {P : Type*} (C : CovData m q P) (n : ℕ) (η : P) : C.resMat n 0 η = 0 := by
  simp [CovData.resMat, CovData.resA]

lemma resConst_zero {P : Type*} (C : CovData m q P) (n : ℕ) (η : P) : C.resConst n 0 η = 0 := by
  simp [CovData.resConst, quad]

/-- `0 ∈ [-T,T]^q` as soon as the cube is nonempty. -/
lemma zero_mem_cube {T : ℝ} {u : Fin q → ℝ} (hu : u ∈ Set.univ.pi fun _ : Fin q => Icc (-T) T) :
    (0 : Fin q → ℝ) ∈ Set.univ.pi fun _ : Fin q => Icc (-T) T := fun i _ => by
  have := hu i (mem_univ i); exact ⟨by simp; linarith [this.1, this.2], by simp; linarith [this.1, this.2]⟩

section ResOfDer

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The residual from its derivatives** (mean value inequality from `u = 0`): if the residual is `C¹` on every
`K_T` and its directional derivatives along a basis are uniformly small on every `K_T`, so are `tr(resMat²)` and
`|resConst|`. -/
theorem res_of_der (C : CovData m q P) {ι : Type*} [Fintype ι] (bE : Module.Basis ι ℝ ((Fin q → ℝ) × P))
    {Hc : Set P} (hHc : Convex ℝ Hc)
    {M' : ∀ n, (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ}
    {c' : ℕ → (Fin q → ℝ) × P → ((Fin q → ℝ) × P) →L[ℝ] ℝ}
    (hreg : ∀ T : ℝ, ∀ᶠ n in atTop, MatC1On (kT T Hc) (fun w => C.resMat n w.1 w.2) (M' n)
      (fun w => C.resConst n w.1 w.2) (c' n))
    (hder : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ kT T Hc, ∀ i,
      (dirMat (M' n w) (bE i) * dirMat (M' n w) (bE i)).trace ≤ ε ∧ |c' n w (bE i)| ≤ ε) :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ kT T Hc,
      (C.resMat n w.1 w.2 * C.resMat n w.1 w.2).trace ≤ ε ∧ |C.resConst n w.1 w.2| ≤ ε := by
  intro T ε hε
  set T₁ := max T 0
  set Cb := basisConst bE
  have hCb : 0 ≤ Cb := AsymptoticStats.basisConst_nonneg bE
  set K₀ := Cb * (Fintype.card ι : ℝ) * T₁
  have hK₀ : 0 ≤ K₀ := by positivity
  set δ := ε / (K₀ ^ 2 + K₀ + 1)
  have hδ : 0 < δ := by positivity
  have hconv : Convex ℝ (kT (q := q) T Hc) := (convex_pi fun _ _ => convex_Icc _ _).prod hHc
  filter_upwards [hreg T, hder T δ hδ] with n hn hdn w hw
  have hw0 : ((0 : Fin q → ℝ), w.2) ∈ kT T Hc := ⟨zero_mem_cube hw.1, hw.2⟩
  have hdist : ‖w - ((0 : Fin q → ℝ), w.2)‖ ≤ T₁ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self, norm_zero]
    refine max_le ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_) (le_max_right _ _)
    have := hw.1 i (mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [this.1, le_max_left T 0], this.2.trans (le_max_left _ _)⟩
  -- operator-norm bound of a linear form through the basis
  have hbd : ∀ (D : ((Fin q → ℝ) × P) →L[ℝ] ℝ) (b : ℝ), (∀ i, |D (bE i)| ≤ b) →
      ‖D‖ ≤ Cb * (Fintype.card ι * b) := fun D b hb => by
    refine (AsymptoticStats.norm_le_basisConst_mul_sum bE D).trans (mul_le_mul_of_nonneg_left ?_ hCb)
    calc ∑ i, |D (bE i)| ≤ ∑ _i : ι, b := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp
  constructor
  · -- the matrix part, through `h(x) = tr(G M(x))`, `G = M(w)`
    set G := C.resMat n w.1 w.2
    have hGs : Gᵀ = G := hn.symm w hw
    have hh : ∀ x ∈ kT T Hc, HasFDerivWithinAt (fun x : (Fin q → ℝ) × P => (G * C.resMat n x.1 x.2).trace)
        (trDer G (M' n x)) (kT T Hc) x := fun x hx =>
      MatDerivWithin.hasFDerivWithinAt_trace (fun a b => hn.deriv_mat a b x hx) G
    have hb : ∀ x ∈ kT T Hc, ‖trDer G (M' n x)‖ ≤ Cb * (Fintype.card ι * (Real.sqrt (hs2 G) * Real.sqrt δ)) :=
      fun x hx => hbd _ _ fun i => by
        rw [trDer_apply]
        refine (abs_trace_mul_le_hs2' _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
          (Real.sqrt_nonneg _))
        rw [hs2_of_symm (hn.dirMat_symm hx (bE i))]; exact (hdn x hx i).1
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hh hb hw0 hw
    simp only [resMat_zero, Matrix.mul_zero, trace_zero, sub_zero, Real.norm_eq_abs] at hmvt
    rw [← hs2_of_symm hGs] at hmvt ⊢
    have hG0 := hs2_nonneg G
    have h1 : hs2 G ≤ K₀ * Real.sqrt δ * Real.sqrt (hs2 G) := by
      refine (le_abs_self _).trans (hmvt.trans ?_)
      calc Cb * (Fintype.card ι * (Real.sqrt (hs2 G) * Real.sqrt δ)) * ‖w - ((0 : Fin q → ℝ), w.2)‖
          ≤ Cb * (Fintype.card ι * (Real.sqrt (hs2 G) * Real.sqrt δ)) * T₁ :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = _ := by simp only [K₀]; ring
    have h2 : Real.sqrt (hs2 G) ≤ K₀ * Real.sqrt δ := by
      rcases (Real.sqrt_nonneg (hs2 G)).eq_or_lt with h | h
      · rw [← h]; positivity
      · have := Real.sq_sqrt hG0
        nlinarith
    calc hs2 G = Real.sqrt (hs2 G) ^ 2 := (Real.sq_sqrt hG0).symm
      _ ≤ (K₀ * Real.sqrt δ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      _ = K₀ ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
      _ ≤ ε := by
          have : K₀ ^ 2 * δ ≤ (K₀ ^ 2 + K₀ + 1) * δ := by gcongr; linarith
          calc K₀ ^ 2 * δ ≤ (K₀ ^ 2 + K₀ + 1) * δ := this
            _ = ε := by simp only [δ]; field_simp
  · have hb : ∀ x ∈ kT T Hc, ‖c' n x‖ ≤ Cb * (Fintype.card ι * δ) := fun x hx =>
      hbd _ _ fun i => (hdn x hx i).2
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x hx => hn.deriv_const x hx) hb hw0 hw
    simp only [resConst_zero, sub_zero, Real.norm_eq_abs] at hmvt
    refine hmvt.trans ?_
    calc Cb * (Fintype.card ι * δ) * ‖w - ((0 : Fin q → ℝ), w.2)‖ ≤ Cb * (Fintype.card ι * δ) * T₁ :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = K₀ * δ := by simp only [K₀]; ring
      _ ≤ (K₀ ^ 2 + K₀ + 1) * δ := by gcongr; nlinarith
      _ = ε := by simp only [δ]; field_simp

end ResOfDer

/-! ### Whitened form of the derivatives of the residual -/

section White

variable {k : ℕ}

/-- `Vᵀ (VMVᵀ)⁻¹ V = M⁻¹`. -/
lemma white_inv {V : Matrix (Fin k) (Fin k) ℝ} (hV : IsUnit V.det) (M : Matrix (Fin k) (Fin k) ℝ) :
    Vᵀ * (V * M * Vᵀ)⁻¹ * V = M⁻¹ := by
  have hVt : IsUnit Vᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hVt, nonsing_inv_mul _ hV,
    Matrix.mul_one]

/-- `Vᵀ (VMVᵀ)⁻¹ (VM'Vᵀ) (VMVᵀ)⁻¹ V = M⁻¹M'M⁻¹`. -/
lemma white_sandwich {V : Matrix (Fin k) (Fin k) ℝ} (hV : IsUnit V.det) (M M' : Matrix (Fin k) (Fin k) ℝ) :
    Vᵀ * ((V * M * Vᵀ)⁻¹ * (V * M' * Vᵀ) * (V * M * Vᵀ)⁻¹) * V = M⁻¹ * M' * M⁻¹ := by
  have hVt : IsUnit Vᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hVt,
    Matrix.nonsing_inv_mul_cancel_left _ _ hV, nonsing_inv_mul _ hV, Matrix.mul_one]

end White

section WhiteCov

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (C : CovData m q P) (n : ℕ)
  {V : Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- `Σ₀^{1/2} Y Σ₀^{1/2} = Q (VᵀYV) Qᵀ` with `Q = Σ₀^{-1/2}V` orthogonal (`VVᵀ = Σ₀`). -/
lemma rt_sandwich_eq (hV : IsUnit V.det) (hVV : V * Vᵀ = C.Sig n 0 C.η₀) (Y : Matrix (Fin (m n)) (Fin (m n)) ℝ) :
    Res.Rt C n * Y * Res.Rt C n = cj (C.wh n C.η₀ * V) (Vᵀ * Y * V) := by
  have hpd := C.Sig_pd n 0 C.η₀
  have hR := isUnit_det_sqrt hpd
  have h1 : C.wh n C.η₀ * C.Sig n 0 C.η₀ = Res.Rt C n := by
    calc C.wh n C.η₀ * C.Sig n 0 C.η₀ = (Res.Rt C n)⁻¹ * (Res.Rt C n * Res.Rt C n) := by
          rw [cfcSqrt_mul_cfcSqrt hpd]; rfl
      _ = Res.Rt C n := Matrix.nonsing_inv_mul_cancel_left _ _ hR
  have h2 : C.Sig n 0 C.η₀ * (C.wh n C.η₀)ᵀ = Res.Rt C n := by
    rw [CovData.wh, transpose_invSqrt]
    calc C.Sig n 0 C.η₀ * invSqrt (C.Sig n 0 C.η₀) = (Res.Rt C n * Res.Rt C n) * (Res.Rt C n)⁻¹ := by
          rw [cfcSqrt_mul_cfcSqrt hpd]; rfl
      _ = Res.Rt C n := Matrix.mul_nonsing_inv_cancel_right _ _ hR
  rw [cj, Matrix.transpose_mul]
  have e : C.wh n C.η₀ * V * (Vᵀ * Y * V) * (Vᵀ * (C.wh n C.η₀)ᵀ) =
      (C.wh n C.η₀ * (V * Vᵀ)) * Y * ((V * Vᵀ) * (C.wh n C.η₀)ᵀ) := by simp only [Matrix.mul_assoc]
  rw [e, hVV, h1, h2]

variable {w : (Fin q → ℝ) × P} {E E0 Ed Ed0 : Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {D : Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Whitened derivative of the residual matrix**: `tr((∂ᵥresMat)²) = tr(X²)`,
`X = S Ed S - S₀ Ed₀ S₀ - ∑ₐ vₐDₐ` (`S = (I+E)⁻¹`, `S₀ = (I+E₀)⁻¹`). -/
theorem white_dirMat (hV : IsUnit V.det) (hVV : V * Vᵀ = C.Sig n 0 C.η₀)
    (hu : C.Sig n w.1 w.2 = V * (1 + E) * Vᵀ) (h0 : C.Sig n 0 w.2 = V * (1 + E0) * Vᵀ)
    (hD : ∀ a, C.dSig n C.η₀ a = V * D a * Vᵀ)
    (S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ) (v : (Fin q → ℝ) × P)
    (hSd : dirMat S' v = V * Ed * Vᵀ) (hSd0 : dirMat S0' v = V * Ed0 * Vᵀ) :
    (dirMat (Res.resMatDer C n S' S0' w) v * dirMat (Res.resMatDer C n S' S0' w) v).trace =
      (((1 + E)⁻¹ * Ed * (1 + E)⁻¹ - (1 + E0)⁻¹ * Ed0 * (1 + E0)⁻¹ - ∑ a, v.1 a • D a) *
        ((1 + E)⁻¹ * Ed * (1 + E)⁻¹ - (1 + E0)⁻¹ * Ed0 * (1 + E0)⁻¹ - ∑ a, v.1 a • D a)).trace := by
  have hQ : IsOrth (C.wh n C.η₀ * V) := isOrth_whiten (C.wh_whiten n C.η₀) hVV
  have hG : ∀ a, Vᵀ * Res.G C n a * V = D a := fun a => by
    have := white_sandwich hV 1 (D a)
    simp only [Matrix.mul_one, inv_one, Matrix.one_mul] at this
    rw [Res.G, hD a, ← hVV]; exact this
  rw [Res.dirMat_resMatDer, rt_sandwich_eq C n hV hVV, cj_mul hQ, trace_cj hQ]
  have e : Vᵀ * (-((C.Sig n 0 w.2)⁻¹ * dirMat S0' v * (C.Sig n 0 w.2)⁻¹) +
      (C.Sig n w.1 w.2)⁻¹ * dirMat S' v * (C.Sig n w.1 w.2)⁻¹ - ∑ a, v.1 a • Res.G C n a) * V =
      (1 + E)⁻¹ * Ed * (1 + E)⁻¹ - (1 + E0)⁻¹ * Ed0 * (1 + E0)⁻¹ - ∑ a, v.1 a • D a := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
      hu, h0, hSd, hSd0, white_sandwich hV, white_sandwich hV, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hG]
    abel
  rw [e]

/-- **Whitened derivative of the residual constant**:
`∂ᵥresConst = ½(tr(SĖS) - tr(S₀Ė₀S₀)) - ½(tr(SĖ) - tr(S₀Ė₀)) + ½ ∂ᵥ(uᵀΓₙu)`. -/
theorem white_resConstDer (hV : IsUnit V.det) (hVV : V * Vᵀ = C.Sig n 0 C.η₀)
    (hu : C.Sig n w.1 w.2 = V * (1 + E) * Vᵀ) (h0 : C.Sig n 0 w.2 = V * (1 + E0) * Vᵀ)
    (S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ) (v : (Fin q → ℝ) × P)
    (hSd : dirMat S' v = V * Ed * Vᵀ) (hSd0 : dirMat S0' v = V * Ed0 * Vᵀ) :
    Res.resConstDer C n S' S0' w v =
      (1 / 2) * (((1 + E)⁻¹ * Ed * (1 + E)⁻¹).trace - ((1 + E0)⁻¹ * Ed0 * (1 + E0)⁻¹).trace) -
        (1 / 2) * (((1 + E)⁻¹ * Ed).trace - ((1 + E0)⁻¹ * Ed0).trace) +
        (1 / 2) * quadDerW (C.info n C.η₀) w v := by
  have t1 : trDer (C.Sig n 0 C.η₀) (invDer (C.Sig n 0 w.2) S0' - invDer (C.Sig n w.1 w.2) S') v =
      ((1 + E)⁻¹ * Ed * (1 + E)⁻¹).trace - ((1 + E0)⁻¹ * Ed0 * (1 + E0)⁻¹).trace := by
    rw [trDer_apply, dirMat_sub, dirMat_invDer, dirMat_invDer, ← hVV]
    have e : ∀ Z : Matrix (Fin (m n)) (Fin (m n)) ℝ, (V * Vᵀ * Z).trace = (Vᵀ * Z * V).trace := fun Z => by
      rw [Matrix.mul_assoc, trace_mul_comm]
    rw [e]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]
    rw [hu, h0, hSd, hSd0, white_sandwich hV, white_sandwich hV, trace_sub, trace_neg, trace_neg]
    ring
  have t2 : ∀ (S : Matrix (Fin (m n)) (Fin (m n)) ℝ) (F Fd : Matrix (Fin (m n)) (Fin (m n)) ℝ)
      (A : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ), S = V * (1 + F) * Vᵀ →
      dirMat A v = V * Fd * Vᵀ → trDer S⁻¹ A v = ((1 + F)⁻¹ * Fd).trace := by
    intro S F Fd A hS hA
    rw [trDer_apply, hA, hS, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      white_inv hV]
  simp only [Res.resConstDer, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  rw [t1, t2 _ E Ed S' hu hSd, t2 _ E0 Ed0 S0' h0 hSd0]

/-- **The information in whitened form**: `Γₙ(η₀)ₐᵦ = ½tr(DₐDᵦ)`. -/
lemma white_info (hV : IsUnit V.det) (hVV : V * Vᵀ = C.Sig n 0 C.η₀) (hD : ∀ a, C.dSig n C.η₀ a = V * D a * Vᵀ)
    (a b : Fin q) : C.info n C.η₀ a b = (D a * D b).trace / 2 := by
  have hG := white_sandwich hV 1 (D a)
  simp only [Matrix.mul_one, inv_one, Matrix.one_mul] at hG
  simp only [CovData.info, Matrix.of_apply]
  congr 1
  rw [hD b, hD a, ← hVV]
  have e1 : (V * Vᵀ)⁻¹ * (V * D a * Vᵀ) * (V * Vᵀ)⁻¹ * (V * D b * Vᵀ) =
      ((V * Vᵀ)⁻¹ * (V * D a * Vᵀ) * (V * Vᵀ)⁻¹ * V) * (D b * Vᵀ) := by simp only [Matrix.mul_assoc]
  have e2 : (D b * Vᵀ) * ((V * Vᵀ)⁻¹ * (V * D a * Vᵀ) * (V * Vᵀ)⁻¹ * V) =
      D b * (Vᵀ * ((V * Vᵀ)⁻¹ * (V * D a * Vᵀ) * (V * Vᵀ)⁻¹) * V) := by simp only [Matrix.mul_assoc]
  rw [e1, trace_mul_comm, e2, hG, trace_mul_comm]

end WhiteCov

/-- `∂_{(eₐ,0)}(uᵀΓu) = ∑ᵢ uᵢΓᵢₐ + ∑ⱼ Γₐⱼuⱼ`. -/
lemma quadDerW_inl {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (Γ : Matrix (Fin q) (Fin q) ℝ)
    (w : (Fin q → ℝ) × P) (a : Fin q) :
    quadDerW Γ w ((Pi.single a 1 : Fin q → ℝ), (0 : P)) = ∑ i, w.1 i * Γ i a + ∑ j, Γ a j * w.1 j := by
  simp only [quadDerW, _root_.sum_apply, _root_.add_apply, _root_.smul_apply, uCoord_apply, smul_eq_mul]
  simp [Pi.single_apply, Finset.sum_add_distrib, mul_comm]

/-- `∂_{(0,f)}(uᵀΓu) = 0`. -/
lemma quadDerW_inr {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (Γ : Matrix (Fin q) (Fin q) ℝ)
    (w : (Fin q → ℝ) × P) (f : P) : quadDerW Γ w ((0 : Fin q → ℝ), f) = 0 := by
  simp [quadDerW]

/-! ### Identification of the derivatives (uniqueness within convex sets with nonempty interior) -/

section Ident

variable {k K : ℕ}

/-- Entries of `V Φᵀdiag(g)Φ Vᵀ`. -/
lemma conj_symMat_apply (V : Matrix (Fin k) (Fin k) ℝ) (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ)
    (a b : Fin k) : (V * symMat Φ g * Vᵀ) a b = ∑ j, ((V * Φᵀ) a j * (V * Φᵀ) b j) * g j := by
  have e : V * symMat Φ g * Vᵀ = (V * Φᵀ) * diagonal g * (V * Φᵀ)ᵀ := by
    simp only [symMat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [e]
  generalize V * Φᵀ = A
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `V⁻¹XV⁻ᵀ = Y` ⇒ `X = VYVᵀ`. -/
lemma eq_conj_of_inv {V X Y : Matrix (Fin k) (Fin k) ℝ} (hV : IsUnit V.det) (h : V⁻¹ * X * (V⁻¹)ᵀ = Y) :
    X = V * Y * Vᵀ := by
  rw [← h]; simpa using (conj_cancel (B := 1) hV X).symm

/-- A matrix of linear forms determined by its values: `dirMat A v = V Φᵀdiag(g)Φ Vᵀ` from the entries. -/
lemma dirMat_eq_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) (V : Matrix (Fin k) (Fin k) ℝ) (Φ : Matrix (Fin K) (Fin k) ℝ)
    (g : Fin K → ℝ) (h : ∀ a b, A a b v = ∑ j, ((V * Φᵀ) a j * (V * Φᵀ) b j) * g j) :
    dirMat A v = V * symMat Φ g * Vᵀ := by
  ext a b; rw [conj_symMat_apply]; exact h a b

end Ident

section IdentCov

variable {N P : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The cube `[-T,T]^q`. -/
abbrev cube (q : ℕ) (T : ℝ) : Set (Fin q → ℝ) := Set.univ.pi fun _ : Fin q => Icc (-T) T

/-- **`u`-derivative of the covariance, identified**: if `A` is a derivative of `x ↦ Σₙ(x.1, ψ x.2)` within
`K_{T'} = [-T',T']^q × H'` at `w` (unique along the cube at `w.1`), then
`dirMat A (eₐ, 0) = V Φᵀdiag(∂ₐr_{u,ψ p})Φ Vᵀ`. -/
lemma ident_u (hW : F.WhitensCov C.Sig V) (L : P →L[ℝ] N) (c : N) {n : ℕ} {T' : ℝ} {H' : Set P}
    {w : (Fin q → ℝ) × P} (hw : w ∈ kT T' H') (huniq : UniqueDiffWithinAt ℝ (cube q T') w.1)
    (A : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ)
    (hA : MatDerivWithin (fun x : (Fin q → ℝ) × P => C.Sig n x.1 (L x.2 + c)) A (kT T' H') w)
    (hE : F.Ept n w.1 (L w.2 + c)) (a : Fin q) :
    dirMat A ((Pi.single a 1 : Fin q → ℝ), (0 : P)) =
      V n * symMat (F.Φ n) (F.dr n a w.1 (L w.2 + c)) * (V n)ᵀ := by
  refine dirMat_eq_conj _ _ _ _ _ fun a' b' => ?_
  have hm : MapsTo (fun u' : Fin q → ℝ => (u', w.2)) (cube q T') (kT T' H') := fun u' hu' => ⟨hu', hw.2⟩
  have h1 := (hA a' b').comp w.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm
  have hf : (fun u' : Fin q → ℝ => C.Sig n u' (L w.2 + c) a' b') = fun u' => (V n * (V n)ᵀ) a' b' +
      ∑ j, ((V n * (F.Φ n)ᵀ) a' j * (V n * (F.Φ n)ᵀ) b' j) * F.r n u' (L w.2 + c) j :=
    funext fun u' => sig_apply_of_whitens hW n u' _ a' b'
  have h2 : HasFDerivAt (fun u' : Fin q → ℝ => C.Sig n u' (L w.2 + c) a' b')
      (∑ j, ((V n * (F.Φ n)ᵀ) a' j * (V n * (F.Φ n)ᵀ) b' j) • F.Dr n w.1 (L w.2 + c) j) w.1 := by
    rw [hf]; exact (HasFDerivAt.fun_sum fun j _ => (hE j).1.const_mul _).const_add _
  have e := huniq.eq h1 h2.hasFDerivWithinAt
  have := congrArg (fun D => D (Pi.single a 1)) e
  simpa [FinRep.dr] using this

/-- **`u`-derivative of `x ↦ Σₙ(0, ψ x.2)` vanishes**. -/
lemma ident_u0 (L : P →L[ℝ] N) (c : N) {n : ℕ} {T' : ℝ} {H' : Set P}
    {w : (Fin q → ℝ) × P} (hw : w ∈ kT T' H') (huniq : UniqueDiffWithinAt ℝ (cube q T') w.1)
    (A : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ)
    (hA : MatDerivWithin (fun x : (Fin q → ℝ) × P => C.Sig n 0 (L x.2 + c)) A (kT T' H') w) (a : Fin q) :
    dirMat A ((Pi.single a 1 : Fin q → ℝ), (0 : P)) = V n * 0 * (V n)ᵀ := by
  rw [Matrix.mul_zero, Matrix.zero_mul]
  ext a' b'
  have hm : MapsTo (fun u' : Fin q → ℝ => (u', w.2)) (cube q T') (kT T' H') := fun u' hu' => ⟨hu', hw.2⟩
  have h1 := (hA a' b').comp w.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm
  have e := huniq.eq h1 (hasFDerivWithinAt_const (C.Sig n 0 (L w.2 + c) a' b') w.1 (cube q T'))
  have := congrArg (fun D => D (Pi.single a 1)) e
  simpa using this

/-- **Nuisance derivative of the covariance, identified**: if `A` is a derivative of `x ↦ Σₙ(σ x.1, ψ x.2)` within
`K_{T'}` at `w` (unique along `H'` at `w.2`) and `Lηⱼ` are derivatives of `e ↦ r_{σ w.1, e}(j)` within `H ⊇ ψ(H')`,
then `dirMat A (0, f) = V Φᵀdiag(Lη(L f))Φ Vᵀ`. -/
lemma ident_p (hW : F.WhitensCov C.Sig V) (L : P →L[ℝ] N) (c : N) {n : ℕ} {T' : ℝ} {H' : Set P} {H : Set N}
    (hmaps : ∀ p ∈ H', L p + c ∈ H) (σ : (Fin q → ℝ) → (Fin q → ℝ))
    {w : (Fin q → ℝ) × P} (hw : w ∈ kT T' H') (huniq : UniqueDiffWithinAt ℝ H' w.2)
    (A : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ)
    (hA : MatDerivWithin (fun x : (Fin q → ℝ) × P => C.Sig n (σ x.1) (L x.2 + c)) A (kT T' H') w)
    (Lη : Fin (F.K n) → N →L[ℝ] ℝ)
    (hL : ∀ j, HasFDerivWithinAt (fun e => F.r n (σ w.1) e j) (Lη j) H (L w.2 + c)) (f : P) :
    dirMat A ((0 : Fin q → ℝ), f) = V n * symMat (F.Φ n) (fun j => Lη j (L f)) * (V n)ᵀ := by
  refine dirMat_eq_conj _ _ _ _ _ fun a' b' => ?_
  have hm : MapsTo (fun p' : P => (w.1, p')) H' (kT T' H') := fun p' hp' => ⟨hw.1, hp'⟩
  have h1 := (hA a' b').comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm
  have hf : (fun p' : P => C.Sig n (σ w.1) (L p' + c) a' b') = fun p' => (V n * (V n)ᵀ) a' b' +
      ∑ j, ((V n * (F.Φ n)ᵀ) a' j * (V n * (F.Φ n)ᵀ) b' j) * F.r n (σ w.1) (L p' + c) j :=
    funext fun p' => sig_apply_of_whitens hW n _ _ a' b'
  have hψ : HasFDerivWithinAt (fun p' : P => L p' + c) L H' w.2 :=
    (L.hasFDerivAt.add_const c).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun p' : P => C.Sig n (σ w.1) (L p' + c) a' b')
      (∑ j, ((V n * (F.Φ n)ᵀ) a' j * (V n * (F.Φ n)ᵀ) b' j) • (Lη j).comp L) H' w.2 := by
    rw [hf]
    exact (HasFDerivWithinAt.fun_sum fun j _ => ((hL j).comp w.2 hψ hmaps).const_mul _).const_add _
  have e := huniq.eq h1 h2
  have := congrArg (fun D => D f) e
  simpa using this

/-- **The nuisance envelope of `∂_η r_{0,η}` in the parameter** (uniqueness within `H'`): if `L₁` is a derivative of
`e ↦ r_{0,e}(j)` within `H` with `‖L₁‖ ≤ C w` ((N), first order) and `Lη` another one, then
`|Lη(Lf)| ≤ C w ‖L‖ ‖f‖` (both give the unique derivative of `p ↦ r_{0,ψ p}(j)` within `H'`). -/
lemma abs_Lη_le (L : P →L[ℝ] N) (c : N) {n : ℕ} {H' : Set P} {H : Set N} (hmaps : ∀ p ∈ H', L p + c ∈ H)
    {p : P} (huniq : UniqueDiffWithinAt ℝ H' p) {j : Fin (F.K n)} {Lη L₁ : N →L[ℝ] ℝ}
    (hLη : HasFDerivWithinAt (fun e => F.r n 0 e j) Lη H (L p + c))
    (hL₁ : HasFDerivWithinAt (fun e => F.r n 0 e j) L₁ H (L p + c)) {B : ℝ} (hB : ‖L₁‖ ≤ B) (f : P) :
    |Lη (L f)| ≤ B * (‖L‖ * ‖f‖) := by
  have hψ : HasFDerivWithinAt (fun p' : P => L p' + c) L H' p := (L.hasFDerivAt.add_const c).hasFDerivWithinAt
  have h1 : HasFDerivWithinAt (fun p' : P => F.r n 0 (L p' + c) j) (Lη.comp L) H' p :=
    HasFDerivWithinAt.comp (g := fun e => F.r n 0 e j) (f := fun p' : P => L p' + c) p hLη hψ hmaps
  have h2 : HasFDerivWithinAt (fun p' : P => F.r n 0 (L p' + c) j) (L₁.comp L) H' p :=
    HasFDerivWithinAt.comp (g := fun e => F.r n 0 e j) (f := fun p' : P => L p' + c) p hL₁ hψ hmaps
  have e := huniq.eq h1 h2
  have e' : Lη (L f) = L₁ (L f) := by
    have := congrArg (fun D : P →L[ℝ] ℝ => D f) e
    simpa using this
  calc |Lη (L f)| = ‖L₁ (L f)‖ := by rw [e', Real.norm_eq_abs]
    _ ≤ ‖L₁‖ * ‖L f‖ := L₁.le_opNorm _
    _ ≤ B * (‖L‖ * ‖f‖) := mul_le_mul hB (L.le_opNorm f) (norm_nonneg _) ((norm_nonneg _).trans hB)

end IdentCov

/-- `|tr(X²)| ≤ ‖X‖²_HS`, so `HSmall X ⇒ tr(Xₙ²) → 0`. -/
lemma HSmall.trace_sq {k : ℕ → ℕ} {X : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ} (hX : HSmall X) :
    Tendsto (fun n => (X n * X n).trace) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) hX
  rw [Real.norm_eq_abs]
  have := abs_trace_mul_le_hs2' (X n) (X n)
  rwa [← Real.sqrt_mul (hs2_nonneg _), Real.sqrt_mul_self (hs2_nonneg _)] at this

/-- The cube `[-T,T]^q`, `T > 0`, has unique derivatives. -/
lemma uniqueDiffOn_cube {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (cube q T) := by
  refine uniqueDiffOn_convex (convex_pi fun _ _ => convex_Icc _ _) ⟨0, ?_⟩
  refine interior_maximal (fun x hx => ?_) Metric.isOpen_ball (Metric.mem_ball_self hT)
  intro i _
  have := (mem_ball_zero_iff.1 hx)
  have h := (norm_le_pi_norm x i).trans this.le
  rw [Real.norm_eq_abs, abs_le] at h
  exact ⟨h.1, h.2⟩

/-- **Spectral bounds give the inverse**: eigenvalues of `I + Φᵀdiag(g)Φ` at least `c > 0` ⇒ invertible with
`‖(I + Φᵀdiag(g)Φ)⁻¹‖ ≤ c⁻¹`. -/
lemma inv_of_spec {k K : ℕ} (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + (symMat_isHermitian Φ g).eigenvalues i) :
    IsUnit (1 + symMat Φ g).det ∧ ‖(1 + symMat Φ g)⁻¹‖ ≤ c⁻¹ :=
  ⟨isUnit_det_one_add _ hc h, norm_inv_one_add_le _ hc h⟩

/-! ### The derivatives of the residual are uniformly small -/

section Assembly

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **The derivatives of the residual along the standard basis are uniformly small on every `K_T`** (in the affine
parameter), from the paper's hypotheses in finite form: the whitening and the local hypotheses at the truth
(`PaperHyp0`), (F1) on `𝒰ₙ × H` (`SpecOn`), (F3), (F4), (F5) with the nuisance envelope (`HW`), (E) on `𝒰ₙ × H`,
the first-order and mixed bounds of (N) (`HN1on`, `HNmixOn`), `H` compact convex `∋ η₀` with an affine
parametrization `L` (`AffParam`), for **every** pair of derivative fields of the covariances within the `K_T`. -/
theorem der_small {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h0 : PaperHyp0 C F V) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (h𝒰 : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hHc : Convex ℝ H)
    (hHk : IsCompact H) (hη₀H : C.η₀ ∈ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : F.SpecOn 𝒰 H c₁ C₁)
    (h3 : F.HF3) (h4 : F.HF4) {lam : ∀ n, Fin (F.K n) → ℝ} {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ}
    (h5 : F.HF5 lam C₀ d') (hw : F.HW w lam) (hN1 : F.HN1on w 𝒰 H) (hE : F.HE 𝒰 H)
    {Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ} (hmix : F.HNmixOn w 𝒰 H Lη)
    {r : ℕ} {L : EuclideanSpace ℝ (Fin r) →L[ℝ] N} (hL : AffParam H C.η₀ L)
    {S' S0' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
      ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ}
    (hS : SigC1Within (C.comp (fun p => L p + C.η₀) 0) (parSet L C.η₀ H) S' S0') :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ kT T (parSet L C.η₀ H), ∀ i,
      (dirMat (resM' (C.comp (fun p => L p + C.η₀) 0) S' S0' n x) (stdBasis q r i) *
        dirMat (resM' (C.comp (fun p => L p + C.η₀) 0) S' S0' n x) (stdBasis q r i)).trace ≤ ε ∧
      |resC' (C.comp (fun p => L p + C.η₀) 0) S' S0' n x (stdBasis q r i)| ≤ ε := by
  intro T ε hε
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  set H' := parSet L C.η₀ H with hH'
  have hη : F.η₀ = C.η₀ := h0.η₀_eq
  have h0H : F.η₀ ∈ H := hη ▸ hη₀H
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hHk.isBounded
  have hDd : ∀ η ∈ H, ‖η - F.η₀‖ ≤ Db + ‖F.η₀‖ := fun η hη' =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη'])
  set Dd := Db + ‖F.η₀‖ with hDddef
  have hDd0 : 0 ≤ Dd := (norm_nonneg _).trans (hDd _ h0H)
  set Tb := |T| + 1 with hTb
  have hTb0 : 0 < Tb := by positivity
  obtain ⟨Kw, hKw0, hsb⟩ := symbol_bounds F h𝒰 hball hHc h0H hDd h4 hw.1 hN1 hE hmix hTb0.le
  obtain ⟨Cn, hN1ev⟩ := hN1
  have hE0 : ∀ᶠ n in atTop, F.Ept n 0 F.η₀ :=
    (h0.loc.2.2.2 0).mono fun n hn => hn 0 (Metric.mem_closedBall_self le_rfl) F.η₀ rfl
  have hbeta := F.beta_eq_of_deriv (η := F.η₀) C.Sig C.dSig V (fun n u => (h0.whitens n).2.2 u F.η₀)
    (fun n a => h0.deriv n F.η₀ a) hE0
  have hU' : UniqueDiffOn ℝ H' := uniqueDiffOn_convex hL.convex hL.interior_nonempty
  have hUc : UniqueDiffOn ℝ (cube q Tb) := uniqueDiffOn_cube hTb0
  suffices hseq : ∀ i (ws : ℕ → (Fin q → ℝ) × EuclideanSpace ℝ (Fin r)), (∀ n, ws n ∈ kT T H') →
      Tendsto (fun n => (dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r i) *
        dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r i)).trace) atTop (𝓝 0) ∧
      Tendsto (fun n => resC' C' S' S0' n (ws n) (stdBasis q r i)) atTop (𝓝 0) by
    have h1 := fun i => unif_of_seq (P := fun x => x ∈ kT T H')
      (f := fun n x => (dirMat (resM' C' S' S0' n x) (stdBasis q r i) *
        dirMat (resM' C' S' S0' n x) (stdBasis q r i)).trace) (fun ws hws => (hseq i ws hws).1) ε hε
    have h2 := fun i => unif_of_seq (P := fun x => x ∈ kT T H')
      (f := fun n x => resC' C' S' S0' n x (stdBasis q r i)) (fun ws hws => (hseq i ws hws).2) ε hε
    filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with n hn1 hn2 x hx i
    exact ⟨(le_abs_self _).trans (hn1 i x hx), hn2 i x hx⟩
  intro i ws hws
  set u : ℕ → Fin q → ℝ := fun n => (ws n).1 with hudef
  set η : ℕ → N := fun n => L (ws n).2 + C.η₀ with hηdef
  have hun : ∀ n, ‖u n‖ ≤ Tb := fun n => (pi_norm_le_iff_of_nonneg hTb0.le).2 fun a => by
    have := (hws n).1 a (mem_univ a)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2, le_abs_self T, neg_abs_le T]
  have hηH : ∀ n, η n ∈ H := fun n => (hws n).2
  have hwsTb : ∀ n, ws n ∈ kT Tb H' := fun n => ⟨fun a _ => by
    have := (hws n).1 a (mem_univ a)
    exact ⟨by linarith [this.1, neg_abs_le T, le_abs_self T], by linarith [this.2, le_abs_self T]⟩, (hws n).2⟩
  set E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => symMat (F.Φ n) (F.r n (u n) (η n)) with hEdef
  set E0 : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => symMat (F.Φ n) (F.r n 0 (η n)) with hE0def
  set B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => ∑ a, u n a • F.D n a with hBdef
  -- spectral bounds
  have hspn : ∀ᶠ n in atTop, (IsUnit (1 + E n).det ∧ ‖(1 + E n)⁻¹‖ ≤ c₁⁻¹) ∧
      (IsUnit (1 + E0 n).det ∧ ‖(1 + E0 n)⁻¹‖ ≤ c₁⁻¹) := by
    filter_upwards [hspec, hball Tb] with n hn hb
    exact ⟨inv_of_spec _ _ hc₁ fun i => (hn (u n) (hb (mem_closedBall_zero_iff.2 (hun n))) (η n) (hηH n) i).1,
      inv_of_spec _ _ hc₁ fun i => (hn 0 (hb (Metric.mem_closedBall_self hTb0.le)) (η n) (hηH n) i).1⟩
  have hdet : ∀ᶠ n in atTop, IsUnit (1 + E n).det := hspn.mono fun n h => h.1.1
  have hdet0 : ∀ᶠ n in atTop, IsUnit (1 + E0 n).det := hspn.mono fun n h => h.2.1
  have hSb : OBdd (fun n => (1 + E n)⁻¹) := ⟨c₁⁻¹, hspn.mono fun n h => h.1.2⟩
  have hS0b : OBdd (fun n => (1 + E0 n)⁻¹) := ⟨c₁⁻¹, hspn.mono fun n h => h.2.2⟩
  -- symbol envelopes along the sequence
  have hsbn := hsb.mono fun n h => fun j => h (u n) (hun n) (η n) (hηH n) j
  have hM0 : ∀ n j, 0 ≤ ∑ a, F.M n a j := fun n j => Finset.sum_nonneg fun a _ => h4.1 n a j
  have hw0 : ∀ x, 0 ≤ w x := fun x => (hw.1 x).1
  set Kmax := max Kw Tb
  have hEb : HBdd E := hBdd_symMat_of_env F h3 h4 h5 hw (K := Kmax) (hsbn.mono fun n h j =>
    (h j).1.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hM0 n j))))
  have hE0b : HBdd E0 := hBdd_symMat_of_env F h3 h4 h5 hw (K := Kmax) (hsbn.mono fun n h j =>
    (h j).2.1.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 _))
      (mul_nonneg ((hKw0).trans (le_max_left _ _)) (hM0 n j))))
  -- the score matrices
  have hDs : ∀ a, OSmall (fun n => F.D n a) := fun a => F.tendsto_norm_D h0.loc.1 a
  obtain ⟨CD, hCD⟩ := F.trace_D_sq_le h0.loc.2.1 h0.loc.2.2.1 (h0.loc.2.2.2 0)
  have hDb' : ∀ a, HBdd (fun n => F.D n a) := fun a =>
    ⟨CD, hCD.mono fun n h => by rw [hs2_of_symm (F.D_symm n a)]; exact h a⟩
  have hB : OSmall B := by
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (Eventually.of_forall fun n => ?_)
      (by simpa using (tendsto_finsetSum Finset.univ fun a _ => hDs a).const_mul Tb)
    calc ‖B n‖ ≤ ∑ a, ‖u n a • F.D n a‖ := norm_sum_le _ _
      _ ≤ ∑ a, Tb * ‖F.D n a‖ := Finset.sum_le_sum fun a _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (u n) a).trans (hun n))
            (norm_nonneg _)
      _ = Tb * ∑ a, ‖F.D n a‖ := by rw [Finset.mul_sum]
  have hBeq : ∀ n, B n = symMat (F.Φ n) (fun j => ∑ a, u n a * F.dr n a 0 F.η₀ j) := fun n =>
    (symMat_lincomb (F.Φ n) (u n) (fun a => F.dr n a 0 F.η₀)).symm
  have hBb : HBdd B := by
    have := hBdd_symMat_of_env F h3 h4 h5 hw (K := Tb) (g := fun n j => ∑ a, u n a * F.dr n a 0 F.η₀ j)
      (hsbn.mono fun n h j => (h j).2.2.2.2.2.trans (le_add_of_nonneg_left
        (mul_nonneg hTb0.le (hw0 _))))
    have e : B = fun n => symMat (F.Φ n) (fun j => ∑ a, u n a * F.dr n a 0 F.η₀ j) := funext hBeq
    rw [e]; exact this
  -- the `u`-derivatives of the symbols
  set Ea : Fin q → ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ :=
    fun a n => symMat (F.Φ n) (F.dr n a (u n) (η n)) with hEadef
  have hEa : ∀ a, HSmall (fun n => Ea a n - F.D n a) := fun a => by
    have := hSmall_symMat_of_env F h3 h4 h5 hw (K := max Tb Dd)
      (g := fun n j => F.dr n a (u n) (η n) j - F.dr n a 0 F.η₀ j) (hsbn.mono fun n h j => by
        refine ((h j).2.2.1 a).trans ?_
        have h1 : Tb * (∑ b, F.M n b j) ^ 2 ≤ max Tb Dd * (∑ b, F.M n b j) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        have h2 : Dd * ((∑ b, F.M n b j) * w (F.ρ n j)) ≤ max Tb Dd * (∑ b, F.M n b j) * w (F.ρ n j) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hM0 n j) (hw0 _))
        linarith)
    refine this.congr (Eventually.of_forall fun n => ?_)
    show symMat (F.Φ n) (F.dr n a (u n) (η n) - F.dr n a 0 F.η₀) = _
    rw [symMat_sub]; rfl
  -- the second-order remainder `R = E - E₀ - B`
  have hR : HSmall (fun n => E n - E0 n - B n) := by
    have := hSmall_symMat_of_env F h3 h4 h5 hw (K := max (Tb * Dd) (Tb ^ 2 / 2))
      (g := fun n j => F.r n (u n) (η n) j - F.r n 0 (η n) j - ∑ a, u n a * F.dr n a 0 F.η₀ j)
      (hsbn.mono fun n h j => by
        refine (h j).2.2.2.1.trans ?_
        have h1 : Tb * Dd * ((∑ a, F.M n a j) * w (F.ρ n j)) ≤
            max (Tb * Dd) (Tb ^ 2 / 2) * (∑ a, F.M n a j) * w (F.ρ n j) := by
          rw [mul_assoc (max _ _)]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (hM0 n j) (hw0 _))
        have h2 : Tb ^ 2 * (∑ a, F.M n a j) ^ 2 / 2 ≤ max (Tb * Dd) (Tb ^ 2 / 2) * (∑ a, F.M n a j) ^ 2 := by
          have := mul_le_mul_of_nonneg_right (le_max_right (Tb * Dd) (Tb ^ 2 / 2)) (sq_nonneg (∑ a, F.M n a j))
          calc Tb ^ 2 * (∑ a, F.M n a j) ^ 2 / 2 = Tb ^ 2 / 2 * (∑ a, F.M n a j) ^ 2 := by ring
            _ ≤ _ := this
        linarith)
    refine this.congr (Eventually.of_forall fun n => ?_)
    show symMat (F.Φ n) (F.r n (u n) (η n) - F.r n 0 (η n) - fun j => ∑ a, u n a * F.dr n a 0 F.η₀ j) = _
    rw [symMat_sub, symMat_sub, ← hBeq]
  -- `tr(Dₐ E₀) → 0` (split)
  have hDE : ∀ a, Tendsto (fun n => (F.D n a * E0 n).trace) atTop (𝓝 0) := fun a =>
    tendsto_trace_mul_symMat_of_wenv F h3 h5 hw (g := fun n => F.r n 0 (η n)) (K := Kw)
      (hsbn.mono fun n h j => (h j).2.1) (hDs a) (hDb' a)
  -- whitening data, for all `n`
  have hVV : ∀ n, V n * (V n)ᵀ = C'.Sig n 0 C'.η₀ := fun n => by
    rw [(h0.whitens n).2.1, hη]; show C.Sig n 0 C.η₀ = C.Sig n 0 (L 0 + C.η₀); simp
  have hu1 : ∀ n, C'.Sig n (ws n).1 (ws n).2 = V n * (1 + E n) * (V n)ᵀ := fun n =>
    eq_conj_of_inv (h0.whitens n).1 ((h0.whitens n).2.2 (u n) (η n))
  have hu0 : ∀ n, C'.Sig n 0 (ws n).2 = V n * (1 + E0 n) * (V n)ᵀ := fun n =>
    eq_conj_of_inv (h0.whitens n).1 ((h0.whitens n).2.2 0 (η n))
  have hDw : ∀ᶠ n in atTop, ∀ a, C'.dSig n C'.η₀ a = V n * F.D n a * (V n)ᵀ := by
    filter_upwards [hbeta] with n hbn a
    show C.dSig n (L 0 + C.η₀) a = _
    rw [map_zero, zero_add, ← hη]; exact eq_conj_of_inv (h0.whitens n).1 (hbn a)
  rcases i with a | k
  · -- the `u`-directions
    have hid : ∀ᶠ n in atTop,
        (dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r (Sum.inl a)) *
          dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r (Sum.inl a))).trace =
          (((1 + E n)⁻¹ * Ea a n * (1 + E n)⁻¹ - F.D n a) * ((1 + E n)⁻¹ * Ea a n * (1 + E n)⁻¹ - F.D n a)).trace ∧
        resC' C' S' S0' n (ws n) (stdBasis q r (Sum.inl a)) =
          -(1 / 2) * ((1 + E n)⁻¹ * Ea a n * (1 + E n)⁻¹ * E n).trace + (1 / 2) * (F.D n a * B n).trace := by
      filter_upwards [hS Tb, hball Tb, hE, hDw, hdet] with n hSn hb hEn hDn hdn
      obtain ⟨h1, h2, -, -, -, -⟩ := hSn
      have hu' : u n ∈ 𝒰 n := hb (mem_closedBall_zero_iff.2 (hun n))
      have hSd := ident_u h0.whitens L C.η₀ (hwsTb n) (hUc _ (hwsTb n).1) (S' n (ws n))
        (h1 (ws n) (hwsTb n)) (hEn (u n) hu' (η n) (hηH n)) a
      have hSd0 := ident_u0 (C := C) (V := V) L C.η₀ (hwsTb n) (hUc _ (hwsTb n).1) (S0' n (ws n))
        (h2 (ws n) (hwsTb n)) a
      have hV := (h0.whitens n).1
      rw [stdBasis_inl]
      constructor
      · simp only [resM']
        rw [white_dirMat C' n hV (hVV n) (hu1 n) (hu0 n) hDn _ _ _ hSd hSd0]
        congr 2 <;> simp [Pi.single_apply] <;> rfl
      · simp only [resC']
        rw [white_resConstDer C' n hV (hVV n) (hu1 n) (hu0 n) _ _ _ hSd hSd0, quadDerW_inl]
        have hq : ∑ i, (ws n).1 i * C'.info n C'.η₀ i a + ∑ j, C'.info n C'.η₀ a j * (ws n).1 j =
            (F.D n a * B n).trace := by
          simp only [white_info C' n hV (hVV n) hDn, hBdef, Matrix.mul_sum, trace_sum, Matrix.mul_smul,
            trace_smul, smul_eq_mul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [trace_mul_comm (F.D n j) (F.D n a)]; ring
        have hsh := trace_shift_eq (B := Ea a n) hdn
        rw [hq]
        simp only [Matrix.mul_zero, Matrix.zero_mul, trace_zero]
        linarith
    exact ⟨(core_uMat hdet hSb hEb (hDs a) (hEa a)).trace_sq.congr' (hid.mono fun n h => h.1.symm),
      (core_uConst hdet hSb hEb (hDs a) (hDb' a) (hEa a) hR (hDE a)).congr' (hid.mono fun n h => h.2.symm)⟩
  · -- the nuisance directions
    set fk : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single k 1 with hfk
    set xk : N := L fk with hxk
    set Eh : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ :=
      fun n => symMat (F.Φ n) (fun j => Lη n (u n) (η n) j xk) with hEhdef
    set E0h : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ :=
      fun n => symMat (F.Φ n) (fun j => Lη n 0 (η n) j xk) with hE0hdef
    have hEh : HSmall (fun n => Eh n - E0h n) := by
      have := hSmall_symMat_of_env F h3 h4 h5 hw (K := Tb * ‖xk‖)
        (g := fun n j => Lη n (u n) (η n) j xk - Lη n 0 (η n) j xk) (hsbn.mono fun n h j => by
          refine ((h j).2.2.2.2.1 xk).trans ?_
          have : 0 ≤ Tb * ‖xk‖ * (∑ a, F.M n a j) ^ 2 := by have := hM0 n j; positivity
          nlinarith)
      refine this.congr (Eventually.of_forall fun n => ?_)
      show symMat (F.Φ n) ((fun j => Lη n (u n) (η n) j xk) - fun j => Lη n 0 (η n) j xk) = _
      rw [symMat_sub]
    set Kh := |Cn| * (‖L‖ * ‖fk‖) with hKh
    have hKh0 : 0 ≤ Kh := by positivity
    have henv : ∀ᶠ n in atTop, ∀ j, |Lη n 0 (η n) j xk| ≤ Kh * w (F.ρ n j) := by
      filter_upwards [hN1ev, hmix, hball Tb] with n hN1n hmixn hb j
      have h0' : (0 : Fin q → ℝ) ∈ 𝒰 n := hb (Metric.mem_closedBall_self hTb0.le)
      obtain ⟨L1, hL1⟩ := hN1n 0 h0' j
      have := abs_Lη_le (F := F) L C.η₀ (H := H) (H' := H') (fun p hp => hp) (hU' _ (hws n).2)
        (hmixn 0 h0' (η n) (hηH n) j).1 (hL1 (η n) (hηH n)).1 (hL1 (η n) (hηH n)).2 fk
      refine this.trans ?_
      have hw' := hw0 (F.ρ n j)
      calc Cn * w (F.ρ n j) * (‖L‖ * ‖fk‖) ≤ |Cn| * w (F.ρ n j) * (‖L‖ * ‖fk‖) := by
            gcongr; exact le_abs_self _
        _ = Kh * w (F.ρ n j) := by rw [hKh]; ring
    have hE0hb : HBdd E0h := hBdd_symMat_of_env F h3 h4 h5 hw (K := Kh) (henv.mono fun n h j =>
      (h j).trans (le_add_of_nonneg_right (mul_nonneg hKh0 (hM0 n j))))
    have hsplit : ∀ A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ, OSmall A → HBdd A →
        Tendsto (fun n => (A n * E0h n).trace) atTop (𝓝 0) := fun A hA hAb =>
      tendsto_trace_mul_symMat_of_wenv F h3 h5 hw (g := fun n j => Lη n 0 (η n) j xk) henv hA hAb
    have hid : ∀ᶠ n in atTop,
        (dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r (Sum.inr k)) *
          dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r (Sum.inr k))).trace =
          (((1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ - (1 + E0 n)⁻¹ * E0h n * (1 + E0 n)⁻¹) *
            ((1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ - (1 + E0 n)⁻¹ * E0h n * (1 + E0 n)⁻¹)).trace ∧
        resC' C' S' S0' n (ws n) (stdBasis q r (Sum.inr k)) =
          -(1 / 2) * ((1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ * E n).trace +
            (1 / 2) * ((1 + E0 n)⁻¹ * E0h n * (1 + E0 n)⁻¹ * E0 n).trace := by
      filter_upwards [hS Tb, hball Tb, hmix, hDw, hdet, hdet0] with n hSn hb hmixn hDn hdn hdn0
      obtain ⟨h1, h2, -, -, -, -⟩ := hSn
      have hu' : u n ∈ 𝒰 n := hb (mem_closedBall_zero_iff.2 (hun n))
      have h0' : (0 : Fin q → ℝ) ∈ 𝒰 n := hb (Metric.mem_closedBall_self hTb0.le)
      have hSd := ident_p h0.whitens L C.η₀ (H := H) (fun p hp => hp) (fun v => v) (hwsTb n)
        (hU' _ (hwsTb n).2) (S' n (ws n)) (h1 (ws n) (hwsTb n)) (fun j => Lη n (u n) (η n) j)
        (fun j => (hmixn (u n) hu' (η n) (hηH n) j).1) fk
      have hSd0 := ident_p h0.whitens L C.η₀ (H := H) (fun p hp => hp) (fun _ => 0) (hwsTb n)
        (hU' _ (hwsTb n).2) (S0' n (ws n)) (h2 (ws n) (hwsTb n)) (fun j => Lη n 0 (η n) j)
        (fun j => (hmixn 0 h0' (η n) (hηH n) j).1) fk
      have hV := (h0.whitens n).1
      rw [stdBasis_inr]
      constructor
      · simp only [resM']
        rw [white_dirMat C' n hV (hVV n) (hu1 n) (hu0 n) hDn _ _ _ hSd hSd0]
        congr 2 <;> simp <;> rfl
      · simp only [resC']
        rw [white_resConstDer C' n hV (hVV n) (hu1 n) (hu0 n) _ _ _ hSd hSd0, quadDerW_inr]
        have hs1 := trace_shift_eq (B := Eh n) hdn
        have hs0 := trace_shift_eq (B := E0h n) hdn0
        simp only [Eh, E0h] at hs1 hs0 ⊢
        linarith
    exact ⟨(core_hMat hdet hdet0 hSb hS0b hE0hb hEh hB hR).trace_sq.congr' (hid.mono fun n h => h.1.symm),
      (core_hConst hdet hdet0 hSb hS0b hEb hE0hb hEh hB hBb hR hsplit).congr' (hid.mono fun n h => h.2.symm)⟩

/-- **`LkResUnif` from the paper's hypotheses** (finite form): the uniform residual estimate in the affine hull of `H`
holds when `X` is the Gaussian experiment of `C`, `PaperHyp0 C F V` (whitening, local hypotheses), `RepMatches`
((F3), (F4)) and `AllMatches` ((F1), (F5), `HW`, (E), (N) on `𝒰ₙ × H`). The derivatives: `der_small`; the residual
itself: `res_of_der` (with the regularity `Res.matC1On_resMat` from `SigC1Within`). -/
theorem lkResUnif_of_paperHyps [FiniteDimensional ℝ N] {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {d : ℕ} {R : Rep q N d}
    (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F) (hA : AllMatches X R C F) :
    LkResUnif X R C := by
  intro U 𝒰 H H₁ hAll r L hL S' S0' hS
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, h3s, h4s, h5s, hEs, hN1s, hN2s, -, -⟩ := hAll
  obtain ⟨h𝒰c, hball, -, -, hcpt, hconv, hη₀, -, -, -, -⟩ := hP
  obtain ⟨lam, w, C₀, d', Lη, h5, hw, hN1, hE, -, hmix, -⟩ := hA.reg 𝒰 H h5s hEs hN1s hN2s
  have h3 : F.HF3 := h3s.mono fun n hn => hM.bessel n hn
  have h4 : F.HF4 := hM.hf4 h4s
  have hspec : F.SpecOn 𝒰 H c₁ C₁ := hF1.mono fun n hn u hu η hη => hA.f1 c₁ C₁ n u η (hn u hu η hη)
  have hC0 : C.η₀ ∈ H := hX.η₀_eq ▸ hη₀
  have hder := der_small h0 h𝒰c hball hconv hcpt hC0 hc₁ hspec h3 h4 h5 hw hN1 hE hmix hL hS
  have hreg : ∀ T : ℝ, ∀ᶠ n in atTop, MatC1On (kT T (parSet L C.η₀ H))
      (fun w => (C.comp (fun p => L p + C.η₀) 0).resMat n w.1 w.2)
      (resM' (C.comp (fun p => L p + C.η₀) 0) S' S0' n)
      (fun w => (C.comp (fun p => L p + C.η₀) 0).resConst n w.1 w.2)
      (resC' (C.comp (fun p => L p + C.η₀) 0) S' S0' n) := fun T =>
    (hS T).mono fun n hn => Res.matC1On_resMat hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
  exact ⟨res_of_der _ (stdBasis q r) hL.convex hreg hder, hder⟩

end Assembly

end MLEJets.DeriveRes
