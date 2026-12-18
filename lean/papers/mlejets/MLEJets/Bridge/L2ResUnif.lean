import MLEJets.Bridge.L2SupReg

/-!
# The derivatives of the residual are uniformly small, `L²(C_h)` form

Mirror of `der_small` (`MLEJets.DeriveResUnif`) for the paper's representation `V ⊂ L²(νₙ)` (`L2Rep`): the
identification of the derivatives of the covariances by uniqueness within the convex `[-T',T']^q` and `ψ⁻¹(H)`
(`ident_u_l2`, `ident_p_l2`, with the derivatives of the compressions computed under the integral), the consistency
identity `Vₙ⁻¹Σ'ₐVₙ⁻ᵀ = Dₙₐ` (`derivConsistent_l2`), and the assembly with the `L²` symbol estimates of round 37c
(`L2Rep.hBdd_l2Mat_of_env`, `hSmall_l2Mat_of_env`, `tendsto_trace_mul_l2Mat_of_wenv`, `L2Rep.symbol_bounds`) and the
matrix core (`MLEJets.DeriveResCore`).

Regularity side conditions (vacuous for `FinRep`): `L2Rep.RegEnv`, `L2Rep.BddOn` (bounded measurable symbols on
`𝒰ₙ × H`) and `L2Rep.RegDer` (the derivative fields `∂_u r`, `∂_η r` are measurable in the frequency).

* `L2Rep.RegDer`;
* `L2Rep.hBdd_l2Mat_of_env_ev`, `hSmall_l2Mat_of_env_ev`, `tendsto_trace_mul_l2Mat_of_wenv_ev`: the 37c estimates
  with measurability only for large `n`;
* `ident_u_gen`, `ident_p_gen`: identification of `dirMat A v` for `Σ = V(I + M)Vᵀ`;
* `derivConsistent_l2`: `V⁻¹Σ'ₐV⁻ᵀ = (E'ᵢₗ eₐ)ᵢₗ`;
* `der_small_l2`: the derivatives of the residual along the standard basis are uniformly small on every `K_T`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.DeriveSup MLEJets.DeriveRes MLEJets.HSAnalysis AsymptoticStats GaussianLean
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-- Entries of `WMWᵀ`. -/
lemma conj_apply' {k : ℕ} (W M : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k) :
    (W * M * Wᵀ) a b = ∑ i, ∑ l, (W a i * W b l) * M i l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

lemma HBdd.congr_ev {k : ℕ → ℕ} {A B : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ} (h : HBdd A)
    (e : ∀ᶠ n in atTop, A n = B n) : HBdd B := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, (hC.and e).mono fun n ⟨h1, h2⟩ => h2 ▸ h1⟩

/-! ### Identification of the derivatives (uniqueness within the cube and within `ψ⁻¹(H)`) -/

section Ident

variable {q k : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **`u`-derivative identified**: if `A` is a derivative of `Sig` within `K_{T'}` at `w` (unique along the cube at
`w.1`), `Sig(u, w.2) = V(I + M u)Vᵀ` and each `u ↦ (M u)ᵢₗ` has derivative `Eᵢₗ` at `w.1`, then
`dirMat A (v, 0) = V (Eᵢₗ v)ᵢₗ Vᵀ`. -/
lemma ident_u_gen (V : Matrix (Fin k) (Fin k) ℝ) (Sig : (Fin q → ℝ) × P → Matrix (Fin k) (Fin k) ℝ)
    (M : (Fin q → ℝ) → Matrix (Fin k) (Fin k) ℝ) {T' : ℝ} {H' : Set P} {w : (Fin q → ℝ) × P}
    (hw : w ∈ kT T' H') (huniq : UniqueDiffWithinAt ℝ (cube q T') w.1) (A : Fin k → Fin k → ((Fin q → ℝ) × P) →L[ℝ] ℝ)
    (hA : MatDerivWithin Sig A (kT T' H') w) (hrep : ∀ u, Sig (u, w.2) = V * (1 + M u) * Vᵀ)
    (Ei : Fin k → Fin k → (Fin q → ℝ) →L[ℝ] ℝ) (hEi : ∀ i l, HasFDerivAt (fun u => M u i l) (Ei i l) w.1)
    (v : Fin q → ℝ) : dirMat A (v, (0 : P)) = V * Matrix.of (fun i l => Ei i l v) * Vᵀ := by
  ext a b
  have hm : MapsTo (fun u' : Fin q → ℝ => (u', w.2)) (cube q T') (kT T' H') := fun u' hu' => ⟨hu', hw.2⟩
  have h1 := (hA a b).comp w.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm
  have hf : (fun u' : Fin q → ℝ => Sig (u', w.2) a b) =
      fun u' => (V * Vᵀ) a b + ∑ i, ∑ l, (V a i * V b l) * M u' i l :=
    funext fun u' => by rw [hrep, conj_one_add_apply]
  have h2 : HasFDerivAt (fun u' : Fin q → ℝ => Sig (u', w.2) a b)
      (∑ i, ∑ l, (V a i * V b l) • Ei i l) w.1 := by
    rw [hf]
    exact (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun l _ => (hEi i l).const_mul _).const_add _
  have e := huniq.eq h1 h2.hasFDerivWithinAt
  have := congrArg (fun D => D v) e
  rw [conj_apply']
  simpa [dirMat] using this

/-- **Nuisance derivative identified**: if `A` is a derivative of `Sig` within `K_{T'}` at `w` (unique along `H'` at
`w.2`), `Sig(w.1, p) = V(I + M p)Vᵀ` and each `p ↦ (M p)ᵢₗ` has derivative `Eᵢₗ` within `H'` at `w.2`, then
`dirMat A (0, f) = V (Eᵢₗ f)ᵢₗ Vᵀ`. -/
lemma ident_p_gen (V : Matrix (Fin k) (Fin k) ℝ) (Sig : (Fin q → ℝ) × P → Matrix (Fin k) (Fin k) ℝ)
    (M : P → Matrix (Fin k) (Fin k) ℝ) {T' : ℝ} {H' : Set P} {w : (Fin q → ℝ) × P}
    (hw : w ∈ kT T' H') (huniq : UniqueDiffWithinAt ℝ H' w.2) (A : Fin k → Fin k → ((Fin q → ℝ) × P) →L[ℝ] ℝ)
    (hA : MatDerivWithin Sig A (kT T' H') w) (hrep : ∀ p, Sig (w.1, p) = V * (1 + M p) * Vᵀ)
    (Ei : Fin k → Fin k → P →L[ℝ] ℝ) (hEi : ∀ i l, HasFDerivWithinAt (fun p => M p i l) (Ei i l) H' w.2)
    (f : P) : dirMat A ((0 : Fin q → ℝ), f) = V * Matrix.of (fun i l => Ei i l f) * Vᵀ := by
  ext a b
  have hm : MapsTo (fun p' : P => (w.1, p')) H' (kT T' H') := fun p' hp' => ⟨hw.1, hp'⟩
  have h1 := (hA a b).comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm
  have hf : (fun p' : P => Sig (w.1, p') a b) =
      fun p' => (V * Vᵀ) a b + ∑ i, ∑ l, (V a i * V b l) * M p' i l :=
    funext fun p' => by rw [hrep, conj_one_add_apply]
  have h2 : HasFDerivWithinAt (fun p' : P => Sig (w.1, p') a b)
      (∑ i, ∑ l, (V a i * V b l) • Ei i l) H' w.2 := by
    rw [hf]
    exact (HasFDerivWithinAt.fun_sum fun i _ => HasFDerivWithinAt.fun_sum fun l _ =>
      (hEi i l).const_mul _).const_add _
  have e := huniq.eq h1 h2
  have := congrArg (fun D => D f) e
  rw [conj_apply']
  simpa [dirMat] using this

/-- **Consistency of the derivative matrices, `L²` form**: if `V⁻¹Σ(u)V⁻ᵀ = I + M(u)` for all `u`, `Σ'` is the
derivative of `t ↦ Σ(teₐ)` at `0` and each `u ↦ M(u)ᵢₗ` has derivative `Eᵢₗ` at `0`, then
`V⁻¹Σ'V⁻ᵀ = (Eᵢₗ eₐ)ᵢₗ`. -/
theorem derivConsistent_l2 (V : Matrix (Fin k) (Fin k) ℝ) (Sig : (Fin q → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (dS : Matrix (Fin k) (Fin k) ℝ) (M : (Fin q → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (Ei : Fin k → Fin k → (Fin q → ℝ) →L[ℝ] ℝ) (a : Fin q) (hrep : ∀ u, V⁻¹ * Sig u * (V⁻¹)ᵀ = 1 + M u)
    (hd : HasDerivAt (fun t : ℝ => Sig (t • Pi.single a 1)) dS 0)
    (hr : ∀ i l, HasFDerivAt (fun u => M u i l) (Ei i l) 0) :
    V⁻¹ * dS * (V⁻¹)ᵀ = Matrix.of (fun i l => Ei i l (Pi.single a 1)) := by
  ext i l
  let ℓ : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => (V⁻¹ * A * (V⁻¹)ᵀ) i l
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp }
  have h1 : HasDerivAt (fun t : ℝ => ℓ (Sig (t • Pi.single a 1))) (ℓ dS) 0 :=
    (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hj : HasDerivAt (fun t : ℝ => M (t • Pi.single a 1) i l) (Ei i l (Pi.single a 1)) 0 := by
    have := (hr i l).comp_hasDerivAt_of_eq (x := (0 : ℝ))
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ))) (by simp)
    rw [one_smul] at this
    exact this
  have e : (fun t : ℝ => ℓ (Sig (t • Pi.single a 1))) =
      fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) i l + M (t • Pi.single a 1) i l := by
    funext t
    show (V⁻¹ * Sig (t • Pi.single a 1) * (V⁻¹)ᵀ) i l = _
    rw [hrep, Matrix.add_apply]
  rw [e] at h1
  exact h1.unique (hj.const_add _)

/-- Two derivatives within `H` of the same function, composed with `L`, agree when `ψ⁻¹(H)` has unique derivatives
at `p` (`ψ(p) = L p + c`). -/
lemma comp_eq_of_within {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (L : P →L[ℝ] N) (c : N) {H' : Set P}
    {H : Set N} (hmaps : ∀ p ∈ H', L p + c ∈ H) {p : P} (huniq : UniqueDiffWithinAt ℝ H' p) {g : N → ℝ}
    {f1 f2 : N →L[ℝ] ℝ} (h1 : HasFDerivWithinAt g f1 H (L p + c)) (h2 : HasFDerivWithinAt g f2 H (L p + c)) :
    f1.comp L = f2.comp L := by
  have hψ : HasFDerivWithinAt (fun p' : P => L p' + c) L H' p := (L.hasFDerivAt.add_const c).hasFDerivWithinAt
  have e1 : HasFDerivWithinAt (fun p' : P => g (L p' + c)) (f1.comp L) H' p :=
    HasFDerivWithinAt.comp (g := g) (f := fun p' : P => L p' + c) p h1 hψ hmaps
  have e2 : HasFDerivWithinAt (fun p' : P => g (L p' + c)) (f2.comp L) H' p :=
    HasFDerivWithinAt.comp (g := g) (f := fun p' : P => L p' + c) p h2 hψ hmaps
  exact huniq.eq e1 e2

end Ident

/-! ### Regularity and the 37c estimates with eventual measurability -/

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X)

/-- **Measurable derivative fields on `𝒰ₙ × H`** (regularity side condition of the `L²` form, vacuous for `FinRep`):
for all large `n`, `x ↦ ∂_u r_{u,η}(x)` and `x ↦ ∂_η r_{u,η}(x) = Lη n u η x` are a.e. measurable. -/
def RegDer (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
    AEStronglyMeasurable (R.Dr n u η) (R.ν n) ∧ AEStronglyMeasurable (Lη n u η) (R.ν n)

/-- A sequence of symbols measurable for large `n` agrees eventually with one measurable for every `n`. -/
lemma ev_meas_aux {g : ∀ n, X → ℝ} (hgm : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (R.ν n)) :
    ∃ g' : ∀ n, X → ℝ, (∀ n, AEStronglyMeasurable (g' n) (R.ν n)) ∧ ∀ᶠ n in atTop, g' n = g n := by
  classical
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hgm
  refine ⟨fun n => if N0 ≤ n then g n else 0, fun n => ?_,
    (eventually_ge_atTop N0).mono fun n hn => by simp only [hn, ite_true]⟩
  by_cases h : N0 ≤ n
  · simpa only [h, ite_true] using hN0 n h
  · simp only [h, ite_false]; exact aestronglyMeasurable_const

/-- `hBdd_l2Mat_of_env` with measurability for large `n`. -/
theorem hBdd_l2Mat_of_env_ev {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnv w) {g : ∀ n, X → ℝ} (hgm : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (R.ν n)) {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ K * w (R.ρ n x) + K * ∑ a, R.M n a x) :
    HBdd (fun n => l2Mat (R.ν n) (R.φ n) (g n)) := by
  obtain ⟨g', hm', he⟩ := R.ev_meas_aux hgm
  refine HBdd.congr_ev (R.hBdd_l2Mat_of_env h4 h5 hw hreg hm' (K := K) ?_) (he.mono fun n h => by rw [h])
  filter_upwards [hg, he] with n hn h x
  rw [h]; exact hn x

/-- `hSmall_l2Mat_of_env` with measurability for large `n`. -/
theorem hSmall_l2Mat_of_env_ev {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h4 : R.HF4) (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hreg : R.RegEnv w) {g : ∀ n, X → ℝ} (hgm : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (R.ν n)) {K : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ K * (∑ a, R.M n a x) * w (R.ρ n x) + K * (∑ a, R.M n a x) ^ 2) :
    HSmall (fun n => l2Mat (R.ν n) (R.φ n) (g n)) := by
  obtain ⟨g', hm', he⟩ := R.ev_meas_aux hgm
  refine (R.hSmall_l2Mat_of_env h4 h5 hw hreg hm' (K := K) ?_).congr (he.mono fun n h => by rw [h])
  filter_upwards [hg, he] with n hn h x
  rw [h]; exact hn x

/-- `tendsto_trace_mul_l2Mat_of_wenv` with measurability for large `n`. -/
theorem tendsto_trace_mul_l2Mat_of_wenv_ev {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d) (hw : R.HW w)
    (hρ : ∀ n, Measurable (R.ρ n)) {g : ∀ n, X → ℝ} (hgm : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (R.ν n))
    {K : ℝ} (hg : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ K * w (R.ρ n x)) {A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hA : OSmall A) (hAb : HBdd A) :
    Tendsto (fun n => (A n * l2Mat (R.ν n) (R.φ n) (g n)).trace) atTop (𝓝 0) := by
  obtain ⟨g', hm', he⟩ := R.ev_meas_aux hgm
  refine (R.tendsto_trace_mul_l2Mat_of_wenv h5 hw hρ hm' (K := K) ?_ hA hAb).congr'
    (he.mono fun n h => by simp only [h])
  filter_upwards [hg, he] with n hn h x
  rw [h]; exact hn x

/-- **Nuisance derivative of an entry of `ΠR_{v,ψ(p)}Π` within `ψ⁻¹(H)`** (under the integral): from the mixed
field `Lη'` (derivatives within `H`), a bounded derivative `L1` of (N) (first order) identifying it on `ψ⁻¹(H)`, and
bounded measurable symbols. -/
lemma entry_hasDeriv_p {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : P →L[ℝ] N) (c : N) {n : ℕ}
    {H : Set N} {H' : Set P} (hH' : Convex ℝ H') (hU' : UniqueDiffOn ℝ H') (hmaps : ∀ p ∈ H', L p + c ∈ H)
    {v : Fin q → ℝ} {Lη' : N → X → N →L[ℝ] ℝ}
    (hmix : ∀ η ∈ H, ∀ x, HasFDerivWithinAt (fun e => R.r n v e x) (Lη' η x) H η) {Cb : ℝ}
    (hN1 : ∀ x, ∃ L1 : N → N →L[ℝ] ℝ, ∀ η ∈ H, HasFDerivWithinAt (fun e => R.r n v e x) (L1 η) H η ∧ ‖L1 η‖ ≤ Cb)
    (hbdd : ∀ η ∈ H, ∃ B, BddSymb (R.ν n) (R.r n v η) B) (hmeas : ∀ η ∈ H, AEStronglyMeasurable (Lη' η) (R.ν n))
    {p₀ : P} (hp₀ : p₀ ∈ H') (i l : Fin (m n)) :
    HasFDerivWithinAt (fun p => l2Mat (R.ν n) (R.φ n) (R.r n v (L p + c)) i l)
      (l2MatDer (R.ν n) (R.φ n) (fun x => (Lη' (L p₀ + c) x).comp L) i l) H' p₀ := by
  obtain ⟨B0, hB0⟩ := hbdd _ (hmaps _ hp₀)
  refine hasFDerivWithinAt_l2Mat_apply_convex (R.ortho n) (F := fun p x => R.r n v (L p + c) x)
    (F' := fun p x => (Lη' (L p + c) x).comp L) hH' hp₀ (fun p hp => ?_) hB0
    (((continuous_id.clm_comp continuous_const : Continuous fun T : N →L[ℝ] ℝ => T.comp L)).comp_aestronglyMeasurable
      (hmeas _ (hmaps _ hp₀))) (bddSymb_const _ (Cb * ‖L‖)) (fun x p hp => ?_) (fun x p hp => ?_) i l
  · obtain ⟨B1, hB1⟩ := hbdd _ (hmaps _ hp)
    exact hB1.meas
  · obtain ⟨L1, hL1⟩ := hN1 x
    rw [comp_eq_of_within L c hmaps (hU' p hp) (hmix _ (hmaps _ hp) x) (hL1 _ (hmaps _ hp)).1]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hL1 _ (hmaps _ hp)).2 (norm_nonneg _))
  · have hψ : HasFDerivWithinAt (fun p' : P => L p' + c) L H' p := (L.hasFDerivAt.add_const c).hasFDerivWithinAt
    exact HasFDerivWithinAt.comp (g := fun e => R.r n v e x) (f := fun p' : P => L p' + c) p
      (hmix _ (hmaps _ hp) x) hψ hmaps

/-- The nuisance derivative composed with `L`, bounded at a point of `ψ⁻¹(H)` (uniqueness within `ψ⁻¹(H)`):
`‖∂_η r_{v,ψ p}(x) ∘ L‖ ≤ C_b‖L‖` when (N) gives a derivative of norm `≤ C_b` at `x`. -/
lemma norm_Lη_comp_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : P →L[ℝ] N) (c : N) {n : ℕ}
    {H : Set N} {H' : Set P} (hU' : UniqueDiffOn ℝ H') (hmaps : ∀ p ∈ H', L p + c ∈ H)
    {v : Fin q → ℝ} {Lη' : N → X → N →L[ℝ] ℝ} {x : X}
    (hmix : ∀ η ∈ H, HasFDerivWithinAt (fun e => R.r n v e x) (Lη' η x) H η) {Cb : ℝ}
    (hN1 : ∃ L1 : N → N →L[ℝ] ℝ, ∀ η ∈ H, HasFDerivWithinAt (fun e => R.r n v e x) (L1 η) H η ∧ ‖L1 η‖ ≤ Cb)
    {p : P} (hp : p ∈ H') : ‖(Lη' (L p + c) x).comp L‖ ≤ Cb * ‖L‖ := by
  obtain ⟨L1, hL1⟩ := hN1
  rw [comp_eq_of_within L c hmaps (hU' p hp) (hmix _ (hmaps _ hp)) (hL1 _ (hmaps _ hp)).1]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hL1 _ (hmaps _ hp)).2 (norm_nonneg _))

/-- The nuisance envelope at a point of `ψ⁻¹(H)`: `|∂_η r_{v,ψ p}(x)(Lf)| ≤ C_b‖L‖‖f‖`. -/
lemma abs_Lη_apply_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : P →L[ℝ] N) (c : N) {n : ℕ}
    {H : Set N} {H' : Set P} (hU' : UniqueDiffOn ℝ H') (hmaps : ∀ p ∈ H', L p + c ∈ H)
    {v : Fin q → ℝ} {Lη' : N → X → N →L[ℝ] ℝ} {x : X}
    (hmix : ∀ η ∈ H, HasFDerivWithinAt (fun e => R.r n v e x) (Lη' η x) H η) {Cb : ℝ}
    (hN1 : ∃ L1 : N → N →L[ℝ] ℝ, ∀ η ∈ H, HasFDerivWithinAt (fun e => R.r n v e x) (L1 η) H η ∧ ‖L1 η‖ ≤ Cb)
    {p : P} (hp : p ∈ H') (f : P) : |Lη' (L p + c) x (L f)| ≤ Cb * ‖L‖ * ‖f‖ := by
  have h := R.norm_Lη_comp_le L c hU' hmaps hmix hN1 hp
  have e : Lη' (L p + c) x (L f) = ((Lη' (L p + c) x).comp L) f := rfl
  rw [e, ← Real.norm_eq_abs]
  exact ((Lη' (L p + c) x).comp L).le_opNorm f |>.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end L2Rep

end MLEJets.Bridge

/-! ### The derivatives of the residual are uniformly small -/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.DeriveSup MLEJets.DeriveRes MLEJets.HSAnalysis AsymptoticStats GaussianLean
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix.Norms.L2Operator

section Assembly

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]

/-- **The derivatives of the residual along the standard basis are uniformly small on every `K_T`**, `L²(C_h)` form
(as `der_small`): from the whitening `R.WhitensCov C.Sig V` (`R.η₀ = C.η₀`), the derivative property `C.IsDeriv`,
(F2) at `η₀`, (F1) on `𝒰ₙ × H` (`R.SpecOn`), (F4), (F5), the nuisance envelope `HW`, (E) on `𝒰ₙ × H`, the first-order
and mixed bounds of (N), `H` compact convex `∋ η₀` with an affine parametrization `L`, and the regularity side
conditions `RegEnv`, `BddOn`, `RegDer`, for **every** pair of derivative fields of the covariances within the `K_T`
((F3) holds for every `L²` representation). -/
theorem der_small_l2 {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hdv : C.IsDeriv) (h2 : R.HF2 {R.η₀})
    {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (h𝒰 : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hHc : Convex ℝ H)
    (hHk : IsCompact H) (hη₀H : C.η₀ ∈ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : R.SpecOn 𝒰 H c₁ C₁)
    (h4 : R.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d') (hw : R.HW w) (hreg : R.RegEnv w)
    (hbdd : R.BddOn 𝒰 H) (hN1 : R.HN1on w 𝒰 H) (hE : R.HE 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} (hmix : R.HNmixOn w 𝒰 H Lη) (hder : R.RegDer 𝒰 H Lη)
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
  have h0H : R.η₀ ∈ H := hη ▸ hη₀H
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hHk.isBounded
  have hDd : ∀ η ∈ H, ‖η - R.η₀‖ ≤ Db + ‖R.η₀‖ := fun η hη' =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη'])
  set Dd := Db + ‖R.η₀‖ with hDddef
  have hDd0 : 0 ≤ Dd := (norm_nonneg _).trans (hDd _ h0H)
  set Tb := |T| + 1 with hTb
  have hTb0 : 0 < Tb := by positivity
  obtain ⟨Kw, hKw0, hsb⟩ := R.symbol_bounds h𝒰 hball hHc h0H hDd h4 hw.1 hN1 hE hmix hTb0.le
  obtain ⟨Cn, hN1ev⟩ := hN1
  have hU' : UniqueDiffOn ℝ H' := uniqueDiffOn_convex hL.convex hL.interior_nonempty
  have hUc : UniqueDiffOn ℝ (cube q Tb) := uniqueDiffOn_cube hTb0
  have hmaps : ∀ p ∈ H', L p + C.η₀ ∈ H := fun p hp => hp
  have hw0 : ∀ x, 0 ≤ w x := fun x => (hw.1 x).1
  have hw1 : ∀ x, w x ≤ 1 := fun x => (hw.1 x).2
  -- bounded envelopes, as bounded symbols
  have hMb : ∀ᶠ n in atTop, ∃ BM, ∀ a, BddSymb (R.ν n) (R.M n a) BM := by
    filter_upwards [R.env_bound h4 hreg] with n hn
    obtain ⟨B, -, hB⟩ := hn
    exact ⟨B, fun a => ⟨hreg.2.2.1 n a, ae_of_all _ fun x => by
      rw [abs_of_nonneg (hB a x).1]; exact (hB a x).2⟩⟩
  have hMsum : ∀ᶠ n in atTop, ∃ BM, BddSymb (R.ν n) (fun x => ∑ a, R.M n a x) BM := by
    filter_upwards [hMb] with n hn
    obtain ⟨BM, hBM⟩ := hn
    refine ⟨q * BM, Finset.aestronglyMeasurable_fun_sum _ fun a _ => (hBM a).meas, ?_⟩
    filter_upwards [ae_all_iff.2 fun a => (hBM a).bound] with x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hx a).trans ?_)
    simp
  -- the derivative of the compression in `u`, at any `(u₀, η)` with `‖u₀‖ ≤ Tb`, `η ∈ H`
  have hEder : ∀ᶠ n in atTop, ∀ u₀ : Fin q → ℝ, ‖u₀‖ ≤ Tb → ∀ η ∈ H, ∀ i l,
      HasFDerivAt (fun u => R.Eη n u η i l) (l2MatDer (R.ν n) (R.φ n) (R.Dr n u₀ η) i l) u₀ := by
    filter_upwards [hball (Tb + 1), hE, hbdd, hder, hMb] with n hb hEn hbn hdn hMbn u₀ hu₀ η hηH i l
    obtain ⟨BM, hBM⟩ := hMbn
    have hs : Metric.ball (0 : Fin q → ℝ) (Tb + 1) ⊆ 𝒰 n := Metric.ball_subset_closedBall.trans hb
    have hu₀' : u₀ ∈ 𝒰 n := hs (mem_ball_zero_iff.2 (by linarith))
    obtain ⟨B0, hB0⟩ := hbn u₀ hu₀' η hηH
    exact R.hasFDerivAt_Eη_apply (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
      (fun u hu => hEn u (hs hu) η hηH) (fun u hu => (hbn u (hs hu) η hηH).choose_spec.meas) hB0
      (hdn u₀ hu₀' η hηH).1 hBM i l
  -- the entries of the `u`-derivative are the compressions of `∂ₐr`
  have hEapp : ∀ᶠ n in atTop, ∀ u₀ ∈ 𝒰 n, ∀ η ∈ H, ∀ a : Fin q,
      Matrix.of (fun i l => l2MatDer (R.ν n) (R.φ n) (R.Dr n u₀ η) i l (Pi.single a 1)) =
        l2Mat (R.ν n) (R.φ n) (R.dr n a u₀ η) := by
    filter_upwards [hE, hder, hMsum] with n hEn hdn hMn u₀ hu₀ η hηH a
    obtain ⟨BM, hBM⟩ := hMn
    ext i l
    rw [of_apply, l2MatDer_apply (R.ortho n) (hdn u₀ hu₀ η hηH).1 hBM
      (ae_of_all _ fun x => R.norm_Dr_le (hEn u₀ hu₀ η hηH) x)]
    rfl
  -- the consistency identity at `η₀`
  have hbeta : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * C.dSig n R.η₀ a * ((V n)⁻¹)ᵀ = R.D n a := by
    filter_upwards [hEder, hEapp, hball Tb] with n hEn hAn hb a
    have h0' : (0 : Fin q → ℝ) ∈ 𝒰 n := hb (Metric.mem_closedBall_self hTb0.le)
    have := derivConsistent_l2 (V n) (fun u => C.Sig n u R.η₀) (C.dSig n R.η₀ a) (fun u => R.Eη n u R.η₀)
      (fun i l => l2MatDer (R.ν n) (R.φ n) (R.Dr n 0 R.η₀) i l) a (fun u => (hW n).2.2 u R.η₀)
      (by simpa [hη] using hdv n R.η₀ a) (fun i l => hEn 0 (by simp; positivity) R.η₀ h0H i l)
    rw [this, hAn 0 h0' R.η₀ h0H a]; rfl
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
  have hu𝒰 : ∀ᶠ n in atTop, u n ∈ 𝒰 n ∧ (0 : Fin q → ℝ) ∈ 𝒰 n := (hball Tb).mono fun n hb =>
    ⟨hb (mem_closedBall_zero_iff.2 (hun n)), hb (Metric.mem_closedBall_self hTb0.le)⟩
  set E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => l2Mat (R.ν n) (R.φ n) (R.r n (u n) (η n)) with hEdef
  set E0 : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => l2Mat (R.ν n) (R.φ n) (R.r n 0 (η n)) with hE0def
  set B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => ∑ a, u n a • R.D n a with hBdef
  -- bounded measurable symbols along the sequence
  have hbu : ∀ᶠ n in atTop, ∃ B, BddSymb (R.ν n) (R.r n (u n) (η n)) B := by
    filter_upwards [hbdd, hu𝒰] with n hn hu; exact hn _ hu.1 _ (hηH n)
  have hb0 : ∀ᶠ n in atTop, ∃ B, BddSymb (R.ν n) (R.r n 0 (η n)) B := by
    filter_upwards [hbdd, hu𝒰] with n hn hu; exact hn _ hu.2 _ (hηH n)
  have hbdr : ∀ᶠ n in atTop, ∀ v ∈ 𝒰 n, ∀ e ∈ H, ∀ a, ∃ B, BddSymb (R.ν n) (R.dr n a v e) B := by
    filter_upwards [hE, hder, hMb] with n hEn hdn hMbn v hv e he a
    obtain ⟨BM, hBM⟩ := hMbn
    refine ⟨BM, (hdn v hv e he).1.apply_continuousLinearMap _, ?_⟩
    filter_upwards [(hBM a).bound] with x hx
    exact ((hEn v hv e he x).2.2.1 a).trans ((le_abs_self _).trans hx)
  -- spectral bounds
  have hspn : ∀ᶠ n in atTop, (IsUnit (1 + E n).det ∧ ‖(1 + E n)⁻¹‖ ≤ c₁⁻¹) ∧
      (IsUnit (1 + E0 n).det ∧ ‖(1 + E0 n)⁻¹‖ ≤ c₁⁻¹) := by
    filter_upwards [hspec, hu𝒰] with n hn hu
    exact ⟨⟨isUnit_det_one_add (l2Mat_isHermitian _ _) hc₁ fun i => (hn (u n) hu.1 (η n) (hηH n) i).1,
        norm_inv_one_add_le (l2Mat_isHermitian _ _) hc₁ fun i => (hn (u n) hu.1 (η n) (hηH n) i).1⟩,
      ⟨isUnit_det_one_add (l2Mat_isHermitian _ _) hc₁ fun i => (hn 0 hu.2 (η n) (hηH n) i).1,
        norm_inv_one_add_le (l2Mat_isHermitian _ _) hc₁ fun i => (hn 0 hu.2 (η n) (hηH n) i).1⟩⟩
  have hdet : ∀ᶠ n in atTop, IsUnit (1 + E n).det := hspn.mono fun n h => h.1.1
  have hdet0 : ∀ᶠ n in atTop, IsUnit (1 + E0 n).det := hspn.mono fun n h => h.2.1
  have hSb : OBdd (fun n => (1 + E n)⁻¹) := ⟨c₁⁻¹, hspn.mono fun n h => h.1.2⟩
  have hS0b : OBdd (fun n => (1 + E0 n)⁻¹) := ⟨c₁⁻¹, hspn.mono fun n h => h.2.2⟩
  -- symbol envelopes along the sequence
  have hsbn := hsb.mono fun n h => fun x => h (u n) (hun n) (η n) (hηH n) x
  have hM0 : ∀ n x, 0 ≤ ∑ a, R.M n a x := fun n x => Finset.sum_nonneg fun a _ => h4.1 n a x
  set Kmax := max Kw Tb
  have hEb : HBdd E := R.hBdd_l2Mat_of_env_ev h4 h5 hw hreg (hbu.mono fun n h => h.choose_spec.meas)
    (K := Kmax) (hsbn.mono fun n h x =>
    (h x).1.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hM0 n x))))
  have hE0b : HBdd E0 := R.hBdd_l2Mat_of_env_ev h4 h5 hw hreg (hb0.mono fun n h => h.choose_spec.meas)
    (K := Kmax) (hsbn.mono fun n h x =>
    (h x).2.1.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 _))
      (mul_nonneg ((hKw0).trans (le_max_left _ _)) (hM0 n x))))
  -- the score matrices
  have hDs : ∀ a, OSmall (fun n => R.D n a) := fun a => R.tendsto_norm_D h2 a
  have hbd0 : ∀ᶠ n in atTop, ∀ a, ∃ B, BddSymb (R.ν n) (R.dr n a 0 R.η₀) B := by
    filter_upwards [hbdr, hu𝒰] with n hn hu a; exact hn 0 hu.2 R.η₀ h0H a
  have hE00 : ∀ᶠ n in atTop, R.Ept n 0 R.η₀ := by
    filter_upwards [hE, hu𝒰] with n hn hu; exact hn 0 hu.2 R.η₀ h0H
  have hDb' : ∀ a, HBdd (fun n => R.D n a) := fun a =>
    R.hBdd_l2Mat_of_env_ev h4 h5 hw hreg (hbd0.mono fun n h => (h a).choose_spec.meas) (K := 1)
      (hE00.mono fun n h x => by
        have := (h x).2.2.1 a
        have hs : R.M n a x ≤ ∑ b, R.M n b x :=
          Finset.single_le_sum (f := fun b => R.M n b x) (fun b _ => h4.1 n b x) (Finset.mem_univ a)
        have := hw0 (R.ρ n x)
        show |R.Dr n 0 R.η₀ x (Pi.single a 1)| ≤ _
        nlinarith)
  have hB : OSmall B := by
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (Eventually.of_forall fun n => ?_)
      (by simpa using (tendsto_finsetSum Finset.univ fun a _ => hDs a).const_mul Tb)
    calc ‖B n‖ ≤ ∑ a, ‖u n a • R.D n a‖ := norm_sum_le _ _
      _ ≤ ∑ a, Tb * ‖R.D n a‖ := Finset.sum_le_sum fun a _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (u n) a).trans (hun n))
            (norm_nonneg _)
      _ = Tb * ∑ a, ‖R.D n a‖ := by rw [Finset.mul_sum]
  have hBeq : ∀ᶠ n in atTop, B n = l2Mat (R.ν n) (R.φ n) (fun x => ∑ a, u n a * R.dr n a 0 R.η₀ x) := by
    filter_upwards [hbd0] with n hn
    exact (l2Mat_lincomb (R.ortho n) (u n) (fun a => R.dr n a 0 R.η₀) (fun a => (hn a).choose)
      (fun a => (hn a).choose_spec)).symm
  have hBb : HBdd B := by
    refine HBdd.congr_ev (R.hBdd_l2Mat_of_env_ev h4 h5 hw hreg (g := fun n x => ∑ a, u n a * R.dr n a 0 R.η₀ x)
      (hbd0.mono fun n h => Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
        (h a).choose_spec.meas.const_mul _) (K := Tb)
      (hsbn.mono fun n h x => (h x).2.2.2.2.2.trans (le_add_of_nonneg_left
        (mul_nonneg hTb0.le (hw0 _))))) (hBeq.mono fun n h => h.symm)
  -- the `u`-derivatives of the symbols
  set Ea : Fin q → ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ :=
    fun a n => l2Mat (R.ν n) (R.φ n) (R.dr n a (u n) (η n)) with hEadef
  have hEa : ∀ a, HSmall (fun n => Ea a n - R.D n a) := fun a => by
    have := R.hSmall_l2Mat_of_env_ev h4 h5 hw hreg (K := max Tb Dd)
      (g := fun n x => R.dr n a (u n) (η n) x - R.dr n a 0 R.η₀ x)
      (by filter_upwards [hbdr, hu𝒰] with n hn hu
          exact ((hn _ hu.1 _ (hηH n) a).choose_spec.meas).sub (hn _ hu.2 _ h0H a).choose_spec.meas)
      (hsbn.mono fun n h x => by
        refine ((h x).2.2.1 a).trans ?_
        have h1 : Tb * (∑ b, R.M n b x) ^ 2 ≤ max Tb Dd * (∑ b, R.M n b x) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        have h2 : Dd * ((∑ b, R.M n b x) * w (R.ρ n x)) ≤ max Tb Dd * (∑ b, R.M n b x) * w (R.ρ n x) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hM0 n x) (hw0 _))
        linarith)
    refine this.congr ?_
    filter_upwards [hbdr, hu𝒰] with n hn hu
    exact l2Mat_sub (R.ortho n) (hn _ hu.1 _ (hηH n) a).choose_spec (hn _ hu.2 _ h0H a).choose_spec
  -- the second-order remainder `R = E - E₀ - B`
  have hR : HSmall (fun n => E n - E0 n - B n) := by
    have := R.hSmall_l2Mat_of_env_ev h4 h5 hw hreg (K := max (Tb * Dd) (Tb ^ 2 / 2))
      (g := fun n x => R.r n (u n) (η n) x - R.r n 0 (η n) x - ∑ a, u n a * R.dr n a 0 R.η₀ x)
      (by filter_upwards [hbu, hb0, hbd0] with n h1 h2 h3
          exact (h1.choose_spec.meas.sub h2.choose_spec.meas).sub
            (Finset.aestronglyMeasurable_fun_sum _ fun a _ => (h3 a).choose_spec.meas.const_mul _))
      (hsbn.mono fun n h x => by
        refine (h x).2.2.2.1.trans ?_
        have h1 : Tb * Dd * ((∑ a, R.M n a x) * w (R.ρ n x)) ≤
            max (Tb * Dd) (Tb ^ 2 / 2) * (∑ a, R.M n a x) * w (R.ρ n x) := by
          rw [mul_assoc (max _ _)]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (hM0 n x) (hw0 _))
        have h2 : Tb ^ 2 * (∑ a, R.M n a x) ^ 2 / 2 ≤ max (Tb * Dd) (Tb ^ 2 / 2) * (∑ a, R.M n a x) ^ 2 := by
          have := mul_le_mul_of_nonneg_right (le_max_right (Tb * Dd) (Tb ^ 2 / 2)) (sq_nonneg (∑ a, R.M n a x))
          calc Tb ^ 2 * (∑ a, R.M n a x) ^ 2 / 2 = Tb ^ 2 / 2 * (∑ a, R.M n a x) ^ 2 := by ring
            _ ≤ _ := this
        linarith)
    refine this.congr ?_
    filter_upwards [hbu, hb0, hbd0, hBeq] with n h1 h2 h3 h4'
    obtain ⟨B1, hB1⟩ := h1
    obtain ⟨B2, hB2⟩ := h2
    have hsub : BddSymb (R.ν n) (fun x => R.r n (u n) (η n) x - R.r n 0 (η n) x) (B1 + B2) :=
      ⟨hB1.meas.sub hB2.meas, by
        filter_upwards [hB1.bound, hB2.bound] with x hx1 hx2
        exact (abs_sub _ _).trans (add_le_add hx1 hx2)⟩
    rw [l2Mat_sub_lincomb (R.ortho n) hsub (u n) (fun a => R.dr n a 0 R.η₀) (fun a => (h3 a).choose)
      (fun a => (h3 a).choose_spec), l2Mat_sub (R.ortho n) hB1 hB2]
    rfl
  -- `tr(Dₐ E₀) → 0` (split)
  have hDE : ∀ a, Tendsto (fun n => (R.D n a * E0 n).trace) atTop (𝓝 0) := fun a =>
    R.tendsto_trace_mul_l2Mat_of_wenv_ev h5 hw hreg.1 (g := fun n => R.r n 0 (η n))
      (hb0.mono fun n h => h.choose_spec.meas) (K := Kw) (hsbn.mono fun n h x => (h x).2.1) (hDs a) (hDb' a)
  -- whitening data, for all `n`
  have hVV : ∀ n, V n * (V n)ᵀ = C'.Sig n 0 C'.η₀ := fun n => by
    rw [(hW n).2.1, hη]; show C.Sig n 0 C.η₀ = C.Sig n 0 (L 0 + C.η₀); simp
  have hu1 : ∀ n, C'.Sig n (ws n).1 (ws n).2 = V n * (1 + E n) * (V n)ᵀ := fun n =>
    eq_conj_of_inv (hW n).1 ((hW n).2.2 (u n) (η n))
  have hu0 : ∀ n, C'.Sig n 0 (ws n).2 = V n * (1 + E0 n) * (V n)ᵀ := fun n =>
    eq_conj_of_inv (hW n).1 ((hW n).2.2 0 (η n))
  have hDw : ∀ᶠ n in atTop, ∀ a, C'.dSig n C'.η₀ a = V n * R.D n a * (V n)ᵀ := by
    filter_upwards [hbeta] with n hbn a
    show C.dSig n (L 0 + C.η₀) a = _
    rw [map_zero, zero_add, ← hη]; exact eq_conj_of_inv (hW n).1 (hbn a)
  rcases i with a | k
  · -- the `u`-directions
    have hid : ∀ᶠ n in atTop,
        (dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r (Sum.inl a)) *
          dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r (Sum.inl a))).trace =
          (((1 + E n)⁻¹ * Ea a n * (1 + E n)⁻¹ - R.D n a) * ((1 + E n)⁻¹ * Ea a n * (1 + E n)⁻¹ - R.D n a)).trace ∧
        resC' C' S' S0' n (ws n) (stdBasis q r (Sum.inl a)) =
          -(1 / 2) * ((1 + E n)⁻¹ * Ea a n * (1 + E n)⁻¹ * E n).trace + (1 / 2) * (R.D n a * B n).trace := by
      filter_upwards [hS Tb, hu𝒰, hEder, hEapp, hDw, hdet] with n hSn hu hEdn hAn hDn hdn
      obtain ⟨h1, h2, -, -, -, -⟩ := hSn
      have hSd : dirMat (S' n (ws n)) ((Pi.single a 1 : Fin q → ℝ), (0 : EuclideanSpace ℝ (Fin r))) =
          V n * Ea a n * (V n)ᵀ := by
        rw [ident_u_gen (V n) (fun x => C'.Sig n x.1 x.2) (fun v => R.Eη n v (η n)) (hwsTb n)
          (hUc _ (hwsTb n).1) (S' n (ws n)) (h1 (ws n) (hwsTb n)) (fun v => eq_conj_of_inv (hW n).1
            ((hW n).2.2 v (η n))) _ (fun i l => hEdn (u n) (hun n) (η n) (hηH n) i l),
          hAn (u n) hu.1 (η n) (hηH n) a]
      have hSd0 := ident_u0 (C := C) (V := V) L C.η₀ (hwsTb n) (hUc _ (hwsTb n).1) (S0' n (ws n))
        (h2 (ws n) (hwsTb n)) a
      have hV := (hW n).1
      rw [stdBasis_inl]
      constructor
      · simp only [resM']
        rw [white_dirMat C' n hV (hVV n) (hu1 n) (hu0 n) hDn _ _ _ hSd hSd0]
        congr 2 <;> simp [Pi.single_apply] <;> rfl
      · simp only [resC']
        rw [white_resConstDer C' n hV (hVV n) (hu1 n) (hu0 n) _ _ _ hSd hSd0, quadDerW_inl]
        have hq : ∑ i, (ws n).1 i * C'.info n C'.η₀ i a + ∑ j, C'.info n C'.η₀ a j * (ws n).1 j =
            (R.D n a * B n).trace := by
          simp only [white_info C' n hV (hVV n) hDn, hBdef, Matrix.mul_sum, trace_sum, Matrix.mul_smul,
            trace_smul, smul_eq_mul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [trace_mul_comm (R.D n j) (R.D n a)]; ring
        have hsh := trace_shift_eq (B := Ea a n) hdn
        rw [hq]
        simp only [Matrix.mul_zero, Matrix.zero_mul, trace_zero]
        linarith
    exact ⟨(core_uMat hdet hSb hEb (hDs a) (hEa a)).trace_sq.congr' (hid.mono fun n h => h.1.symm),
      (core_uConst hdet hSb hEb (hDs a) (hDb' a) (hEa a) hR (hDE a)).congr' (hid.mono fun n h => h.2.symm)⟩
  · -- the nuisance directions
    set fk : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single k 1 with hfk
    set xk : N := L fk with hxk
    -- (N), first order, at every point: derivatives of norm `≤ |Cn| w(ρ)`
    have hN1x : ∀ᶠ n in atTop, ∀ v ∈ 𝒰 n, ∀ x, ∃ L1 : N → N →L[ℝ] ℝ, ∀ e ∈ H,
        HasFDerivWithinAt (fun e => R.r n v e x) (L1 e) H e ∧ ‖L1 e‖ ≤ |Cn| * w (R.ρ n x) := by
      filter_upwards [hN1ev] with n hn v hv x
      obtain ⟨L1, hL1⟩ := hn v hv x
      exact ⟨L1, fun e he => ⟨(hL1 e he).1, (hL1 e he).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 _))⟩⟩
    have hN1c : ∀ᶠ n in atTop, ∀ v ∈ 𝒰 n, ∀ x, ∃ L1 : N → N →L[ℝ] ℝ, ∀ e ∈ H,
        HasFDerivWithinAt (fun e => R.r n v e x) (L1 e) H e ∧ ‖L1 e‖ ≤ |Cn| := by
      filter_upwards [hN1x] with n hn v hv x
      obtain ⟨L1, hL1⟩ := hn v hv x
      exact ⟨L1, fun e he => ⟨(hL1 e he).1, (hL1 e he).2.trans
        (mul_le_of_le_one_right (abs_nonneg _) (hw1 _))⟩⟩
    -- the nuisance compressions
    set Eh : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ :=
      fun n => l2Mat (R.ν n) (R.φ n) (fun x => Lη n (u n) (η n) x xk) with hEhdef
    set E0h : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ :=
      fun n => l2Mat (R.ν n) (R.φ n) (fun x => Lη n 0 (η n) x xk) with hE0hdef
    have hLb : ∀ᶠ n in atTop, ∀ v ∈ 𝒰 n,
        BddSymb (R.ν n) (fun x => Lη n v (η n) x xk) (|Cn| * ‖L‖ * ‖fk‖) := by
      filter_upwards [hmix, hN1c, hder] with n hmn hNn hdn v hv
      refine ⟨(hdn v hv _ (hηH n)).2.apply_continuousLinearMap _, ae_of_all _ fun x => ?_⟩
      exact R.abs_Lη_apply_le L C.η₀ hU' hmaps (fun e he => (hmn v hv e he x).1) (hNn v hv x) (hws n).2 fk
    have hEh : HSmall (fun n => Eh n - E0h n) := by
      have := R.hSmall_l2Mat_of_env_ev h4 h5 hw hreg (K := Tb * ‖xk‖)
        (g := fun n x => Lη n (u n) (η n) x xk - Lη n 0 (η n) x xk)
        (by filter_upwards [hLb, hu𝒰] with n hn hu; exact (hn _ hu.1).meas.sub (hn _ hu.2).meas)
        (hsbn.mono fun n h x => by
          refine ((h x).2.2.2.2.1 xk).trans ?_
          have : 0 ≤ Tb * ‖xk‖ * (∑ a, R.M n a x) ^ 2 := by have := hM0 n x; positivity
          nlinarith)
      refine this.congr ?_
      filter_upwards [hLb, hu𝒰] with n hn hu
      exact l2Mat_sub (R.ortho n) (hn _ hu.1) (hn _ hu.2)
    set Kh := |Cn| * (‖L‖ * ‖fk‖) with hKh
    have hKh0 : 0 ≤ Kh := by positivity
    have henv : ∀ᶠ n in atTop, ∀ x, |Lη n 0 (η n) x xk| ≤ Kh * w (R.ρ n x) := by
      filter_upwards [hmix, hN1x, hu𝒰] with n hmn hNn hu x
      have := R.abs_Lη_apply_le L C.η₀ hU' hmaps (fun e he => (hmn 0 hu.2 e he x).1) (hNn 0 hu.2 x) (hws n).2 fk
      refine this.trans (le_of_eq ?_)
      rw [hKh]; ring
    have hE0hb : HBdd E0h := R.hBdd_l2Mat_of_env_ev h4 h5 hw hreg
      (by filter_upwards [hLb, hu𝒰] with n hn hu; exact (hn _ hu.2).meas) (K := Kh)
      (henv.mono fun n h x => (h x).trans (le_add_of_nonneg_right (mul_nonneg hKh0 (hM0 n x))))
    have hsplit : ∀ A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ, OSmall A → HBdd A →
        Tendsto (fun n => (A n * E0h n).trace) atTop (𝓝 0) := fun A hA hAb =>
      R.tendsto_trace_mul_l2Mat_of_wenv_ev h5 hw hreg.1 (g := fun n x => Lη n 0 (η n) x xk)
        (by filter_upwards [hLb, hu𝒰] with n hn hu; exact (hn _ hu.2).meas) henv hA hAb
    -- identification of the nuisance derivatives
    have hidp : ∀ᶠ n in atTop, ∀ v ∈ 𝒰 n,
        Matrix.of (fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Lη n v (L (ws n).2 + C.η₀) x).comp L) i l fk) =
          l2Mat (R.ν n) (R.φ n) (fun x => Lη n v (η n) x xk) := by
      filter_upwards [hmix, hN1c, hder] with n hmn hNn hdn v hv
      ext i l
      have hm : AEStronglyMeasurable (fun x => (Lη n v (L (ws n).2 + C.η₀) x).comp L) (R.ν n) :=
        (continuous_id.clm_comp continuous_const : Continuous fun T : N →L[ℝ] ℝ => T.comp L)
          |>.comp_aestronglyMeasurable (hdn v hv _ (hηH n)).2
      rw [of_apply, l2MatDer_apply (R.ortho n) hm (L2Rep.bddSymb_const _ (|Cn| * ‖L‖))
        (ae_of_all _ fun x => R.norm_Lη_comp_le L C.η₀ hU' hmaps (fun e he => (hmn v hv e he x).1)
          (hNn v hv x) (hws n).2)]
      rfl
    have hderp : ∀ᶠ n in atTop, ∀ v ∈ 𝒰 n, ∀ i l,
        HasFDerivWithinAt (fun p => R.Eη n v (L p + C.η₀) i l)
          (l2MatDer (R.ν n) (R.φ n) (fun x => (Lη n v (L (ws n).2 + C.η₀) x).comp L) i l) H' (ws n).2 := by
      filter_upwards [hmix, hN1c, hbdd, hder] with n hmn hNn hbn hdn v hv i l
      exact R.entry_hasDeriv_p L C.η₀ hL.convex hU' hmaps (fun e he x => (hmn v hv e he x).1)
        (hNn v hv) (hbn v hv) (fun e he => (hdn v hv e he).2) (hws n).2 i l
    have hid : ∀ᶠ n in atTop,
        (dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r (Sum.inr k)) *
          dirMat (resM' C' S' S0' n (ws n)) (stdBasis q r (Sum.inr k))).trace =
          (((1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ - (1 + E0 n)⁻¹ * E0h n * (1 + E0 n)⁻¹) *
            ((1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ - (1 + E0 n)⁻¹ * E0h n * (1 + E0 n)⁻¹)).trace ∧
        resC' C' S' S0' n (ws n) (stdBasis q r (Sum.inr k)) =
          -(1 / 2) * ((1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ * E n).trace +
            (1 / 2) * ((1 + E0 n)⁻¹ * E0h n * (1 + E0 n)⁻¹ * E0 n).trace := by
      filter_upwards [hS Tb, hu𝒰, hidp, hderp, hDw, hdet, hdet0] with n hSn hu hidn hdern hDn hdn hdn0
      obtain ⟨h1, h2, -, -, -, -⟩ := hSn
      have hSd : dirMat (S' n (ws n)) ((0 : Fin q → ℝ), fk) = V n * Eh n * (V n)ᵀ := by
        rw [ident_p_gen (V n) (fun x => C'.Sig n x.1 x.2) (fun p => R.Eη n (u n) (L p + C.η₀)) (hwsTb n)
          (hU' _ (hwsTb n).2) (S' n (ws n)) (h1 (ws n) (hwsTb n)) (fun p => eq_conj_of_inv (hW n).1
            ((hW n).2.2 (u n) (L p + C.η₀))) _ (hdern (u n) hu.1) fk, hidn (u n) hu.1]
      have hSd0 : dirMat (S0' n (ws n)) ((0 : Fin q → ℝ), fk) = V n * E0h n * (V n)ᵀ := by
        rw [ident_p_gen (V n) (fun x => C'.Sig n 0 x.2) (fun p => R.Eη n 0 (L p + C.η₀)) (hwsTb n)
          (hU' _ (hwsTb n).2) (S0' n (ws n)) (h2 (ws n) (hwsTb n)) (fun p => eq_conj_of_inv (hW n).1
            ((hW n).2.2 0 (L p + C.η₀))) _ (hdern 0 hu.2) fk, hidn 0 hu.2]
      have hV := (hW n).1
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

end Assembly

end MLEJets.Bridge
