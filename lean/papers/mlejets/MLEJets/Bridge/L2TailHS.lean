import MLEJets.Bridge.L2SupMat
import MLEJets.DeriveP23Tail

/-!
# Step 2 of the proof of (d) in Hilbert–Schmidt growth form, `L²(C_h)` form

Mirror of `lkTailHS_fin` (`MLEJets.DeriveP23Tail`) for the paper's representation `V ⊂ L²(νₙ)` (`L2Rep`). In the
affine parameter `ψ(p) = L p + η₀` of `H`, the whitened covariance of `C' = C.comp ψ 0` is
`S(u,p) = Q(I + ΠR_{u,ψ p}Π)Qᵀ`, `Q = Σ₀^{-1/2}Vₙ` orthogonal, so the chaos matrix `N = I - S⁻¹` is `C¹` on every
convex `K` mapped into `𝒰ₙ × H` (derivatives of the compressions under the integral, `L2Rep.entry_hasDeriv`), with
`∂ᵥN = S⁻¹Q(Π(Dv)Π)QᵀS⁻¹`. Under (F1), `‖N‖²_HS ≤ c₁⁻²∫r²Π dν` and `‖∂ᵥN‖²_HS ≤ c₁⁻⁴∫(Dv)²Π dν` (Bessel), and the
symbol bounds `|r_{u,η}| ≤ Kw(ρ) + ‖u‖∑Mₐ`, `|Dv| ≤ ‖v‖∑Mₐ + ‖v‖|C|‖L‖w(ρ)` with (F4) and `∫w(ρ)²Π ≤ C_w`
(`L2Rep.int_wsq_le`) give the Hilbert–Schmidt growth of `TailHSBody`.

* `L2Rep.St_comp_eq`: `S'(u,p) = Q(I + ΠR_{u,ψ p}Π)Qᵀ`;
* `L2Rep.matDeriv_conj`: the derivative of `w ↦ W(I + ΠR_{g(w)}Π)Wᵀ` within a convex `K`;
* `trace_chaosMat_sq_le_l2`, `trace_dirMat_sq_le_l2`: the Hilbert–Schmidt bounds;
* `L2Rep.int_sumM_sq_le`, `L2Rep.int_r_sq_le`: the integrated symbol bounds;
* `lkTailHS_l2`: **`TailHSBody C U H₁`** from the `L²` hypotheses.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
open AsymptoticStats (dirMat MatC1On)
open MLEJets.HSAnalysis AsymptoticStats MLEJets.DeriveSup MLEJets.DeriveRes
open scoped ENNReal Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]

/-- `dirMat` of the derivative fields `∑ᵢₗ Wₐᵢ Wᵦₗ E'ᵢₗ` is `W (E'ᵢₗ v)ᵢₗ Wᵀ`. -/
lemma dirMat_sDer2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (E' : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) :
    dirMat (sDer2 W E') v = W * Matrix.of (fun i l => E' i l v) * Wᵀ := by
  ext a b
  rw [conj_apply']
  simp [dirMat, sDer2]

namespace L2Rep

variable {R : L2Rep q N m X}

/-- **The whitened covariance in the affine parameter**: `S'(u,p) = Q(I + ΠR_{u,ψ p}Π)Qᵀ`, `Q = Σ₀^{-1/2}Vₙ`. -/
lemma St_comp_eq {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov C.Sig V)
    (hη : R.η₀ = C.η₀) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : P →L[ℝ] N) (n : ℕ) (u : Fin q → ℝ) (p : P) :
    (C.comp (fun p => L p + C.η₀) 0).St n u p = cj (C.wh n C.η₀ * V n) (1 + R.Eη n u (L p + C.η₀)) := by
  have hψ : (fun p : P => L p + C.η₀) 0 = C.η₀ := by simp
  have e1 : (C.comp (fun p => L p + C.η₀) 0).St n u p = C.St n u (L p + C.η₀) := by
    unfold CovData.St; rw [C.comp_wh_base (fun p : P => L p + C.η₀) hψ]; rfl
  obtain ⟨hQ, hE⟩ := C.Ef_eq_cj_l2 hW hη n u (L p + C.η₀)
  rw [e1, C.St_eq, hE, cj_add, cj_one hQ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {𝒰 : Set (Fin q → ℝ)} {H : Set N}
  {Dj : (Fin q → ℝ) × N → X → ((Fin q → ℝ) × N) →L[ℝ] ℝ} {B : ℝ}

/-- **Derivative of `w ↦ W(I + ΠR_{g(w)}Π)Wᵀ` within a convex `K`** (entrywise, under the integral). -/
lemma matDeriv_conj (W : Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hd : ∀ x, ∀ w ∈ 𝒰 ×ˢ H, HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x) (Dj w x) (𝒰 ×ˢ H) w)
    (hm : ∀ w ∈ 𝒰 ×ˢ H, AEStronglyMeasurable (Dj w) (R.ν n)) (hb : ∀ x, ∀ w ∈ 𝒰 ×ˢ H, ‖Dj w x‖ ≤ B)
    (hbdd : ∀ u ∈ 𝒰, ∀ η ∈ H, ∃ B, BddSymb (R.ν n) (R.r n u η) B)
    {K : Set E} (hK : Convex ℝ K) (g : E → (Fin q → ℝ) × N) (G : E →L[ℝ] (Fin q → ℝ) × N)
    (hg : ∀ w, HasFDerivAt g G w) (hmap : MapsTo g K (𝒰 ×ˢ H)) {w : E} (hw : w ∈ K) :
    MatDerivWithin (fun w => W * (1 + l2Mat (R.ν n) (R.φ n) (R.r n (g w).1 (g w).2)) * Wᵀ)
      (sDer2 W fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj (g w) x).comp G) i l) K w := by
  intro a b
  have e : (fun w => (W * (1 + l2Mat (R.ν n) (R.φ n) (R.r n (g w).1 (g w).2)) * Wᵀ) a b) =
      fun w => (W * Wᵀ) a b + ∑ i, ∑ l, (W a i * W b l) * l2Mat (R.ν n) (R.φ n) (R.r n (g w).1 (g w).2) i l :=
    funext fun w => conj_one_add_apply _ _ a b
  rw [e]
  exact (HasFDerivWithinAt.fun_sum fun i _ => HasFDerivWithinAt.fun_sum fun l _ =>
    (entry_hasDeriv hd hm hb hbdd hK g G hg hmap hw i l).const_mul _).const_add _
      |>.congr_fderiv (by simp [sDer2])

/-- Continuity of the derivative fields `sDer2 W …` on `K`. -/
lemma contOn_sDer2 (W : Matrix (Fin (m n)) (Fin (m n)) ℝ) (hc : ∀ x, ContinuousOn (fun w => Dj w x) (𝒰 ×ˢ H))
    (hm : ∀ w ∈ 𝒰 ×ˢ H, AEStronglyMeasurable (Dj w) (R.ν n)) (hb : ∀ x, ∀ w ∈ 𝒰 ×ˢ H, ‖Dj w x‖ ≤ B)
    {K : Set E} (g : E → (Fin q → ℝ) × N) (hgc : Continuous g) (G : E →L[ℝ] (Fin q → ℝ) × N)
    (hmap : MapsTo g K (𝒰 ×ˢ H)) (a b : Fin (m n)) :
    ContinuousOn (fun w => sDer2 W (fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj (g w) x).comp G) i l) a b)
      K := by
  simp only [sDer2]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
    contOn_const_smul_clm (entry_contOn hc hm hb g hgc G hmap i l) _

end L2Rep

/-! ### Hilbert–Schmidt bounds of the chaos matrix -/

section Bounds

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **`tr N² ≤ c₁⁻² ‖G‖²_HS`** for `S = Q(I + G)Qᵀ` (`G` symmetric, eigenvalues of `I + G` at least `c₁ > 0`). -/
theorem trace_chaosMat_sq_le_gen {C' : CovData m q P} {n : ℕ} {u : Fin q → ℝ} {p : P}
    {Q G : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hQ : IsOrth Q) (hGs : G.IsHermitian) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + hGs.eigenvalues i) (hS : C'.St n u p = cj Q (1 + G)) :
    (C'.chaosMat n u p * C'.chaosMat n u p).trace ≤ c₁⁻¹ ^ 2 * hs2 G := by
  have hGt : Gᵀ = G := hGs
  have hU := isUnit_det_one_add hGs hc₁ hsp
  have hY : 1 - (1 + G)⁻¹ = G * (1 + G)⁻¹ := by
    have h1 : (1 + G) * (1 + G)⁻¹ = 1 := mul_nonsing_inv _ hU
    rw [Matrix.add_mul, Matrix.one_mul] at h1
    rw [sub_eq_iff_eq_add, add_comm]; exact h1.symm
  have hN : C'.chaosMat n u p = cj Q (G * (1 + G)⁻¹) := by
    rw [chaosMat_eq_one_sub_inv, hS, cj_inv hQ, ← cj_one hQ, ← cj_sub, cj_one hQ, hY]
  have hYs : (G * (1 + G)⁻¹)ᵀ = G * (1 + G)⁻¹ := by
    rw [← hY, Matrix.transpose_sub, Matrix.transpose_one, inv_one_add_transpose hGt]
  have hn := norm_inv_one_add_le hGs hc₁ hsp
  rw [hN, trace_mul_self_cj hQ, ← hs2_of_symm hYs]
  calc hs2 (G * (1 + G)⁻¹) ≤ hs2 G * ‖(1 + G)⁻¹‖ ^ 2 := hs2_mul_right _ _
    _ ≤ hs2 G * c₁⁻¹ ^ 2 := by gcongr; exact hs2_nonneg G
    _ = c₁⁻¹ ^ 2 * hs2 G := mul_comm _ _

/-- **`tr (S⁻¹(QAQᵀ)S⁻¹)² ≤ c₁⁻⁴ ‖A‖²_HS`** for `S = Q(I + G)Qᵀ` and `A` symmetric. -/
theorem trace_sandwich_sq_le_gen {k : ℕ} {S Q G A : Matrix (Fin k) (Fin k) ℝ} (hQ : IsOrth Q)
    (hGs : G.IsHermitian) (hAs : Aᵀ = A) {c₁ : ℝ} (hc₁ : 0 < c₁) (hsp : ∀ i, c₁ ≤ 1 + hGs.eigenvalues i)
    (hS : S = cj Q (1 + G)) :
    ((S⁻¹ * cj Q A * S⁻¹) * (S⁻¹ * cj Q A * S⁻¹)).trace ≤ c₁⁻¹ ^ 4 * hs2 A := by
  have hGt : Gᵀ = G := hGs
  set Y := (1 + G)⁻¹ with hYdef
  have hYs : Yᵀ = Y := inv_one_add_transpose hGt
  have hD : S⁻¹ * cj Q A * S⁻¹ = cj Q (Y * A * Y) := by
    rw [hS, cj_inv hQ, cj_mul hQ, cj_mul hQ]
  have hn : ‖Y‖ ≤ c₁⁻¹ := norm_inv_one_add_le hGs hc₁ hsp
  rw [hD, trace_mul_self_cj hQ, ← hs2_of_symm (sandwich_transpose hYs hAs)]
  have hY0 : 0 ≤ ‖Y‖ := norm_nonneg _
  calc hs2 (Y * A * Y) ≤ ‖Y‖ ^ 2 * hs2 (A * Y) := by
        rw [Matrix.mul_assoc]; exact hs2_mul_left _ _
    _ ≤ ‖Y‖ ^ 2 * (hs2 A * ‖Y‖ ^ 2) := by gcongr; exact hs2_mul_right _ _
    _ = ‖Y‖ ^ 4 * hs2 A := by ring
    _ ≤ c₁⁻¹ ^ 4 * hs2 A := mul_le_mul (pow_le_pow_left₀ hY0 hn 4) le_rfl (hs2_nonneg A) (by positivity)

end Bounds

/-! ### Integrated symbol bounds -/

namespace L2Rep

variable (R : L2Rep q N m X)

/-- `BddSymb` of a square. -/
lemma bddSymb_sq {n : ℕ} {a : X → ℝ} {A : ℝ} (ha : BddSymb (R.ν n) a A) :
    BddSymb (R.ν n) (fun x => a x ^ 2) (A ^ 2) :=
  ⟨ha.meas.pow 2, ha.bound.mono fun x hx => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2⟩

/-- **`∫g²Π ≤ 2∫a²Π + 2∫b²Π`** when `|g| ≤ a + b` with `a`, `b` bounded measurable. -/
lemma int_sq_le_of_abs_le {n : ℕ} {g a b : X → ℝ} {A Bb : ℝ} (ha : BddSymb (R.ν n) a A)
    (hb : BddSymb (R.ν n) b Bb) (hg : ∀ x, |g x| ≤ a x + b x) :
    ∫ x, g x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤
      2 * ∫ x, a x ^ 2 * chrW (R.φ n) x ∂R.ν n + 2 * ∫ x, b x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
  have ia := integrable_bdd_mul_chrW (R.ortho n) (R.bddSymb_sq ha)
  have ib := integrable_bdd_mul_chrW (R.ortho n) (R.bddSymb_sq hb)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ia.const_mul 2) (ib.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))
    ((ia.const_mul 2).add (ib.const_mul 2)) (ae_of_all _ fun x => ?_)
  have h1 : g x ^ 2 ≤ (a x + b x) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
  have h2 : (a x + b x) ^ 2 ≤ 2 * a x ^ 2 + 2 * b x ^ 2 := by nlinarith [sq_nonneg (a x - b x)]
  have hc := chrW_nonneg (R.φ n) x
  show g x ^ 2 * chrW (R.φ n) x ≤ 2 * (a x ^ 2 * chrW (R.φ n) x) + 2 * (b x ^ 2 * chrW (R.φ n) x)
  nlinarith

/-- `∫(c·h)²Π = c²∫h²Π`. -/
lemma int_const_mul_sq (n : ℕ) (c : ℝ) (h : X → ℝ) :
    ∫ x, (c * h x) ^ 2 * chrW (R.φ n) x ∂R.ν n = c ^ 2 * ∫ x, h x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- **`∫(∑ₐMₐ)²Π ≤ q(qC_M)`** ((F4), envelopes bounded). -/
lemma int_sumM_sq_le {w : ℝ → ℝ} (h4 : R.HF4) (hreg : R.RegEnv w) :
    ∃ Qm, 0 ≤ Qm ∧ ∀ᶠ n in atTop, ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm := by
  obtain ⟨CM, hCM⟩ := h4.2.1
  refine ⟨q * (q * |CM|), by positivity, ?_⟩
  filter_upwards [hCM, R.env_bound h4 hreg] with n hCMn hBn
  obtain ⟨B, hB0, hB⟩ := hBn
  have iM : ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) := fun a =>
    integrable_bdd_mul_chrW (R.ortho n) (R.bdd_M_pow hreg hB a 2)
  calc ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, (q : ℝ) * ∑ a, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))
          ((integrable_finsetSum _ fun a _ => iM a).const_mul _) (ae_of_all _ fun x => ?_)
        have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun a => R.M n a x)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        have := mul_le_mul_of_nonneg_right h (chrW_nonneg (R.φ n) x)
        calc _ ≤ _ := this
          _ = _ := by rw [mul_assoc, Finset.sum_mul]
    _ = q * ∑ a, ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ => iM a]
    _ ≤ q * ∑ _a : Fin q, |CM| := by
        gcongr with a; exact (hCMn a).trans (le_abs_self _)
    _ = q * (q * |CM|) := by simp

end L2Rep

namespace L2Rep

/-- **Partial derivatives of a symbol at one frequency, in the affine parameter** (as `abs_der_le`, through the
one-frequency representation `R.atPt x` composed with `ψ`): `|D v| ≤ ‖v₁‖∑ₐMₐ(x) + ‖Lf ∘ L‖‖v₂‖`. -/
lemma abs_der_apply_le (R : L2Rep q N m X) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : P →L[ℝ] N)
    {c : N} (hψ : L 0 + c = R.η₀) {n : ℕ} {𝒰 : Set (Fin q → ℝ)} {H : Set N} {H' : Set P} (h𝒰 : Convex ℝ 𝒰)
    (hUi : (interior 𝒰).Nonempty) (hH' : Convex ℝ H') (hH'i : (interior H').Nonempty)
    (hmaps : ∀ p ∈ H', L p + c ∈ H) {z : (Fin q → ℝ) × P} (hz : z ∈ 𝒰 ×ˢ H') {x : X}
    {D : ((Fin q → ℝ) × P) →L[ℝ] ℝ}
    (hD : HasFDerivWithinAt (fun z' : (Fin q → ℝ) × P => R.r n z'.1 (L z'.2 + c) x) D (𝒰 ×ˢ H') z)
    (hE : R.Ept n z.1 (L z.2 + c)) {Lf : N →L[ℝ] ℝ}
    (hLf : HasFDerivWithinAt (fun e => R.r n z.1 e x) Lf H (L z.2 + c)) (v : (Fin q → ℝ) × P) :
    |D v| ≤ ‖v.1‖ * ∑ a, R.M n a x + ‖Lf.comp L‖ * ‖v.2‖ := by
  have hcomp : HasFDerivWithinAt (fun p => R.r n z.1 (L p + c) x) (Lf.comp L) H' z.2 :=
    HasFDerivWithinAt.comp (g := fun e => R.r n z.1 e x) (f := fun p => L p + c) z.2 hLf
      (L.hasFDerivAt.add_const c).hasFDerivWithinAt hmaps
  exact abs_der_le (DeriveSup.finComp (R.atPt x) (fun p => L p + c) 0 hψ) h𝒰 hUi hH' hH'i hz.1 hz.2
    (j := ⟨0, Nat.one_pos⟩) hD (fun _ => hE x) hcomp v

end L2Rep

/-! ### `TailHSBody` from the `L²` hypotheses -/

section Main

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

set_option maxHeartbeats 1000000 in
/-- **`TailHSBody` from the `L²` hypotheses** (as `lkTailHS_fin`, with the paper's `L²(C_h)` representation): the
whitening `R.WhitensCov C.Sig V` (`R.η₀ = C.η₀`); (P): `𝒰ₙ` convex containing the balls and the cube hull of `Uₙ`,
`H` compact convex with `η₀ ∈ H`, `H₁ ⊆ H`; (F1) on `𝒰ₙ × H` (`R.SpecOn`), (F4), (F5), `HW`, (N) (first order),
(E) and the joint `C¹` of the symbols on `𝒰ₙ × H`, with the regularity side conditions `RegEnv`, `BddOn` ((F3) holds
for every `L²` representation). -/
theorem lkTailHS_l2 {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (h𝒰c : ∀ n, Convex ℝ (𝒰 n)) (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) (hHk : IsCompact H) (hHc : Convex ℝ H) (hC0 : C.η₀ ∈ H)
    (hH₁ : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : R.SpecOn 𝒰 H c₁ C₁) (h4 : R.HF4)
    {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d') (hw : R.HW w) (hreg : R.RegEnv w) (hbdd : R.BddOn 𝒰 H)
    (hN1 : R.HN1on w 𝒰 H) (hE : R.HE 𝒰 H) (hC1 : R.HC1on 𝒰 H) :
    TailHSBody C U H₁ := by
  classical
  have h0H : R.η₀ ∈ H := hη ▸ hC0
  obtain ⟨r, L, hL⟩ := exists_affParam hHc hHk hC0
  set P := EuclideanSpace ℝ (Fin r)
  set H' : Set P := {p | L p + C.η₀ ∈ H} with hH'
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  -- the derivative fields of the symbols, chosen for every large `n`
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
  set g : (Fin q → ℝ) × P → (Fin q → ℝ) × N := fun x => (x.1, L x.2 + C.η₀) with hgdef
  set G := (ContinuousLinearMap.fst ℝ (Fin q → ℝ) P).prod (L.comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) P))
  have hg : ∀ x, HasFDerivAt g G x := hasFDerivAt_affProd L C.η₀
  have hgc : Continuous g := continuous_fst.prodMk ((L.continuous.comp continuous_snd).add continuous_const)
  set Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => C.wh n C.η₀ * V n with hQdef
  have hQ : ∀ n, IsOrth (Q n) := fun n => (C.Ef_eq_cj_l2 hW hη n 0 C.η₀).1
  set stD : ∀ n, (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ :=
    fun n w => sDer2 (Q n) fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj n (g w) x).comp G) i l with hstD
  set Np' : ∀ n, (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ :=
    fun n w => -invDer (C'.St n w.1 w.2) (stD n w) with hNp
  have hSt : ∀ n (w : (Fin q → ℝ) × P), C'.St n w.1 w.2 =
      Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n (g w).1 (g w).2)) * (Q n)ᵀ := fun n w =>
    L2Rep.St_comp_eq hW hη L n w.1 w.2
  -- constants
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hHk.isBounded
  have hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ Db + ‖R.η₀‖ := fun η hη' =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη'])
  obtain ⟨K, hK0, hK⟩ := R.abs_r_sub_le_of_HN1on (fun x => (hw.1 x).1) hHc h0H hD hN1
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le h5 hw hreg
  obtain ⟨Qm, hQm0, hQm⟩ := R.int_sumM_sq_le h4 hreg
  obtain ⟨Cn, hCn⟩ := hN1
  set Cn' : ℝ := |Cn| * ‖L‖ with hCn'
  have hCn'0 : 0 ≤ Cn' := by positivity
  set bE := stdBasis q r
  set Bb := ∑ i, ‖bE i‖ with hBb
  have hBb0 : 0 ≤ Bb := Finset.sum_nonneg fun i _ => norm_nonneg _
  set s : ℝ := ((q + r : ℕ) : ℝ) + 2 with hs
  have hsN : (0 : ℝ) ≤ ((q + r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (q : ℝ) < s := by
    have : (q : ℝ) ≤ ((q + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right q _
    linarith
  set Cg : ℝ := c₁⁻¹ ^ 2 * (2 * (K ^ 2 * |Cw|) + 2 * Qm) +
    c₁⁻¹ ^ 4 * (2 * (Bb ^ 2 * Qm) + 2 * ((Bb * Cn') ^ 2 * |Cw|)) with hCg
  have hc2 : 0 ≤ c₁⁻¹ ^ 2 := by positivity
  have hc4 : 0 ≤ c₁⁻¹ ^ 4 := by positivity
  have hA1 : 0 ≤ c₁⁻¹ ^ 2 * (2 * (K ^ 2 * |Cw|) + 2 * Qm) := by positivity
  have hA2 : 0 ≤ c₁⁻¹ ^ 4 * (2 * (Bb ^ 2 * Qm) + 2 * ((Bb * Cn') ^ 2 * |Cw|)) := by positivity
  refine ⟨r, L, {p | L p + C.η₀ ∈ H₁}, H', s, fun n j => GaussianLean.TailLattice.ctrOf (U n) j, Np', Cg,
    ?_, fun p hp => hH₁ hp, hL.convex, hL.compact, hL.interior_nonempty, by linarith, by linarith,
    Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu, ?_, ?_, ?_⟩
  · intro η hη'
    obtain ⟨p, hp⟩ := hL.onto η (hH₁ hη')
    exact ⟨p, by simpa [hp] using hη', hp⟩
  · filter_upwards [h𝒰b 1, hhull, eventually_ge_atTop N₀, hbdd] with n hb hh hn hbn j
    obtain ⟨hd, hc, hm, hBd⟩ := hDj n hn
    have hKs : cyl (GaussianLean.TailLattice.ctrOf (U n) j) H' ⊆ 𝒰 n ×ˢ H' := cyl_ctrOf_subset hb hh H' j
    have hKc : Convex ℝ (cyl (GaussianLean.TailLattice.ctrOf (U n) j) H') :=
      (convex_pi fun _ _ => convex_Icc _ _).prod hL.convex
    have hmap : MapsTo g (cyl (GaussianLean.TailLattice.ctrOf (U n) j) H') (𝒰 n ×ˢ H) :=
      fun x hx => ⟨(hKs hx).1, (hKs hx).2⟩
    have hS : ∀ w ∈ cyl (GaussianLean.TailLattice.ctrOf (U n) j) H', MatDerivWithin
        (fun w : (Fin q → ℝ) × P => C'.St n w.1 w.2) (stD n w) (cyl (GaussianLean.TailLattice.ctrOf (U n) j) H') w :=
      fun w hw => by
        rw [show (fun w : (Fin q → ℝ) × P => C'.St n w.1 w.2) = fun w =>
          Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n (g w).1 (g w).2)) * (Q n)ᵀ from funext (hSt n)]
        exact L2Rep.matDeriv_conj (Q n) hd hm hBd hbn hKc g G hg hmap hw
    have hu : ∀ w ∈ cyl (GaussianLean.TailLattice.ctrOf (U n) j) H', IsUnit (C'.St n w.1 w.2).det :=
      fun w _ => C'.isUnit_det_St n w.1 w.2
    have hSc : ∀ a b, ContinuousOn (fun w => stD n w a b) (cyl (GaussianLean.TailLattice.ctrOf (U n) j) H') :=
      fun a b => L2Rep.contOn_sDer2 (Q n) hc hm hBd g hgc G hmap a b
    have hSinv_symm : ∀ w : (Fin q → ℝ) × P, ((C'.St n w.1 w.2)⁻¹)ᵀ = (C'.St n w.1 w.2)⁻¹ := fun w => by
      rw [transpose_nonsing_inv, C'.St_symm]
    refine
      { deriv_mat := fun a b w hw => ?_
        deriv_const := fun w _ => hasFDerivWithinAt_const _ _ _
        cont_mat := fun a b => ?_
        cont_const := continuousOn_const
        symm := fun w _ => ?_
        symm' := fun w _ a b => ?_ }
    · have h := ((hS w hw).inv (hu w hw)) a b
      have e : (fun w : (Fin q → ℝ) × P => C'.chaosMat n w.1 w.2 a b) =
          fun w => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) a b - (C'.St n w.1 w.2)⁻¹ a b :=
        funext fun w => by rw [chaosMat_eq_one_sub_inv]; rfl
      rw [e]
      exact (h.const_sub _).congr_fderiv (by simp [hNp])
    · have := continuousOn_invDer hS hu hSc a b
      simpa [hNp] using this.neg
    · rw [chaosMat_eq_one_sub_inv, transpose_sub, transpose_one, hSinv_symm]
    · have hsym : ∀ c d, stD n w c d = stD n w d c := fun c d =>
        sDer2_symm _ (fun i l => l2MatDer_symm _ i l) c d
      have hI := hSinv_symm w
      simp only [hNp, Pi.neg_apply, invDer]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hsym d c]
      congr 2
      have h1 : (C'.St n w.1 w.2)⁻¹ a d = (C'.St n w.1 w.2)⁻¹ d a := by
        conv_lhs => rw [← hI]
        rfl
      have h2 : (C'.St n w.1 w.2)⁻¹ c b = (C'.St n w.1 w.2)⁻¹ b c := by
        conv_lhs => rw [← hI]
        rfl
      rw [h1, h2, mul_comm]
  · filter_upwards [hF1, h𝒰b 1, hhull, eventually_ge_atTop N₀, hbdd, hK, hCw, hQm, hCn, hE,
      R.env_bound h4 hreg] with n hF1n hb hh hn hbn hKn hCwn hQmn hCnn hEn hBn j z hz
    obtain ⟨hd, hc, hm, hBd⟩ := hDj n hn
    obtain ⟨BM, hBM0, hBM⟩ := hBn
    have hz' : z ∈ 𝒰 n ×ˢ H' := cyl_ctrOf_subset hb hh H' j hz
    have hz2 : L z.2 + C.η₀ ∈ H := hz'.2
    have hmap' : MapsTo g (𝒰 n ×ˢ H') (𝒰 n ×ˢ H) := fun x hx => ⟨hx.1, hx.2⟩
    have hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n z.1 (L z.2 + C.η₀))).eigenvalues i :=
      fun i => (hF1n z.1 hz'.1 _ hz2 i).1
    have h0𝒰 : (0 : Fin q → ℝ) ∈ 𝒰 n := hb (Metric.mem_closedBall_self zero_le_one)
    have hw0 : ∀ x, 0 ≤ w (R.ρ n x) := fun x => (hw.1 _).1
    have hw1 : ∀ x, w (R.ρ n x) ≤ 1 := fun x => (hw.1 _).2
    have hM0 : ∀ x, 0 ≤ ∑ a, R.M n a x := fun x => Finset.sum_nonneg fun a _ => (hBM a x).1
    have hsumM : ∀ c : ℝ, 0 ≤ c → BddSymb (R.ν n) (fun x => c * ∑ a, R.M n a x) (c * (q * BM)) := fun c hc0 =>
      ⟨(Finset.aestronglyMeasurable_fun_sum _ fun a _ => hreg.2.2.1 n a).const_mul _, ae_of_all _ fun x => by
        rw [abs_mul, abs_of_nonneg hc0, abs_of_nonneg (hM0 x)]
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun a _ => (hBM a x).2).trans (by simp)) hc0⟩
    have hwb : ∀ c : ℝ, 0 ≤ c → BddSymb (R.ν n) (fun x => c * w (R.ρ n x)) c := fun c hc0 =>
      ⟨(hreg.2.1 n).const_mul _, ae_of_all _ fun x => by
        rw [abs_mul, abs_of_nonneg hc0, abs_of_nonneg (hw0 x)]
        exact mul_le_of_le_one_right hc0 (hw1 x)⟩
    constructor
    · -- `tr N² ≤ C_g(1+‖u‖)²`
      obtain ⟨B0, hB0⟩ := hbn z.1 hz'.1 _ hz2
      have h1 := trace_chaosMat_sq_le_gen (C' := C') (hQ n) (l2Mat_isHermitian _ _) hc₁ hsp
        (L2Rep.St_comp_eq hW hη L n z.1 z.2)
      have h2 := R.hs2_l2Mat_le hB0
      have hpt : ∀ x, |R.r n z.1 (L z.2 + C.η₀) x| ≤ K * w (R.ρ n x) + ‖z.1‖ * ∑ a, R.M n a x := fun x => by
        have e1 := hKn z.1 hz'.1 _ hz2 x
        have e2 : |R.r n z.1 R.η₀ x| ≤ ‖z.1‖ * ∑ a, R.M n a x :=
          abs_r_le_of_seg (R.atPt x) n z.1 (fun t ht _ =>
            hEn (t • z.1) ((h𝒰c n).smul_mem_of_zero_mem h0𝒰 hz'.1 ht) R.η₀ h0H x) ⟨0, Nat.one_pos⟩
        calc |R.r n z.1 (L z.2 + C.η₀) x|
            ≤ |R.r n z.1 (L z.2 + C.η₀) x - R.r n z.1 R.η₀ x| + |R.r n z.1 R.η₀ x| := by
              simpa using abs_add_le (R.r n z.1 (L z.2 + C.η₀) x - R.r n z.1 R.η₀ x) (R.r n z.1 R.η₀ x)
          _ ≤ _ := add_le_add e1 e2
      have h3 := R.int_sq_le_of_abs_le (hwb K hK0) (hsumM ‖z.1‖ (norm_nonneg _)) hpt
      rw [R.int_const_mul_sq n K (fun x => w (R.ρ n x)), R.int_const_mul_sq n ‖z.1‖] at h3
      have h4' : 2 * (K ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n) +
          2 * (‖z.1‖ ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n) ≤
          (2 * (K ^ 2 * |Cw|) + 2 * Qm) * (1 + ‖z.1‖) ^ 2 := by
        have e1 : K ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ K ^ 2 * |Cw| :=
          mul_le_mul_of_nonneg_left (hCwn.trans (le_abs_self _)) (sq_nonneg _)
        have e2 : ‖z.1‖ ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ‖z.1‖ ^ 2 * Qm :=
          mul_le_mul_of_nonneg_left hQmn (sq_nonneg _)
        have e3 : 0 ≤ K ^ 2 * |Cw| := by positivity
        nlinarith [norm_nonneg z.1, sq_nonneg ‖z.1‖]
      calc (C'.chaosMat n z.1 z.2 * C'.chaosMat n z.1 z.2).trace
          ≤ c₁⁻¹ ^ 2 * hs2 (l2Mat (R.ν n) (R.φ n) (R.r n z.1 (L z.2 + C.η₀))) := h1
        _ ≤ c₁⁻¹ ^ 2 * ((2 * (K ^ 2 * |Cw|) + 2 * Qm) * (1 + ‖z.1‖) ^ 2) :=
            mul_le_mul_of_nonneg_left ((h2.trans h3).trans h4') hc2
        _ ≤ Cg * (1 + ‖z.1‖) ^ 2 := by
            rw [← mul_assoc, hCg]; nlinarith [sq_nonneg (1 + ‖z.1‖)]
    · intro i
      set v := bE i
      have hv : ‖v‖ ≤ Bb := Finset.single_le_sum (f := fun i => ‖bE i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
      have hmz := hm (g z) (hmap' hz')
      set A := l2Mat (R.ν n) (R.φ n) (fun x => Dj n (g z) x (G v)) with hAdef
      have hAb : BddSymb (R.ν n) (fun x => Dj n (g z) x (G v)) (Bd n * ‖G v‖) :=
        ⟨hmz.apply_continuousLinearMap _, ae_of_all _ fun x => by
          rw [← Real.norm_eq_abs]
          exact ((Dj n (g z) x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hBd x _ (hmap' hz')) (norm_nonneg _))⟩
      have hdir : dirMat (Np' n z) v = (C'.St n z.1 z.2)⁻¹ * cj (Q n) A * (C'.St n z.1 z.2)⁻¹ := by
        have e : Matrix.of (fun i l => l2MatDer (R.ν n) (R.φ n) (fun x => (Dj n (g z) x).comp G) i l v) = A := by
          ext i l
          rw [of_apply, l2MatDer_apply (R.ortho n) (L2Rep.aesm_comp_clm hmz G) (L2Rep.bddSymb_const _ (Bd n * ‖G‖))
            (ae_of_all _ fun x => (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hBd x _ (hmap' hz')) (norm_nonneg _)))]
          rfl
        rw [hNp]
        simp only
        rw [dirMat_neg, dirMat_invDer, neg_neg, hstD]
        simp only
        rw [dirMat_sDer2, e]; rfl
      have h1 := trace_sandwich_sq_le_gen (hQ n) (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n z.1 (L z.2 + C.η₀)))
        (l2Mat_transpose _ _) hc₁ hsp (L2Rep.St_comp_eq hW hη L n z.1 z.2) (A := A)
      have h2 := R.hs2_l2Mat_le hAb
      -- the pointwise derivative bound, through the one-frequency representation at `x`
      have hpt : ∀ x, |Dj n (g z) x (G v)| ≤ ‖v‖ * ∑ a, R.M n a x + (‖v‖ * Cn') * w (R.ρ n x) := fun x => by
        have hUi : (interior (𝒰 n)).Nonempty := ⟨0, mem_interior.2 ⟨Metric.ball 0 1,
          Metric.ball_subset_closedBall.trans hb, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩⟩
        have hD : HasFDerivWithinAt (fun x' : (Fin q → ℝ) × P => R.r n x'.1 (L x'.2 + C.η₀) x)
            ((Dj n (g z) x).comp G) (𝒰 n ×ˢ H') z :=
          HasFDerivWithinAt.comp (g := fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x) (f := g) z
            (hd x (g z) (hmap' hz')) (hg z).hasFDerivWithinAt hmap'
        obtain ⟨Lf, hLf⟩ := hCnn z.1 hz'.1 x
        have hb' := R.abs_der_apply_le L (by simp [hη]) (h𝒰c n) hUi hL.convex hL.interior_nonempty
          (fun p hp => hp) hz' hD (hEn z.1 hz'.1 _ hz2) (hLf _ hz2).1 v
        have hLn : ‖(Lf (L z.2 + C.η₀)).comp L‖ ≤ Cn' * w (R.ρ n x) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have := (hLf _ hz2).2.trans (mul_le_mul_of_nonneg_right (le_abs_self Cn) (hw0 x))
          calc ‖Lf (L z.2 + C.η₀)‖ * ‖L‖ ≤ |Cn| * w (R.ρ n x) * ‖L‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg _)
            _ = Cn' * w (R.ρ n x) := by rw [hCn']; ring
        have e : ((Dj n (g z) x).comp G) v = Dj n (g z) x (G v) := rfl
        rw [← e]
        refine hb'.trans (add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le v) (hM0 x)) ?_)
        calc ‖(Lf (L z.2 + C.η₀)).comp L‖ * ‖v.2‖ ≤ Cn' * w (R.ρ n x) * ‖v‖ :=
              mul_le_mul hLn (norm_snd_le v) (norm_nonneg _) (by have := hw0 x; positivity)
          _ = ‖v‖ * Cn' * w (R.ρ n x) := by ring
      have h3 := R.int_sq_le_of_abs_le (hsumM ‖v‖ (norm_nonneg _)) (hwb (‖v‖ * Cn') (by positivity)) hpt
      rw [R.int_const_mul_sq n ‖v‖, R.int_const_mul_sq n (‖v‖ * Cn') (fun x => w (R.ρ n x))] at h3
      have hvB : ‖v‖ ^ 2 ≤ Bb ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      have h4' : 2 * (‖v‖ ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n) +
          2 * ((‖v‖ * Cn') ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n) ≤
          2 * (Bb ^ 2 * Qm) + 2 * ((Bb * Cn') ^ 2 * |Cw|) := by
        have e1 : ‖v‖ ^ 2 * ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Bb ^ 2 * Qm :=
          (mul_le_mul_of_nonneg_left hQmn (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hvB hQm0)
        have hvC : (‖v‖ * Cn') ^ 2 ≤ (Bb * Cn') ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hv hCn'0) 2
        have e2 : (‖v‖ * Cn') ^ 2 * ∫ x, w (R.ρ n x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ (Bb * Cn') ^ 2 * |Cw| :=
          (mul_le_mul_of_nonneg_left (hCwn.trans (le_abs_self _)) (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hvC (abs_nonneg _))
        linarith
      rw [hdir]
      calc _ ≤ c₁⁻¹ ^ 4 * hs2 A := h1
        _ ≤ c₁⁻¹ ^ 4 * (2 * (Bb ^ 2 * Qm) + 2 * ((Bb * Cn') ^ 2 * |Cw|)) :=
            mul_le_mul_of_nonneg_left ((h2.trans h3).trans h4') hc4
        _ ≤ Cg := by rw [hCg]; linarith
  · intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n =>
      (GaussianLean.TailLattice.tsum_ctrOf_le (U n) (by linarith)).trans hT⟩

end Main

end MLEJets.Bridge
