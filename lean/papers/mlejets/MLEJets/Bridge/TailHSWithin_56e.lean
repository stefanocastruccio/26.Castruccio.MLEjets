import MLEJets.Bridge.L2TailHSBaseL4
import MLEJets.Bridge.GridInfoEquicont50h

/-!
Copy of `L2TailHSNuisL4` with the joint derivative of the symbols taken within `𝒰ₙ × H`.

# Step 2 of the proof of `thm:lk-main`(d) over a nuisance set, unbounded symbols and envelopes

`L2Rep.tailHSBody_base_L4` proves the Hilbert–Schmidt growth form of Step 2 (`TailHSBody`) at
the base point `H₁ = {η₀}`. Here the same for a compact convex nuisance set `H ∋ η₀`, in its affine
parametrization `ψ(p) = Lp + η₀` (`exists_affParam`), as in the proof of `thm:lk-main`(d), Step 2: on the cylinders
`(cⱼ + [-½,½]^q) × ψ⁻¹(H)`, `tr N² ≤ C(1+|u|)²` and `tr (∂N)² ≤ C`. Besides the inputs of the base case ((F1),
(E) on `𝒰ₙ × H`, (F4), `EnvInt`), the nuisance enters through

* a joint derivative of `(u,η) ↦ r_{u,η}(x)` with `η`-part `G_η` and an envelope `‖G_η‖ ≤ K_η`,
  `∫K_η²Π ≤ C_K` (from `|∂_η log f| ≤ Cw_{γ'}`: `∂_ηr = (1+r)∂_ηlog f`);
* continuity of the derivative fields on `𝒰ₙ × H` (the `C²`/`C¹` of `ass:scorebounds`);
* the transfer `∫(r_{u,η} − r_{u,η₀})²Π ≤ C_d` on `𝒰ₙ × H` (the decaying nuisance bound).

* **`L2Rep.tailHSBody_nuis_within_56e`**.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.HSAnalysis AsymptoticStats MLEJets.DeriveSup MLEJets.DeriveRes
open scoped ENNReal Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]

namespace L2Rep

variable {R : L2Rep q N m X}

set_option maxHeartbeats 4000000 in
/-- **`TailHSBody` over a compact convex nuisance set `H ∋ η₀`, unbounded symbols and envelopes.** -/
theorem tailHSBody_nuis_within_56e [FiniteDimensional ℝ N] {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    (h𝒰c : ∀ n, Convex ℝ (𝒰 n)) (h𝒰b : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) {H H₁ : Set N} (hHc : Convex ℝ H) (hHk : IsCompact H)
    (hH0 : C.η₀ ∈ H) (hH₁ : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hF1 : R.SpecOn 𝒰 H c₁ C₁) (h4 : R.HF4) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (hI : ∀ᶠ n in atTop, R.EnvInt n) (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hE : R.HE 𝒰 H)
    (Gη : ℕ → (Fin q → ℝ) → N → X → (N →L[ℝ] ℝ)) (Kη : ℕ → X → ℝ)
    (hj : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x,
      HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x)
        ((R.Dr n u η x).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) N) +
          (Gη n u η x).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) N)) (𝒰 n ×ˢ H) (u, η))
    (hGm : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, AEStronglyMeasurable (Gη n u η) (R.ν n))
    (hGb : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, ‖Gη n u η x‖ ≤ Kη n x)
    (hKm : ∀ n, AEStronglyMeasurable (Kη n) (R.ν n))
    (hKi : ∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun x => Kη n x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, Kη n x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ CK)
    (hDc : ∀ᶠ n in atTop, ∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => R.Dr n w.1 w.2 x) (𝒰 n ×ˢ H))
    (hGc : ∀ᶠ n in atTop, ∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => Gη n w.1 w.2 x) (𝒰 n ×ˢ H))
    (hdiff : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      Integrable (fun x => (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cd) :
    TailHSBody C U H₁ := by
  classical
  obtain ⟨rH, L, hL⟩ := exists_affParam hHc hHk hH0
  set P := EuclideanSpace ℝ (Fin rH)
  set Hc : Set P := {p | L p + C.η₀ ∈ H} with hHcdef
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  set Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => C.wh n C.η₀ * V n with hQdef
  have hQ : ∀ n, IsOrth (Q n) := fun n => (C.Ef_eq_cj_l2 hW hη n 0 C.η₀).1
  set G1 := ContinuousLinearMap.fst ℝ (Fin q → ℝ) P with hG1def
  set G2 := ContinuousLinearMap.snd ℝ (Fin q → ℝ) P with hG2def
  have hG1 : ‖G1‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ (Fin q → ℝ) P
  have hG2 : ‖G2‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ (Fin q → ℝ) P
  set ψ : P → N := fun p => L p + C.η₀ with hψ
  set F' : ∀ n, (Fin q → ℝ) × P → X → (((Fin q → ℝ) × P) →L[ℝ] ℝ) :=
    fun n w x => (R.Dr n w.1 (ψ w.2) x).comp G1 + ((Gη n w.1 (ψ w.2) x).comp L).comp G2 with hF'
  set Mb : ℕ → X → ℝ := fun n x => ∑ a, R.M n a x + ‖L‖ * Kη n x with hMb
  set stD : ∀ n, (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ :=
    fun n w => sDer2 (Q n) fun i l => l2MatDer (R.ν n) (R.φ n) (F' n w) i l with hstD
  set Np' : ∀ n, (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ :=
    fun n w => -invDer (C'.St n w.1 w.2) (stD n w) with hNp
  have hSt : ∀ n (w : (Fin q → ℝ) × P), C'.St n w.1 w.2 =
      Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n w.1 (ψ w.2))) * (Q n)ᵀ := fun n w => by
    rw [L2Rep.St_comp_eq hW hη L n w.1 w.2]; rfl
  -- constants
  obtain ⟨Qm, hQm0, hQm⟩ := R.int_sumM_sq_le_of h4 hMm (hI.mono fun n hn a => (hn.2 a).1)
  obtain ⟨CK, hCK⟩ := hKi
  obtain ⟨Cd, hCd⟩ := hdiff
  set CK' := max CK 0
  set Cd' := max Cd 0
  set bE := stdBasis q rH
  set Bb := ∑ i, ‖bE i‖ with hBb
  have hBb0 : 0 ≤ Bb := Finset.sum_nonneg fun i _ => norm_nonneg _
  set s : ℝ := ((q + rH : ℕ) : ℝ) + 2 with hs
  have hsN : (0 : ℝ) ≤ ((q + rH : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (q : ℝ) < s := by
    have : (q : ℝ) ≤ ((q + rH : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right q _
    linarith
  set QM := 2 * Qm + 2 * ‖L‖ ^ 2 * CK'
  set Cg : ℝ := c₁⁻¹ ^ 2 * (2 * Qm + 2 * Cd') + c₁⁻¹ ^ 4 * (Bb ^ 2 * QM) with hCg
  have hc2 : 0 ≤ c₁⁻¹ ^ 2 := by positivity
  have hc4 : 0 ≤ c₁⁻¹ ^ 4 := by positivity
  have hCK' : 0 ≤ CK' := le_max_right _ _
  have hCd' : 0 ≤ Cd' := le_max_right _ _
  have hQM : 0 ≤ QM := by positivity
  -- pointwise facts
  have hseg : ∀ n, Metric.closedBall (0 : Fin q → ℝ) 1 ⊆ 𝒰 n → (∀ u ∈ 𝒰 n, R.Ept n u R.η₀) → ∀ u ∈ 𝒰 n,
      ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun n hb hEn u hu t ht =>
    hEn _ ((h𝒰c n).smul_mem_of_zero_mem (hb (Metric.mem_closedBall_self zero_le_one)) hu ht)
  have hSm : ∀ n, AEStronglyMeasurable (fun x => ∑ a, R.M n a x) (R.ν n) := fun n =>
    Finset.aestronglyMeasurable_fun_sum _ fun a _ => hMm n a
  have hMbm : ∀ n, AEStronglyMeasurable (Mb n) (R.ν n) := fun n => (hSm n).add ((hKm n).const_mul _)
  have hψH : ∀ p ∈ Hc, ψ p ∈ H := fun p hp => hp
  have hη0H : R.η₀ ∈ H := hη ▸ hH0
  -- the integrability package, eventually
  have hpack : ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) 1 ⊆ 𝒰 n ∧ cubeHull (U n) ⊆ 𝒰 n ∧
      (∀ u ∈ 𝒰 n, ∀ η ∈ H, R.Ept n u η) ∧ R.EnvInt n ∧
      (Integrable (fun x => (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm) ∧
      (Integrable (fun x => Kη n x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, Kη n x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ CK) ∧
      (∀ u ∈ 𝒰 n, ∀ η ∈ H,
        Integrable (fun x => (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cd) ∧
      (∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x)
        ((R.Dr n u η x).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) N) +
          (Gη n u η x).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) N)) (𝒰 n ×ˢ H) (u, η)) ∧
      (∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, ‖Gη n u η x‖ ≤ Kη n x) ∧
      (∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => R.Dr n w.1 w.2 x) (𝒰 n ×ˢ H)) ∧
      (∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => Gη n w.1 w.2 x) (𝒰 n ×ˢ H)) ∧
      (∀ u ∈ 𝒰 n, ∀ η ∈ H, AEStronglyMeasurable (Gη n u η) (R.ν n)) := by
    filter_upwards [h𝒰b 1, hhull, hE, hI, hQm, hCK, hCd, hj, hGb, hDc, hGc, hGm] with n h1 h2 h3 h4' h5 h6 h7 h8
      h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11, h12⟩
  -- facts at a point of a cylinder
  have hKint : ∀ n, R.EnvInt n → Integrable (fun x => Kη n x ^ 2 * chrW (R.φ n) x) (R.ν n) →
      Integrable (fun x => |Mb n x| * chrW (R.φ n) x) (R.ν n) := fun n hIn hK2 => by
    have hK1 : Integrable (fun x => |Kη n x| * chrW (R.φ n) x) (R.ν n) :=
      integrable_abs_mul_chrW_of_sq (R.ortho n) (hKm n) hK2
    refine (((R.int_sumM n hIn).add (hK1.const_mul ‖L‖))).mono' ((continuous_abs.comp_aestronglyMeasurable
      (hMbm n)).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hc := chrW_nonneg (R.φ n) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc)]
    simp only [Pi.add_apply, hMb]
    have : |∑ a, R.M n a x + ‖L‖ * Kη n x| ≤ |∑ a, R.M n a x| + ‖L‖ * |Kη n x| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (norm_nonneg L)]
    nlinarith
  have hMb2 : ∀ n, R.EnvInt n → (Integrable (fun x => (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
      ∫ x, (∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm) →
      (Integrable (fun x => Kη n x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, Kη n x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ CK) →
      Integrable (fun x => Mb n x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, Mb n x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ QM := fun n hIn ⟨iS, hS⟩ ⟨iK, hK⟩ => by
    have hpt : ∀ x, Mb n x ^ 2 * chrW (R.φ n) x ≤
        2 * ((∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) + 2 * ‖L‖ ^ 2 * (Kη n x ^ 2 * chrW (R.φ n) x) := fun x => by
      have hc := chrW_nonneg (R.φ n) x
      have : Mb n x ^ 2 ≤ 2 * (∑ a, R.M n a x) ^ 2 + 2 * ‖L‖ ^ 2 * Kη n x ^ 2 := by
        simp only [hMb]; nlinarith [sq_nonneg (∑ a, R.M n a x - ‖L‖ * Kη n x)]
      nlinarith
    have iB : Integrable (fun x => 2 * ((∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) +
        2 * ‖L‖ ^ 2 * (Kη n x ^ 2 * chrW (R.φ n) x)) (R.ν n) := (iS.const_mul 2).add (iK.const_mul _)
    have iM : Integrable (fun x => Mb n x ^ 2 * chrW (R.φ n) x) (R.ν n) := by
      refine iB.mono' (((hMbm n).pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]
      exact hpt x
    refine ⟨iM, (integral_mono iM iB hpt).trans ?_⟩
    rw [integral_add (iS.const_mul 2) (iK.const_mul _), integral_const_mul, integral_const_mul]
    have : CK ≤ CK' := le_max_left _ _
    nlinarith [sq_nonneg ‖L‖]
  refine ⟨rH, L, Hc, Hc, s, fun n j => GaussianLean.TailLattice.ctrOf (U n) j, Np', Cg,
    ?_, subset_rfl, hL.convex, hL.compact, hL.interior_nonempty, by linarith, by linarith,
    Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu, ?_, ?_, ?_⟩
  · intro η hη'
    obtain ⟨p, hp⟩ := hL.onto η (hH₁ hη')
    exact ⟨p, show L p + C.η₀ ∈ H by rw [hp]; exact hH₁ hη', hp⟩
  · -- the `C¹` fields on the cylinders
    filter_upwards [hpack] with n hn j
    obtain ⟨hb, hh, hEn, hIn, hQmn, hCKn, hCdn, hjn, hGbn, hDcn, hGcn, hGmn⟩ := hn
    set K := cyl (GaussianLean.TailLattice.ctrOf (U n) j) Hc with hK
    have hKs : K ⊆ 𝒰 n ×ˢ Hc := cyl_ctrOf_subset hb hh Hc j
    have hKc : Convex ℝ K := (convex_pi fun _ _ => convex_Icc _ _).prod hL.convex
    have hK1 : ∀ w ∈ K, w.1 ∈ 𝒰 n := fun w hw => (hKs hw).1
    have hK2 : ∀ w ∈ K, ψ w.2 ∈ H := fun w hw => (hKs hw).2
    have hEn0 : ∀ u ∈ 𝒰 n, R.Ept n u R.η₀ := fun u hu => hEn u hu R.η₀ hη0H
    have hS1 := R.int_sumM n hIn
    have hMi := hKint n hIn hCKn.1
    have hr0 : ∀ w ∈ K, Integrable (fun x => |R.r n w.1 (ψ w.2) x| * chrW (R.φ n) x) (R.ν n) := fun w hw => by
      have i0 : Integrable (fun x => |R.r n w.1 R.η₀ x| * chrW (R.φ n) x) (R.ν n) := by
        refine (hS1.const_mul ‖w.1‖).mono' ((continuous_abs.comp_aestronglyMeasurable (hrm n w.1 R.η₀)).mul
          (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        have hc := chrW_nonneg (R.φ n) x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((R.abs_r_le n w.1 (hseg n hb hEn0 w.1 (hK1 w hw)) x).trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))) hc
      have id2 := (hCdn w.1 (hK1 w hw) (ψ w.2) (hK2 w hw)).1
      refine ((i0.add id2).add (integrable_chrW (R.ortho n))).mono'
        ((continuous_abs.comp_aestronglyMeasurable (hrm n w.1 (ψ w.2))).mul
          (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      have hc := chrW_nonneg (R.φ n) x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc)]
      simp only [Pi.add_apply]
      have h1 : |R.r n w.1 (ψ w.2) x| ≤ |R.r n w.1 R.η₀ x| + |R.r n w.1 (ψ w.2) x - R.r n w.1 R.η₀ x| := by
        have := abs_add_le (R.r n w.1 R.η₀ x) (R.r n w.1 (ψ w.2) x - R.r n w.1 R.η₀ x)
        simpa using this
      have h2 : |R.r n w.1 (ψ w.2) x - R.r n w.1 R.η₀ x| ≤ (R.r n w.1 (ψ w.2) x - R.r n w.1 R.η₀ x) ^ 2 + 1 := by
        nlinarith [sq_abs (R.r n w.1 (ψ w.2) x - R.r n w.1 R.η₀ x),
          abs_nonneg (R.r n w.1 (ψ w.2) x - R.r n w.1 R.η₀ x)]
      nlinarith
    have hF'm : ∀ w ∈ K, AEStronglyMeasurable (F' n w) (R.ν n) := fun w hw => by
      have hD : AEStronglyMeasurable (R.Dr n w.1 (ψ w.2)) (R.ν n) :=
        aesm_Drη (hrm n · (ψ w.2)) (hEn w.1 (hK1 w hw) (ψ w.2) (hK2 w hw))
      exact ((continuous_id.clm_comp continuous_const : Continuous fun T : (Fin q → ℝ) →L[ℝ] ℝ =>
        T.comp G1).comp_aestronglyMeasurable hD).add
        (((continuous_id.clm_comp continuous_const).clm_comp continuous_const : Continuous
          fun T : N →L[ℝ] ℝ => (T.comp L).comp G2).comp_aestronglyMeasurable
          (hGmn w.1 (hK1 w hw) (ψ w.2) (hK2 w hw)))
    have hF'b : ∀ x, ∀ w ∈ K, ‖F' n w x‖ ≤ Mb n x := fun x w hw => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hG1 (norm_nonneg _)).trans
          (by rw [mul_one]; exact R.norm_Dr_le (hEn w.1 (hK1 w hw) (ψ w.2) (hK2 w hw)) x))
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine ((mul_le_mul_of_nonneg_left hG2 (norm_nonneg _)).trans (le_of_eq (mul_one _))).trans ?_
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hGbn w.1 (hK1 w hw) (ψ w.2) (hK2 w hw) x) (norm_nonneg _)
    have hF'd : ∀ x, ∀ w ∈ K, HasFDerivWithinAt (fun w : (Fin q → ℝ) × P => R.r n w.1 (ψ w.2) x)
        (F' n w x) K w := fun x w hw => by
      have hmap : HasFDerivAt (fun w : (Fin q → ℝ) × P => (w.1, ψ w.2))
          (G1.prod (L.comp G2)) w :=
        hasFDerivAt_fst.prodMk ((L.hasFDerivAt.comp w hasFDerivAt_snd).add_const C.η₀)
      have hmp : MapsTo (fun w : (Fin q → ℝ) × P => (w.1, ψ w.2)) K (𝒰 n ×ˢ H) := fun w' hw' =>
        ⟨hK1 w' hw', hK2 w' hw'⟩
      have h := (hjn w.1 (hK1 w hw) (ψ w.2) (hK2 w hw) x).comp w (hmap.hasFDerivWithinAt (s := K)) hmp
      refine h.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [hF', G1, G2]
    have hS : ∀ w ∈ K, MatDerivWithin (fun w : (Fin q → ℝ) × P => C'.St n w.1 w.2) (stD n w) K w :=
      fun w hw => by
        rw [show (fun w : (Fin q → ℝ) × P => C'.St n w.1 w.2) = fun w =>
          Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n w.1 (ψ w.2))) * (Q n)ᵀ from funext (hSt n)]
        intro a b
        have e : (fun w : (Fin q → ℝ) × P => (Q n * (1 + l2Mat (R.ν n) (R.φ n) (R.r n w.1 (ψ w.2))) *
            (Q n)ᵀ) a b) = fun w => (Q n * (Q n)ᵀ) a b + ∑ i, ∑ l, (Q n a i * Q n b l) *
              l2Mat (R.ν n) (R.φ n) (R.r n w.1 (ψ w.2)) i l :=
          funext fun w => conj_one_add_apply _ _ a b
        rw [e]
        exact (HasFDerivWithinAt.fun_sum fun i _ => HasFDerivWithinAt.fun_sum fun l _ =>
          (hasFDerivWithinAt_l2Mat_apply_convex_int (R.ortho n) (F := fun w x => R.r n w.1 (ψ w.2) x)
            (F' := F' n) hKc hw (fun p _ => hrm n p.1 (ψ p.2)) (hr0 w hw) (hF'm w hw) (hMbm n) hMi hF'b hF'd i
              l).const_mul _).const_add _ |>.congr_fderiv (by simp [hstD, sDer2])
    have hu : ∀ w ∈ K, IsUnit (C'.St n w.1 w.2).det := fun w _ => C'.isUnit_det_St n w.1 w.2
    have hmapc : ContinuousOn (fun w : (Fin q → ℝ) × P => (w.1, ψ w.2)) K :=
      (continuous_fst.prodMk ((L.continuous.comp continuous_snd).add continuous_const)).continuousOn
    have hmaps : MapsTo (fun w : (Fin q → ℝ) × P => (w.1, ψ w.2)) K (𝒰 n ×ˢ H) := fun w hw =>
      ⟨hK1 w hw, hK2 w hw⟩
    have hFc : ∀ x, ContinuousOn (fun w => F' n w x) K := fun x =>
      (((hDcn x).comp hmapc hmaps).clm_comp continuousOn_const).add
        ((((hGcn x).comp hmapc hmaps).clm_comp continuousOn_const).clm_comp continuousOn_const)
    have hSc : ∀ a b, ContinuousOn (fun w => stD n w a b) K := fun a b => by
      simp only [hstD, sDer2]
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
        contOn_const_smul_clm (continuousOn_l2MatDer_int (R.ortho n) hF'm (hMbm n) hMi hF'b hFc i l) _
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
      have hI' := hSinv_symm w
      simp only [hNp, Pi.neg_apply, invDer]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hsym d c]
      congr 2
      have h1 : (C'.St n w.1 w.2)⁻¹ a d = (C'.St n w.1 w.2)⁻¹ d a := by
        conv_lhs => rw [← hI']
        rfl
      have h2 : (C'.St n w.1 w.2)⁻¹ c b = (C'.St n w.1 w.2)⁻¹ b c := by
        conv_lhs => rw [← hI']
        rfl
      rw [h1, h2, mul_comm]
  · -- the growth bounds
    filter_upwards [hF1, hpack] with n hF1n hn j z hz
    obtain ⟨hb, hh, hEn, hIn, hQmn, hCKn, hCdn, hjn, hGbn, hDcn, hGcn, hGmn⟩ := hn
    obtain ⟨iS, hQmn'⟩ := hQmn
    have hEn0 : ∀ u ∈ 𝒰 n, R.Ept n u R.η₀ := fun u hu => hEn u hu R.η₀ hη0H
    have hzs := cyl_ctrOf_subset hb hh Hc j hz
    have hz1 : z.1 ∈ 𝒰 n := hzs.1
    have hz2 : ψ z.2 ∈ H := hzs.2
    have hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n z.1 (ψ z.2))).eigenvalues i :=
      fun i => (hF1n z.1 hz1 (ψ z.2) hz2 i).1
    constructor
    · -- `tr N² ≤ C_g(1+‖u‖)²`
      have hpt : ∀ x, |R.r n z.1 R.η₀ x| ≤ ‖z.1‖ * ∑ a, R.M n a x := fun x =>
        R.abs_r_le n z.1 (hseg n hb hEn0 z.1 hz1) x
      obtain ⟨ir0, hir0⟩ := R.int_sq_le_of_abs_le_mul (hrm n z.1 R.η₀) iS hpt
      obtain ⟨id2, hid2⟩ := hCdn z.1 hz1 (ψ z.2) hz2
      have hpt2 : ∀ x, R.r n z.1 (ψ z.2) x ^ 2 * chrW (R.φ n) x ≤
          2 * (R.r n z.1 R.η₀ x ^ 2 * chrW (R.φ n) x) +
            2 * ((R.r n z.1 (ψ z.2) x - R.r n z.1 R.η₀ x) ^ 2 * chrW (R.φ n) x) := fun x => by
        have hc := chrW_nonneg (R.φ n) x
        have : R.r n z.1 (ψ z.2) x ^ 2 ≤ 2 * R.r n z.1 R.η₀ x ^ 2 +
            2 * (R.r n z.1 (ψ z.2) x - R.r n z.1 R.η₀ x) ^ 2 := by
          nlinarith [sq_nonneg (2 * R.r n z.1 R.η₀ x - R.r n z.1 (ψ z.2) x)]
        nlinarith
      have iB : Integrable (fun x => 2 * (R.r n z.1 R.η₀ x ^ 2 * chrW (R.φ n) x) +
          2 * ((R.r n z.1 (ψ z.2) x - R.r n z.1 R.η₀ x) ^ 2 * chrW (R.φ n) x)) (R.ν n) :=
        (ir0.const_mul 2).add (id2.const_mul 2)
      have ir : Integrable (fun x => R.r n z.1 (ψ z.2) x ^ 2 * chrW (R.φ n) x) (R.ν n) := by
        refine iB.mono' (((hrm n z.1 (ψ z.2)).pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]
        exact hpt2 x
      have hint : ∫ x, R.r n z.1 (ψ z.2) x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Qm * (2 * ‖z.1‖ ^ 2) + 2 * Cd' := by
        refine (integral_mono ir iB hpt2).trans ?_
        rw [integral_add (ir0.const_mul 2) (id2.const_mul 2), integral_const_mul, integral_const_mul]
        have h1 : ∫ x, R.r n z.1 R.η₀ x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ ‖z.1‖ ^ 2 * Qm :=
          hir0.trans (mul_le_mul_of_nonneg_left hQmn' (sq_nonneg _))
        have h2 : Cd ≤ Cd' := le_max_left _ _
        nlinarith
      have h1 := L2Rep.trace_chaosMat_comp_sq_le_int (R := R) hW hη L (u := z.1) (p := z.2) hc₁ hsp
        (hrm n z.1 (ψ z.2)) ir
      calc (C'.chaosMat n z.1 z.2 * C'.chaosMat n z.1 z.2).trace
          ≤ c₁⁻¹ ^ 2 * ∫ x, R.r n z.1 (ψ z.2) x ^ 2 * chrW (R.φ n) x ∂R.ν n := h1
        _ ≤ c₁⁻¹ ^ 2 * (Qm * (2 * ‖z.1‖ ^ 2) + 2 * Cd') := mul_le_mul_of_nonneg_left hint hc2
        _ ≤ Cg * (1 + ‖z.1‖) ^ 2 := by
            rw [hCg]
            have hz0 := norm_nonneg z.1
            have e1 : Qm * (2 * ‖z.1‖ ^ 2) + 2 * Cd' ≤ (2 * Qm + 2 * Cd') * (1 + ‖z.1‖) ^ 2 := by
              nlinarith [mul_nonneg hQm0 hz0, mul_nonneg hCd' hz0, mul_nonneg hCd' (sq_nonneg ‖z.1‖)]
            have e2 := mul_le_mul_of_nonneg_left e1 hc2
            nlinarith [sq_nonneg (1 + ‖z.1‖), mul_nonneg hc4 (mul_nonneg (sq_nonneg Bb) hQM)]
    · intro i
      set v := bE i
      have hv : ‖v‖ ≤ Bb := Finset.single_le_sum (f := fun i => ‖bE i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
      have hEz := hEn z.1 hz1 (ψ z.2) hz2
      have hmz : AEStronglyMeasurable (F' n z) (R.ν n) := by
        have hD : AEStronglyMeasurable (R.Dr n z.1 (ψ z.2)) (R.ν n) := aesm_Drη (hrm n · (ψ z.2)) hEz
        exact ((continuous_id.clm_comp continuous_const : Continuous fun T : (Fin q → ℝ) →L[ℝ] ℝ =>
          T.comp G1).comp_aestronglyMeasurable hD).add
          (((continuous_id.clm_comp continuous_const).clm_comp continuous_const : Continuous
            fun T : N →L[ℝ] ℝ => (T.comp L).comp G2).comp_aestronglyMeasurable (hGmn z.1 hz1 (ψ z.2) hz2))
      have hF'bz : ∀ x, ‖F' n z x‖ ≤ Mb n x := fun x => by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hG1
            (norm_nonneg _)).trans (by rw [mul_one]; exact R.norm_Dr_le hEz x))
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          refine ((mul_le_mul_of_nonneg_left hG2 (norm_nonneg _)).trans (le_of_eq (mul_one _))).trans ?_
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hGbn z.1 hz1 (ψ z.2) hz2 x) (norm_nonneg _)
      have hMi := hKint n hIn hCKn.1
      obtain ⟨iM, hiM⟩ := hMb2 n hIn ⟨iS, hQmn'⟩ hCKn
      set A := l2Mat (R.ν n) (R.φ n) (fun x => F' n z x v) with hAdef
      have hdir : dirMat (Np' n z) v = (C'.St n z.1 z.2)⁻¹ * cj (Q n) A * (C'.St n z.1 z.2)⁻¹ := by
        have e : Matrix.of (fun i l => l2MatDer (R.ν n) (R.φ n) (F' n z) i l v) = A := by
          ext i l
          rw [of_apply, l2MatDer_apply_int (R.ortho n) hmz hMi (ae_of_all _ hF'bz)]
        rw [hNp]
        simp only
        rw [dirMat_neg, dirMat_invDer, neg_neg, hstD]
        simp only
        rw [dirMat_sDer2, e]; rfl
      have hDm : AEStronglyMeasurable (fun x => F' n z x v) (R.ν n) := hmz.apply_continuousLinearMap _
      have hD : ∀ x, |F' n z x v| ≤ ‖v‖ * Mb n x := fun x => by
        rw [← Real.norm_eq_abs]
        have h' : ‖F' n z x‖ * ‖v‖ ≤ ‖v‖ * Mb n x := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hF'bz x) (norm_nonneg _)
        exact ((F' n z x).le_opNorm v).trans h'
      have h1 := R.trace_sandwich_env_sq_le (hQ n) (S := C'.St n z.1 z.2) hc₁ hsp (hSt n z) hDm iM hD
      have hvB : ‖v‖ ^ 2 ≤ Bb ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      rw [hdir]
      calc _ ≤ c₁⁻¹ ^ 4 * (‖v‖ ^ 2 * ∫ x, Mb n x ^ 2 * chrW (R.φ n) x ∂R.ν n) := h1
        _ ≤ c₁⁻¹ ^ 4 * (Bb ^ 2 * QM) := by
            refine mul_le_mul_of_nonneg_left ?_ hc4
            exact (mul_le_mul_of_nonneg_left hiM (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hvB hQM)
        _ ≤ Cg := by
            rw [hCg]
            have : 0 ≤ c₁⁻¹ ^ 2 * (2 * Qm + 2 * Cd') := by positivity
            linarith
  · intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n =>
      (GaussianLean.TailLattice.tsum_ctrOf_le (U n) (by linarith)).trans hT⟩

end L2Rep

end MLEJets.Bridge
