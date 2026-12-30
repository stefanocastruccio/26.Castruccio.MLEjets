import MLEJets.Bridge.P1NuisDmMat51o
import MLEJets.Bridge.P1PropQumle51o

/-!
# The chaos part of the pointwise nuisance remainder for the noiseless data

For fixed `u` and `η ∈ H`, the Hilbert–Schmidt norm of the chaos matrix of the nuisance remainder,
`tr Dₙ(u,η)²`, tends to `0` for the representation `repQ` (`hs2_nuisDm'_le` with the three inputs below):

* `abs_ell_sub_le`: the anisotropic mean-value bound `|ℓ_{ϑ₁,ξ} − ℓ_{ϑ₀,ξ}| ≤ q(1+C_F)‖ϑ₁−ϑ₀‖ +
  2|ϑ₁β − ϑ₀β|log(1+|ω|)` on `Θ_c` (`ass:F`(i), `QuNearF`);
* the `u`-increments `E(u,ξ) − E(0,ξ)` are small in operator norm (band `|ω| ≤ Aₙ` + tail, `norm_l2Mat_le_split`);
* the mixed increment `E(u,η) − E(u,η₀) − E(0,η)` is small in Hilbert–Schmidt norm (the mixed derivative bound
  `‖D_{ϑη}ℓ‖ ≤ C_η w_{γ'}` of `QuNuisSB` through two mean-value steps), and `E(u,η) − E(u,η₀)`, `E(0,η)` are bounded
  in Hilbert–Schmidt norm (`int_rdiff_sq_le`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1CovData

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

variable {q : ℕ} {N : Type*} {d : ℕ} {C : P1CovData q N d}

/-- `E(u,ξ) − E(v,ξ') = Π(r_{u,ξ} − r_{v,ξ'})Π`. -/
lemma Emat_sub_eq (Wh : C.Whitening) (n : ℕ) (u v : Fin q → ℝ) (ξ ξ' : N) :
    Emat Wh n u ξ - Emat Wh n v ξ' = l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)
      (fun p => C.rE n u ξ p.1 - C.rE n v ξ' p.1) := by
  have hgD0 : ∀ ω, 0 ≤ C.gD n ω := fun ω => gramDens_nonneg Wh n ω
  have hgi : Integrable (fun ω => |C.rE n v ξ' ω| * C.gD n ω) :=
    (C.integrable_rE_mul_gD n v ξ').norm.congr (Eventually.of_forall fun ω => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgD0 ω)])
  have hhi : Integrable (fun ω => |C.rE n u ξ ω - C.rE n v ξ' ω| * C.gD n ω) :=
    ((C.integrable_rE_mul_gD n u ξ).sub (C.integrable_rE_mul_gD n v ξ')).norm.congr
      (Eventually.of_forall fun ω => by
        simp only [Pi.sub_apply, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hgD0 ω)])
  have h := l2Mat_add_fst Wh n (C.measurable_rE n v ξ') ((C.measurable_rE n u ξ).sub (C.measurable_rE n v ξ'))
    hgi hhi
  have e : (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => C.rE n v ξ' p.1 + (C.rE n u ξ p.1 - C.rE n v ξ' p.1)) =
      fun p => C.rE n u ξ p.1 := funext fun p => by ring
  have h' : l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n u ξ p.1) =
      l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n v ξ' p.1) +
        l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n u ξ p.1 - C.rE n v ξ' p.1) := by
    rw [← e]; exact h
  change l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n u ξ p.1) -
    l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n v ξ' p.1) = _
  rw [h']; abel

/-- `‖ΠhΠ‖²_HS ≤ ∫h²dμ_T` for `h²D_n ∈ L¹`. -/
lemma hs2_l2Mat_fst_le (Wh : C.Whitening) (n : ℕ) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable h)
    (hi : Integrable (fun ω => h ω ^ 2 * C.gD n ω)) :
    hs2 (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => h p.1)) ≤ ∫ ω, h ω ^ 2 * C.gD n ω := by
  have hφ := (C.l2Rep Wh 0 0 0).ortho n
  rw [hs2_of_symm (l2Mat_transpose _ _)]
  have h2' := integrable_fst_mul_chrW Wh n (hm.pow_const 2).aestronglyMeasurable hi
  refine (trace_sq_l2Mat_le_of_sq hφ (hm.comp measurable_fst).aestronglyMeasurable h2').trans (le_of_eq ?_)
  exact integral_fst_mul_chrW Wh n (hm.pow_const 2).aestronglyMeasurable hi

/-- `E(u,η) − E(u,η') − E(v,η) = Π(r_{u,η} − r_{u,η'} − r_{v,η})Π`. -/
lemma Emat_mixed_eq (Wh : C.Whitening) (n : ℕ) (u v : Fin q → ℝ) (η η' : N) :
    Emat Wh n u η - Emat Wh n u η' - Emat Wh n v η = l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)
      (fun p => C.rE n u η p.1 - C.rE n u η' p.1 - C.rE n v η p.1) := by
  rw [Emat_sub_eq]
  have hgD0 : ∀ ω, 0 ≤ C.gD n ω := fun ω => gramDens_nonneg Wh n ω
  have i1 := C.integrable_rE_mul_gD n u η
  have i2 := C.integrable_rE_mul_gD n u η'
  have i3 := C.integrable_rE_mul_gD n v η
  have hgi : Integrable (fun ω => |C.rE n v η ω| * C.gD n ω) :=
    i3.norm.congr (Eventually.of_forall fun ω => by simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgD0 ω)])
  have hhi : Integrable (fun ω => |C.rE n u η ω - C.rE n u η' ω - C.rE n v η ω| * C.gD n ω) :=
    ((i1.sub i2).sub i3).norm.congr (Eventually.of_forall fun ω => by
      simp only [Pi.sub_apply, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hgD0 ω)])
  have h := l2Mat_add_fst Wh n (C.measurable_rE n v η)
    (((C.measurable_rE n u η).sub (C.measurable_rE n u η')).sub (C.measurable_rE n v η)) hgi hhi
  have e : (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
      C.rE n v η p.1 + (C.rE n u η p.1 - C.rE n u η' p.1 - C.rE n v η p.1)) =
      fun p => C.rE n u η p.1 - C.rE n u η' p.1 := funext fun p => by ring
  have h' : l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n u η p.1 - C.rE n u η' p.1) =
      l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n v η p.1) +
        l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)
          (fun p => C.rE n u η p.1 - C.rE n u η' p.1 - C.rE n v η p.1) := by
    rw [← e]; exact h
  change _ - l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => C.rE n v η p.1) = _
  rw [h']; abel

/-- `E(0,η₀) = 0`. -/
lemma Emat_zero_base (Wh : C.Whitening) (n : ℕ) : Emat Wh n 0 C.η0 = 0 := by
  have h : (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => C.rE n 0 C.η0 p.1) = fun _ => 0 := funext fun p => by
    simp only [rE, C.F_zero n, div_self (C.f0_pos p.1).ne', sub_self]
  simp only [Emat, h]
  ext i l; simp [l2Mat]

/-- **The chaos matrix of the nuisance remainder in the coordinates of the `L²` representation**:
`tr Dₙ(u,η)² = ‖−(1+E_a)⁻¹ + (1+E_b)⁻¹ + (1+E_c)⁻¹ − 1‖²_HS`, `E_a = E(u,η)`, `E_b = E(0,η)`, `E_c = E(u,η₀)`. -/
lemma trace_nuisDm_eq [NormedAddCommGroup N] [NormedSpace ℝ N] (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) (Wh : C.Whitening) (n : ℕ)
    (u : Fin q → ℝ) (η : N) :
    (nuisDm (C.toCovData hx hpos DrE) n u η * nuisDm (C.toCovData hx hpos DrE) n u η).trace =
      hs2 (-(1 + Emat Wh n u η)⁻¹ + (1 + Emat Wh n 0 η)⁻¹ + (1 + Emat Wh n u C.η0)⁻¹ - 1) := by
  set CD := C.toCovData hx hpos DrE
  have hW := l2Rep_whitens (C := C) (Wh := Wh) 0 0 0
  have hQ : IsOrth (CD.wh n CD.η₀ * Wh.W n) := (CD.Ef_eq_cj_l2 hW rfl n 0 CD.η₀).1
  set Q := CD.wh n CD.η₀ * Wh.W n
  have hN : ∀ v ξ, CD.chaosMat n v ξ = cj Q (1 - (1 + Emat Wh n v ξ)⁻¹) := fun v ξ => by
    have hE : CD.Ef n v ξ = cj Q (Emat Wh n v ξ) := (CD.Ef_eq_cj_l2 hW rfl n v ξ).2
    rw [chaosMat_eq_one_sub_inv, CD.St_eq, hE, ← cj_one hQ, ← cj_add, cj_inv hQ, ← cj_sub, cj_one hQ]
  have hX : nuisDm CD n u η = cj Q (-(1 + Emat Wh n u η)⁻¹ + (1 + Emat Wh n 0 η)⁻¹ +
      (1 + Emat Wh n u C.η0)⁻¹ - 1) := by
    simp only [nuisDm, hN]
    have h0 : Emat Wh n 0 CD.η₀ = 0 := Emat_zero_base Wh n
    have hc0 : cj Q (0 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ) = 0 := by simp [cj]
    rw [h0, add_zero, inv_one, sub_self, hc0, add_zero, ← cj_sub, ← cj_sub]
    congr 1
    simp only [CD, toCovData]
    abel
  rw [hX, trace_mul_self_cj hQ]
  have hs : ∀ v ξ, ((1 + Emat Wh n v ξ)⁻¹)ᵀ = (1 + Emat Wh n v ξ)⁻¹ := fun v ξ =>
    inv_one_add_transpose (l2Mat_transpose _ _)
  refine (hs2_of_symm ?_).symm
  simp only [transpose_sub, transpose_add, transpose_neg, transpose_one, hs]

end MLEJets.Bridge.P1CovData

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma clmSumSingle (f : (Fin q → ℝ) →L[ℝ] ℝ) (v : Fin q → ℝ) : f v = ∑ a, v a * f (Pi.single a 1) := by
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

lemma clmSumSingle' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (Fin q → ℝ) →L[ℝ] F)
    (v : Fin q → ℝ) : f v = ∑ a, v a • f (Pi.single a 1) := by
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-- **Anisotropic mean-value bound in `ϑ`** (`ass:F`(i) on the convex `Θ_c`): only the smoothness coordinate carries
the logarithmic growth. -/
theorem abs_ell_sub_le {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w RΘ CF BH) {θ0 θ1 : Fin q → ℝ} (h0 : θ0 ∈ Θc) (h1 : θ1 ∈ Θc) {ξ : P2Vec r}
    (hξ : ξ ∈ H) (ω : E) :
    |P.ℓ θ1 ξ ω - P.ℓ θ0 ξ ω| ≤
      (q * (1 + CF)) * ‖θ1 - θ0‖ + 2 * |θ1 P.iβ - θ0 P.iβ| * Real.log (1 + ‖ω‖) := by
  set δ := θ1 - θ0
  have hCF := hN.CF_nonneg
  have hlog : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  set f : ℝ → ℝ := fun t => P.ℓ (θ0 + t • δ) ξ ω
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, θ0 + t • δ ∈ Θc := fun t ht => by
    have := hN.conv.add_smul_sub_mem h0 h1 ⟨ht.1, ht.2⟩
    simpa [δ] using this
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (P.Dℓ (θ0 + t • δ) ξ ω δ) (Icc 0 1) t := fun t ht => by
    have hl : HasDerivAt (fun t : ℝ => θ0 + t • δ) δ t := by
      simpa using ((hasDerivAt_id t).smul_const δ).const_add θ0
    exact ((P.d1 (θ0 + t • δ) ξ ω).comp_hasDerivAt t hl).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖P.Dℓ (θ0 + t • δ) ξ ω δ‖ ≤
      (q * (1 + CF)) * ‖δ‖ + 2 * |δ P.iβ| * Real.log (1 + ‖ω‖) := fun t ht => by
    have hθ := hseg t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs, clmSumSingle]
    have hterm : ∀ a, |δ a * P.Dℓ (θ0 + t • δ) ξ ω (Pi.single a 1)| ≤
        ‖δ‖ * (1 + CF) + (if a = P.iβ then 2 * |δ P.iβ| * Real.log (1 + ‖ω‖) else 0) := fun a => by
      rw [abs_mul]
      have hδa : |δ a| ≤ ‖δ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm δ a
      by_cases hβ : a = P.iβ
      · subst hβ
        have h := hN.Fβ _ hθ ξ hξ ω
        have hD : |P.Dℓ (θ0 + t • δ) ξ ω (Pi.single P.iβ 1)| ≤ CF + 2 * Real.log (1 + ‖ω‖) := by
          have h2 := abs_sub (P.Dℓ (θ0 + t • δ) ξ ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
            (2 * Real.log (1 + ‖ω‖))
          rw [add_sub_cancel_right, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.log (1 + ‖ω‖))] at h2
          linarith
        rw [ite_eq_left rfl]
        have := mul_le_mul hδa hD (abs_nonneg _) (norm_nonneg _)
        nlinarith [abs_nonneg (δ P.iβ), norm_nonneg δ]
      · rw [ite_eq_right hβ, add_zero]
        have hD : |P.Dℓ (θ0 + t • δ) ξ ω (Pi.single a 1)| ≤ 1 + CF := by
          by_cases hτ : a = P.iτ
          · subst hτ; rw [P.score_τ]; simp; linarith
          · have h := hN.Fj _ hθ ξ hξ a hτ hβ ω
            have hw := hN.w1 a ω
            have hw0 := hN.w0 a ω
            nlinarith
        exact mul_le_mul hδa hD (abs_nonneg _) (norm_nonneg _)
    calc |∑ a, δ a * P.Dℓ (θ0 + t • δ) ξ ω (Pi.single a 1)|
        ≤ ∑ a, |δ a * P.Dℓ (θ0 + t • δ) ξ ω (Pi.single a 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, (‖δ‖ * (1 + CF) + (if a = P.iβ then 2 * |δ P.iβ| * Real.log (1 + ‖ω‖) else 0)) :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = (q * (1 + CF)) * ‖δ‖ + 2 * |δ P.iβ| * Real.log (1 + ‖ω‖) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ P.iβ, ite_eq_left (Finset.mem_univ _)]
          simp; ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  simp only [f, one_smul, zero_smul, add_zero, sub_zero, mul_one, Real.norm_eq_abs] at this
  simpa [δ, add_sub_cancel] using this

/-- **The `u`-increments are small in operator norm**: for fixed `u` (`u ∈ 𝒰ₙ` eventually, `ϑ(n,u) → ϑ₀` with
`|ϑ(n,u)_β − β₀|log(1+Aₙ) → 0`) and `ξ ∈ H`, `‖E(u,ξ) − E(0,ξ)‖_op → 0`: on the band `|ω| ≤ Aₙ` the symbol is at
most `e^{B_H}te^t`, `t = q(1+C_F)‖ϑ(n,u)−ϑ₀‖ + 2|ϑ(n,u)_β−β₀|log(1+Aₙ)` (`abs_ell_sub_le`); beyond it, the tail
of `μ_T` (`tail_gD_le`). -/
theorem norm_Emat_incr_tendsto (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) (Wh : (P.p1CovC L Kd x Δ).Whitening) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    {w : Fin q → E → ℝ} {RΘ CF BH : ℝ} (hN : P.QuNearF Θc H w RΘ CF BH) {cs : ℝ} (hcs : 0 < cs)
    (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    (b : ℕ → ℝ) {pbar bbar : ℝ} (hbbar : 0 ≤ bbar) (hpb : 2 * bbar ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar)
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar))) atTop (𝓝 0))
    {u : Fin q → ℝ} (hu : ∀ᶠ n in atTop, u ∈ P.calU L Δ Θc b n)
    (hσ : Tendsto (fun n => ‖P.cptN L Δ n u - P.ϑ0‖) atTop (𝓝 0))
    (hβ : Tendsto (fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| * Real.log (1 + Atr n)) atTop (𝓝 0))
    {ξ : P2Vec r} (hξ : ξ ∈ H) :
    Tendsto (fun n => ‖P1CovData.Emat Wh n u ξ - P1CovData.Emat Wh n 0 ξ‖) atTop (𝓝 0) := by
  have hp0 : 0 ≤ pbar := by linarith
  obtain ⟨Ct, hCt, htail⟩ := P.tail_gD_le hd L Kd x Δ hcs hp0 hs
  set B0 := (1 + CF) * RΘ + BH with hB0
  set Cg := Real.exp B0 + Real.exp BH with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  set t : ℕ → ℝ := fun n => (q * (1 + CF)) * ‖P.cptN L Δ n u - P.ϑ0‖ +
    2 * (|P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| * Real.log (1 + Atr n)) with ht
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have := (hσ.const_mul (q * (1 + CF))).add (hβ.const_mul 2)
    simpa [ht] using this
  have hδ0 : Tendsto (fun n => Real.exp BH * (Real.exp (t n) * t n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.exp (t n) * t n) atTop (𝓝 (Real.exp 0 * 0)) :=
      ((Real.continuous_exp.tendsto 0).comp ht0).mul ht0
    simpa using h1.const_mul (Real.exp BH)
  have hR := (hδ0.add ((hrate.const_mul Ct).const_mul Cg))
  simp only [mul_zero, add_zero] at hR
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hR
  filter_upwards [hu, hbn, hA1] with n hun hbn' hA
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hun.2
  have hCF := hN.CF_nonneg
  have htn : 0 ≤ t n := by
    simp only [ht]
    have hl : 0 ≤ Real.log (1 + Atr n) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ q * (1 + CF) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact add_nonneg (mul_nonneg this (norm_nonneg _)) (mul_nonneg two_pos.le (mul_nonneg (abs_nonneg _) hl))
  have hθ : P.cptN L Δ n u ∈ Θc := hun.1
  have hφ := ((P.p1CovC L Kd x Δ).l2Rep Wh 0 0 0).ortho n
  have hgD0 : ∀ ω, 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
  set G : E → ℝ := fun ω => Real.exp B0 * (1 + ‖ω‖) ^ (2 * b n) + Real.exp BH with hG
  have hGm : Measurable G :=
    (measurable_const.mul ((measurable_const.add measurable_norm).pow_const _)).add measurable_const
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => by positivity
  have hGb : ∀ ω : E, Atr n < ‖ω‖ → G ω ≤ Cg * (1 + ‖ω‖) ^ (2 * b n) := fun ω _ => by
    have h1 : 1 ≤ (1 + ‖ω‖) ^ (2 * b n) := Real.one_le_rpow (by linarith [norm_nonneg ω]) (by linarith)
    simp only [G, hCg]; nlinarith [Real.exp_pos BH]
  obtain ⟨hint, hbd⟩ := htail Wh n (hK1 n) (hx n) (hsep n) (Atr n) hA G Cg (2 * b n) hCg0 (by linarith) hGm hG0 hGb
  set S : Set E := (closedBall (0 : E) (Atr n))ᶜ with hS
  set h : E → ℝ := S.indicator G with hh
  have hhm : Measurable h := hGm.indicator measurableSet_closedBall.compl
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω => Set.indicator_nonneg (fun ω _ => hG0 ω) ω
  have hhD : Integrable (fun ω => h ω * (P.p1CovC L Kd x Δ).gD n ω) := by
    have : (fun ω => h ω * (P.p1CovC L Kd x Δ).gD n ω) = S.indicator (fun ω => G ω * (P.p1CovC L Kd x Δ).gD n ω) :=
      funext fun ω => by simp only [h, Set.indicator_mul_left]
    rw [this]; exact (integrable_indicator_iff measurableSet_closedBall.compl).2 hint
  have hhi := P1CovData.integrable_fst_mul_chrW Wh n hhm.aestronglyMeasurable hhD
  have hhI : ∫ p, h p.1 * chrW (csBasis (P.p1CovC L Kd x Δ).f0 ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹) p
      ∂csMeas volume ≤ Cg * (Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar)))) := by
    rw [P1CovData.integral_fst_mul_chrW Wh n hhm.aestronglyMeasurable hhD]
    have : ∫ ω, h ω * (P.p1CovC L Kd x Δ).gD n ω = ∫ ω in S, G ω * (P.p1CovC L Kd x Δ).gD n ω := by
      rw [← integral_indicator measurableSet_closedBall.compl]
      congr 1; funext ω; simp only [h, S, Set.indicator_mul_left]
    rw [this]; exact hbd
  -- the pointwise bound
  have hgh : ∀ p : E × Fin 2, |(P.p1CovC L Kd x Δ).rE n u ξ p.1 - (P.p1CovC L Kd x Δ).rE n 0 ξ p.1| ≤
      Real.exp BH * (Real.exp (t n) * t n) + h p.1 := fun p => by
    set ω := p.1
    have e1 := P.one_add_rE L Kd x Δ n u ξ ω
    have e0 := P.one_add_rE L Kd x Δ n 0 ξ ω
    rw [P.cptN_zero] at e0
    have hnu := hN.nuis ξ hξ ω
    have hD := P.abs_ell_sub_le hN hN.mem0 hθ hξ ω
    have hδ0' : 0 ≤ Real.exp BH * (Real.exp (t n) * t n) := by positivity
    by_cases hω : ‖ω‖ ≤ Atr n
    · have hh' : h ω = 0 := Set.indicator_of_notMem (by simpa [S] using hω) _
      rw [hh', add_zero]
      have eg : (P.p1CovC L Kd x Δ).rE n u ξ ω - (P.p1CovC L Kd x Δ).rE n 0 ξ ω =
          Real.exp (P.ℓ P.ϑ0 ξ ω - P.ℓ P.ϑ0 P.η0 ω) *
            (Real.exp (P.ℓ (P.cptN L Δ n u) ξ ω - P.ℓ P.ϑ0 ξ ω) - 1) := by
        have : (P.p1CovC L Kd x Δ).rE n u ξ ω - (P.p1CovC L Kd x Δ).rE n 0 ξ ω =
            (1 + (P.p1CovC L Kd x Δ).rE n u ξ ω) - (1 + (P.p1CovC L Kd x Δ).rE n 0 ξ ω) := by ring
        rw [this, e1, e0, mul_sub, mul_one, ← Real.exp_add]; ring_nf
      rw [eg, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlogA : Real.log (1 + ‖ω‖) ≤ Real.log (1 + Atr n) :=
        Real.log_le_log (by linarith [norm_nonneg ω]) (by linarith)
      have hΔ : |P.ℓ (P.cptN L Δ n u) ξ ω - P.ℓ P.ϑ0 ξ ω| ≤ t n := by
        refine hD.trans ?_
        simp only [ht, Pi.sub_apply]
        have := mul_le_mul_of_nonneg_left hlogA (abs_nonneg (P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ))
        linarith
      have hE1 : Real.exp (P.ℓ P.ϑ0 ξ ω - P.ℓ P.ϑ0 P.η0 ω) ≤ Real.exp BH :=
        Real.exp_le_exp.2 ((le_abs_self _).trans hnu)
      have hE2 : |Real.exp (P.ℓ (P.cptN L Δ n u) ξ ω - P.ℓ P.ϑ0 ξ ω) - 1| ≤ Real.exp (t n) * t n :=
        (abs_exp_sub_one_le _).trans (mul_le_mul (Real.exp_le_exp.2 hΔ) hΔ (abs_nonneg _) (Real.exp_pos _).le)
      exact mul_le_mul hE1 hE2 (abs_nonneg _) (Real.exp_pos _).le
    · have hh' : h ω = G ω := Set.indicator_of_mem (by simpa [S] using hω) _
      rw [hh']
      obtain ⟨-, hgrow, -⟩ := P.range_calU L Kd x Δ hN b hun hξ
      have h1 := hgrow ω
      have hr1 : 0 ≤ 1 + (P.p1CovC L Kd x Δ).rE n u ξ ω := by rw [e1]; exact (Real.exp_pos _).le
      have hr0 : 0 ≤ 1 + (P.p1CovC L Kd x Δ).rE n 0 ξ ω := by rw [e0]; exact (Real.exp_pos _).le
      have h0 : 1 + (P.p1CovC L Kd x Δ).rE n 0 ξ ω ≤ Real.exp BH := by
        rw [e0]; exact Real.exp_le_exp.2 ((le_abs_self _).trans hnu)
      have : |(P.p1CovC L Kd x Δ).rE n u ξ ω - (P.p1CovC L Kd x Δ).rE n 0 ξ ω| ≤
          (1 + (P.p1CovC L Kd x Δ).rE n u ξ ω) + (1 + (P.p1CovC L Kd x Δ).rE n 0 ξ ω) := by
        rw [abs_le]; constructor <;> linarith
      simp only [G]
      linarith
  rw [P1CovData.Emat_sub_eq]
  refine (norm_l2Mat_le_split hφ ((((P.p1CovC L Kd x Δ).measurable_rE n u ξ).sub
    ((P.p1CovC L Kd x Δ).measurable_rE n 0 ξ)).comp measurable_fst).aestronglyMeasurable
    (hhm.comp measurable_fst).aestronglyMeasurable (fun p => hh0 p.1) hhi (by positivity) hgh).trans ?_
  exact add_le_add le_rfl hhI

/-- **The mixed second difference of `ℓ`** (two mean-value steps with the mixed derivative bound of `QuNuisSB`):
`|(ℓ_{ϑ₁,η} − ℓ_{ϑ₁,η'}) − (ℓ_{ϑ₀,η} − ℓ_{ϑ₀,η'})| ≤ qC_ηw_{γ'}‖ϑ₁ − ϑ₀‖‖η − η'‖`. -/
theorem abs_mixed_le {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {w : Fin q → E → ℝ} {γ' Cη : ℝ}
    {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' w γ' Cη Dη D2η Dθη) (hΘ : Convex ℝ Θc) (hw0 : ∀ j ω, 0 ≤ w j ω)
    (hw1 : ∀ j ω, w j ω ≤ 1) {θ0 θ1 : Fin q → ℝ} (h0 : θ0 ∈ Θc) (h1 : θ1 ∈ Θc) {η η' : P2Vec r}
    (hη : η ∈ H') (hη' : η' ∈ H') (ω : E) :
    |(P.ℓ θ1 η ω - P.ℓ θ1 η' ω) - (P.ℓ θ0 η ω - P.ℓ θ0 η' ω)| ≤
      (q * Cη * GaussianLean.R1.wP γ' ω) * ‖θ1 - θ0‖ * ‖η - η'‖ := by
  set W := GaussianLean.R1.wP γ' ω
  have hW0 : 0 ≤ W := by simp only [W]; unfold GaussianLean.R1.wP; positivity
  have hCη : 0 ≤ Cη := by
    have h := (norm_nonneg _).trans (hSB.dη_bd θ0 h0 η hη ω)
    have : 0 < W := by simp only [W]; unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  -- `‖D_{ϑη}ℓ‖ ≤ qC_ηw` on `Θ_c × H'`
  have hDθη : ∀ θ ∈ Θc, ∀ ξ ∈ H', ‖Dθη θ ξ ω‖ ≤ q * Cη * W := fun θ hθ ξ hξ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [clmSumSingle' (Dθη θ ξ ω) v]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖v a • Dθη θ ξ ω (Pi.single a 1)‖ ≤ ∑ _a : Fin q, ‖v‖ * (Cη * W) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_smul]
          refine mul_le_mul (norm_le_pi_norm v a) ?_ (norm_nonneg _) (norm_nonneg _)
          refine (hSB.dθη_bd θ hθ ξ hξ ω a).trans ?_
          have hm : (if a = P.iτ ∨ a = P.iβ then (1 : ℝ) else w a ω) ≤ 1 := by
            split_ifs
            · exact le_rfl
            · exact hw1 a ω
          have hm0 : 0 ≤ (if a = P.iτ ∨ a = P.iβ then (1 : ℝ) else w a ω) := by
            split_ifs
            · exact zero_le_one
            · exact hw0 a ω
          calc Cη * ((if a = P.iτ ∨ a = P.iβ then (1 : ℝ) else w a ω) * W) ≤ Cη * (1 * W) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hW0) hCη
            _ = Cη * W := by ring
      _ = q * Cη * W * ‖v‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- `‖D_ηℓ_{ϑ₁,ξ} − D_ηℓ_{ϑ₀,ξ}‖ ≤ qC_ηw‖ϑ₁ − ϑ₀‖`
  have hDη : ∀ ξ ∈ H', ‖Dη θ1 ξ ω - Dη θ0 ξ ω‖ ≤ q * Cη * W * ‖θ1 - θ0‖ := fun ξ hξ =>
    hΘ.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun θ => Dη θ ξ ω) (f' := fun θ => Dθη θ ξ ω)
      (fun θ hθ => (hSB.dθη θ hθ ξ hξ ω).hasFDerivWithinAt) (fun θ hθ => hDθη θ hθ ξ hξ) h0 h1
  -- the mean-value step in `η`
  have hk := hSB.conv'.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun ξ => P.ℓ θ1 ξ ω - P.ℓ θ0 ξ ω) (f' := fun ξ => Dη θ1 ξ ω - Dη θ0 ξ ω)
    (C := q * Cη * W * ‖θ1 - θ0‖)
    (fun ξ hξ => ((hSB.dη θ1 h1 ξ hξ ω).sub (hSB.dη θ0 h0 ξ hξ ω)).hasFDerivWithinAt) hDη hη' hη
  rw [Real.norm_eq_abs] at hk
  have e : (P.ℓ θ1 η ω - P.ℓ θ1 η' ω) - (P.ℓ θ0 η ω - P.ℓ θ0 η' ω) =
      (P.ℓ θ1 η ω - P.ℓ θ0 η ω) - (P.ℓ θ1 η' ω - P.ℓ θ0 η' ω) := by ring
  rw [e]; exact hk

/-- **Pointwise bound of the mixed increment of the symbol** `φ = r_{u,η} − r_{u,η₀} − r_{0,η}`:
`|φ| ≤ e^ττ·e^KKw_{γ'} + e^{3K}(qC_ηw_{γ'})‖ϑ−ϑ₀‖D`, `τ = q(1+C_F)‖ϑ−ϑ₀‖ + 2|ϑ_β−β₀|log(1+|ω|)`. -/
theorem abs_mixed_symb_le (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {γ : Fin q → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH) {γ' Cη : ℝ}
    {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) {K Dm : ℝ}
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ Dm) {n : ℕ} {u : Fin q → ℝ} (hθ : P.cptN L Δ n u ∈ Θc) {η : P2Vec r}
    (hη : η ∈ H) (ω : E) :
    |(P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω - (P.p1CovC L Kd x Δ).rE n 0 η ω| ≤
      Real.exp ((q * (1 + CF)) * ‖P.cptN L Δ n u - P.ϑ0‖ +
          2 * |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| * Real.log (1 + ‖ω‖)) *
        ((q * (1 + CF)) * ‖P.cptN L Δ n u - P.ϑ0‖ +
          2 * |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| * Real.log (1 + ‖ω‖)) *
        (Real.exp K * K * GaussianLean.R1.wP γ' ω) +
      Real.exp (3 * K) * (q * Cη * GaussianLean.R1.wP γ' ω) * ‖P.cptN L Δ n u - P.ϑ0‖ * Dm := by
  set θ := P.cptN L Δ n u
  set W := GaussianLean.R1.wP γ' ω
  have hγ0 : 0 ≤ γ' := by have := hSB.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hW1 : W ≤ 1 := wP_le_one hγ0 ω
  have hW0 : 0 ≤ W := wP_nonneg γ' ω
  have hK0 : 0 ≤ K := by
    have h := (abs_nonneg _).trans (hdec P.ϑ0 hN.mem0 P.η0 hN.η0mem ω)
    have : 0 < W := by simp only [W]; unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  set α := P.ℓ θ η ω
  set β' := P.ℓ θ P.η0 ω
  set γ0 := P.ℓ P.ϑ0 η ω
  set l0 := P.ℓ P.ϑ0 P.η0 ω
  have eu := P.one_add_rE L Kd x Δ n u η ω
  have eu0 := P.one_add_rE L Kd x Δ n u P.η0 ω
  have e0 := P.one_add_rE L Kd x Δ n 0 η ω
  rw [P.cptN_zero] at e0
  have eφ : (P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω - (P.p1CovC L Kd x Δ).rE n 0 η ω =
      (Real.exp (β' - l0) - 1) * (Real.exp (α - β') - 1) + (Real.exp (α - β') - Real.exp (γ0 - l0)) := by
    have h1 : (P.p1CovC L Kd x Δ).rE n u η ω = Real.exp (α - l0) - 1 := by linarith
    have h2 : (P.p1CovC L Kd x Δ).rE n u P.η0 ω = Real.exp (β' - l0) - 1 := by linarith
    have h3 : (P.p1CovC L Kd x Δ).rE n 0 η ω = Real.exp (γ0 - l0) - 1 := by linarith
    rw [h1, h2, h3]
    have : Real.exp (α - l0) = Real.exp (β' - l0) * Real.exp (α - β') := by rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [eφ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- first term
    set τ := (q * (1 + CF)) * ‖θ - P.ϑ0‖ + 2 * |θ P.iβ - P.ϑ0 P.iβ| * Real.log (1 + ‖ω‖)
    have hτ : |β' - l0| ≤ τ := P.abs_ell_sub_le hN hN.mem0 hθ hN.η0mem ω
    have h1 : |Real.exp (β' - l0) - 1| ≤ Real.exp τ * τ :=
      (abs_exp_sub_one_le _).trans (mul_le_mul (Real.exp_le_exp.2 hτ) hτ (abs_nonneg _) (Real.exp_pos _).le)
    have hd := hdec θ hθ η hη ω
    have hdK : |α - β'| ≤ K := hd.trans (mul_le_of_le_one_right hK0 hW1)
    have h2 : |Real.exp (α - β') - 1| ≤ Real.exp K * K * W := by
      refine (abs_exp_sub_one_le _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.2 hdK) hd (abs_nonneg _) (Real.exp_pos _).le
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by have := (abs_nonneg _).trans hτ; positivity)
  · -- second term
    have hd := hdec θ hθ η hη ω
    have hd0 := hdec P.ϑ0 hN.mem0 η hη ω
    have hx : |α - β'| ≤ K := hd.trans (mul_le_of_le_one_right hK0 hW1)
    have hy : |γ0 - l0| ≤ K := hd0.trans (mul_le_of_le_one_right hK0 hW1)
    have hmix := P.abs_mixed_le hSB hN.conv hN.w0 hN.w1 hN.mem0 hθ (hSB.sub' hη) (hSB.sub' hN.η0mem) ω
    have hxy : |(α - β') - (γ0 - l0)| ≤ q * Cη * W * ‖θ - P.ϑ0‖ * Dm := by
      refine hmix.trans ?_
      have hC0 : 0 ≤ q * Cη * W * ‖θ - P.ϑ0‖ := by
        have hCη : 0 ≤ Cη := by
          have h := (norm_nonneg _).trans (hSB.dη_bd θ hθ η (hSB.sub' hη) ω)
          have : 0 < W := by simp only [W]; unfold GaussianLean.R1.wP; positivity
          exact nonneg_of_mul_nonneg_left h this
        positivity
      exact mul_le_mul_of_nonneg_left (hDm η hη) hC0
    have hxy2 : |(α - β') - (γ0 - l0)| ≤ 2 * K := by
      have := abs_sub (α - β') (γ0 - l0); linarith
    have e : Real.exp (α - β') - Real.exp (γ0 - l0) = Real.exp (γ0 - l0) * (Real.exp ((α - β') - (γ0 - l0)) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (γ0 - l0) ≤ Real.exp K := Real.exp_le_exp.2 ((le_abs_self _).trans hy)
    have h2 : |Real.exp ((α - β') - (γ0 - l0)) - 1| ≤ Real.exp (2 * K) * (q * Cη * W * ‖θ - P.ϑ0‖ * Dm) :=
      (abs_exp_sub_one_le _).trans (mul_le_mul (Real.exp_le_exp.2 hxy2) hxy (abs_nonneg _) (Real.exp_pos _).le)
    calc Real.exp (γ0 - l0) * |Real.exp ((α - β') - (γ0 - l0)) - 1|
        ≤ Real.exp K * (Real.exp (2 * K) * (q * Cη * W * ‖θ - P.ϑ0‖ * Dm)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (3 * K) * (q * Cη * W) * ‖θ - P.ϑ0‖ * Dm := by
          rw [show 3 * K = K + 2 * K by ring, Real.exp_add]; ring

/-- **The mixed increment is small in Hilbert–Schmidt norm**: for fixed `u` and `η ∈ H`,
`‖E(u,η) − E(u,η₀) − E(0,η)‖²_HS ≤ ∫φ²dμ_T → 0` (`abs_mixed_symb_le`, the density bound, `2γ' > d`). -/
theorem hs2_mixed_tendsto (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (Wh : (P.p1CovC L Kd x Δ).Whitening)
    {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {γ : Fin q → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH) {γ' Cη : ℝ}
    {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) {K Dm : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ Dm)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    {u : Fin q → ℝ} (hθ : ∀ᶠ n in atTop, P.cptN L Δ n u ∈ Θc)
    (hσ : Tendsto (fun n => ‖P.cptN L Δ n u - P.ϑ0‖) atTop (𝓝 0))
    (hβ0 : Tendsto (fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ|) atTop (𝓝 0)) {η : P2Vec r} (hη : η ∈ H) :
    Tendsto (fun n => hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0 - P1CovData.Emat Wh n 0 η))
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ := fun n ω =>
    (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  have hγ' := hSB.γ'_gt
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hCF := hN.CF_nonneg
  set s : ℝ := γ' + d / 2 with hs
  have hsd : (d : ℝ) < s := by rw [hs]; linarith
  have i2 := integrable_logPow_mul (d := d) 2 hsd
  have i0 : Integrable fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ')) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hγ')
  set I2 := ∫ ω : E, (1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-s)
  set I0 := ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * γ'))
  set σ : ℕ → ℝ := fun n => ‖P.cptN L Δ n u - P.ϑ0‖
  set β : ℕ → ℝ := fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ|
  set a : ℕ → ℝ := fun n => (q * (1 + CF)) * σ n
  set A1 := (Real.exp K * K) ^ 2
  set A2 := (Real.exp (3 * K) * (q * Cη)) ^ 2
  set Bd : ℕ → ℝ := fun n => C₀ * (2 * (Real.exp (2 * a n) * (2 * a n ^ 2 + 8 * β n ^ 2) * A1 * I2) +
    2 * (A2 * σ n ^ 2 * Dm ^ 2 * I0))
  have ha : Tendsto a atTop (𝓝 0) := by simpa [a] using hσ.const_mul (q * (1 + CF))
  have hBd : Tendsto Bd atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.exp (2 * a n)) atTop (𝓝 1) := by
      have h2a : Tendsto (fun n => 2 * a n) atTop (𝓝 0) := by simpa using ha.const_mul 2
      have := (Real.continuous_exp.tendsto 0).comp h2a
      rw [Real.exp_zero] at this
      exact this
    have h2 : Tendsto (fun n => 2 * a n ^ 2 + 8 * β n ^ 2) atTop (𝓝 0) := by
      simpa using ((ha.pow 2).const_mul 2).add ((hβ0.pow 2).const_mul 8)
    have h3 := (((h1.mul h2).mul_const A1).mul_const I2).const_mul 2
    have h4 := ((((hσ.pow 2).const_mul A2).mul_const (Dm ^ 2)).mul_const I0).const_mul 2
    have := (h3.add h4).const_mul C₀
    simpa [Bd, mul_assoc] using this
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ hBd
  have hγd : 0 < γ' - d / 2 := by linarith
  filter_upwards [hθ, hβ0.eventually (gt_mem_nhds (div_pos hγd four_pos))] with n hθn hβn
  rw [P1CovData.Emat_mixed_eq]
  set φ : E → ℝ := fun ω => (P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω -
    (P.p1CovC L Kd x Δ).rE n 0 η ω with hφ
  have hφm : Measurable φ := (((P.p1CovC L Kd x Δ).measurable_rE n u η).sub
    ((P.p1CovC L Kd x Δ).measurable_rE n u P.η0)).sub ((P.p1CovC L Kd x Δ).measurable_rE n 0 η)
  set bnd : E → ℝ := fun ω => 2 * (Real.exp (2 * a n) * (2 * a n ^ 2 + 8 * β n ^ 2) * A1 *
      ((1 + Real.log (1 + ‖ω‖)) ^ 2 * (1 + ‖ω‖) ^ (-s))) +
    2 * (A2 * σ n ^ 2 * Dm ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) with hbnd
  have hbi : Integrable bnd :=
    (((i2.const_mul _).const_mul 2)).add ((i0.const_mul _).const_mul 2)
  have hpt : ∀ ω, φ ω ^ 2 ≤ bnd ω := fun ω => by
    have hpos : (0 : ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    set ℓω := Real.log (1 + ‖ω‖)
    have hℓ : 0 ≤ ℓω := Real.log_nonneg (by linarith [norm_nonneg ω])
    have ha0 : 0 ≤ a n := by simp only [a, σ]; positivity
    have hβ0' : 0 ≤ β n := abs_nonneg _
    have hb := P.abs_mixed_symb_le L Kd x Δ hN hSB hdec hDm hθn hη ω
    set τ := (q * (1 + CF)) * ‖P.cptN L Δ n u - P.ϑ0‖ + 2 * |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| * ℓω
    have hτ : τ = a n + 2 * β n * ℓω := rfl
    set W := GaussianLean.R1.wP γ' ω
    have hW2 : W ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := by
      simp only [W]; unfold GaussianLean.R1.wP
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; ring_nf
    have hW0 : 0 ≤ W := wP_nonneg γ' ω
    set X := Real.exp τ * τ * (Real.exp K * K * W)
    set Y := Real.exp (3 * K) * (q * Cη * W) * σ n * Dm
    have hφXY : |φ ω| ≤ X + Y := hb
    have hsq : φ ω ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by
      have : φ ω ^ 2 ≤ (X + Y) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hφXY 2
      nlinarith [sq_nonneg (X - Y)]
    -- `X²`
    have hexp : Real.exp τ ^ 2 = Real.exp (2 * a n) * (1 + ‖ω‖) ^ (4 * β n) := by
      rw [← Real.exp_natCast_mul, hτ, Real.rpow_def_of_pos hpos, ← Real.exp_add]; ring_nf; try rfl
    have hτ2 : τ ^ 2 ≤ (2 * a n ^ 2 + 8 * β n ^ 2) * (1 + ℓω) ^ 2 := by
      rw [hτ]; nlinarith [sq_nonneg (a n - 2 * β n * ℓω), mul_nonneg hβ0' hℓ, sq_nonneg (β n), sq_nonneg ℓω,
        mul_nonneg (sq_nonneg (β n)) hℓ]
    have hpow : (1 + ‖ω‖) ^ (4 * β n) * (1 + ‖ω‖) ^ (-(2 * γ')) ≤ (1 + ‖ω‖) ^ (-s) := by
      rw [← Real.rpow_add hpos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by rw [hs]; linarith)
    have hX2 : X ^ 2 ≤ Real.exp (2 * a n) * (2 * a n ^ 2 + 8 * β n ^ 2) * A1 *
        ((1 + ℓω) ^ 2 * (1 + ‖ω‖) ^ (-s)) := by
      have e : X ^ 2 = Real.exp τ ^ 2 * τ ^ 2 * A1 * W ^ 2 := by simp only [X, A1]; ring
      rw [e, hexp, hW2]
      have hp1 : 0 ≤ (1 + ‖ω‖) ^ (4 * β n) := by positivity
      have hp2 : 0 ≤ (1 + ‖ω‖) ^ (-(2 * γ')) := by positivity
      have hA1 : 0 ≤ A1 := by positivity
      calc Real.exp (2 * a n) * (1 + ‖ω‖) ^ (4 * β n) * τ ^ 2 * A1 * (1 + ‖ω‖) ^ (-(2 * γ'))
          = Real.exp (2 * a n) * τ ^ 2 * A1 * ((1 + ‖ω‖) ^ (4 * β n) * (1 + ‖ω‖) ^ (-(2 * γ'))) := by ring
        _ ≤ Real.exp (2 * a n) * ((2 * a n ^ 2 + 8 * β n ^ 2) * (1 + ℓω) ^ 2) * A1 * (1 + ‖ω‖) ^ (-s) := by
            gcongr
        _ = _ := by ring
    have hY2 : Y ^ 2 = A2 * σ n ^ 2 * Dm ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) := by
      simp only [Y, A2]; rw [← hW2]; ring
    simp only [bnd]
    nlinarith
  have hφi : Integrable (fun ω => φ ω ^ 2 * (P.p1CovC L Kd x Δ).gD n ω) := by
    refine (hbi.const_mul C₀).mono' ((hφm.pow_const 2).mul ((P.p1CovC L Kd x Δ).measurable_gD n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hg0 : 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := P1CovData.gramDens_nonneg Wh n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hg0)]
    calc φ ω ^ 2 * (P.p1CovC L Kd x Δ).gD n ω ≤ bnd ω * C₀ :=
          mul_le_mul (hpt ω) (hgD n ω) hg0 ((sq_nonneg _).trans (hpt ω))
      _ = C₀ * bnd ω := mul_comm _ _
  refine (P1CovData.hs2_l2Mat_fst_le Wh n hφm hφi).trans ?_
  calc ∫ ω, φ ω ^ 2 * (P.p1CovC L Kd x Δ).gD n ω ≤ ∫ ω, C₀ * bnd ω := by
        refine integral_mono hφi (hbi.const_mul C₀) fun ω => ?_
        have hg0 : 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := P1CovData.gramDens_nonneg Wh n ω
        calc φ ω ^ 2 * (P.p1CovC L Kd x Δ).gD n ω ≤ bnd ω * C₀ :=
              mul_le_mul (hpt ω) (hgD n ω) hg0 ((sq_nonneg _).trans (hpt ω))
          _ = C₀ * bnd ω := mul_comm _ _
    _ = Bd n := by
        simp only [Bd, bnd]
        rw [integral_const_mul, integral_add ((i2.const_mul _).const_mul 2) ((i0.const_mul _).const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

/-- `ϑ(n,u) → ϑ₀` for fixed `u` when `Δₙ → 0` and `Δₙ,βLₙ → 0`. -/
theorem cptN_sub_tendsto (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0)) (u : Fin q → ℝ) :
    Tendsto (fun n => ‖P.cptN L Δ n u - P.ϑ0‖) atTop (𝓝 0) := by
  set B : ℕ → ℝ := fun n => ∑ a, |Δ n a| * |u a| + 2 * |Δ n P.iβ * L n| * |u P.iβ|
  have hB : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ a, |Δ n a| * |u a|) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ =>
        ((hΔ a).abs.mul_const |u a|)
      simpa using this
    have h2 := ((hΔL.abs.const_mul 2).mul_const |u P.iβ|)
    simpa [B] using h1.add h2
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hB
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have e : (P.cptN L Δ n u - P.ϑ0) a = Δ n a * u a + if a = P.iτ then 2 * L n * (Δ n P.iβ * u P.iβ) else 0 := by
    simp only [cptN, Pi.sub_apply, Pi.add_apply, P.cclm_coord]; ring
  rw [Real.norm_eq_abs, e]
  have hle : |Δ n a| * |u a| ≤ ∑ b, |Δ n b| * |u b| :=
    Finset.single_le_sum (f := fun b => |Δ n b| * |u b|) (fun b _ => by positivity) (Finset.mem_univ a)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  split_ifs
  · have : |2 * L n * (Δ n P.iβ * u P.iβ)| = 2 * |Δ n P.iβ * L n| * |u P.iβ| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul]; norm_num; ring
    simp only [B]; linarith
  · simp only [abs_zero, add_zero, B]
    have : 0 ≤ 2 * |Δ n P.iβ * L n| * |u P.iβ| := by positivity
    linarith

/-- **The chaos part of the pointwise nuisance remainder for `repQ`**: under `AllHyp`, for every `u` and `η ∈ H₁`,
`tr Dₙ(u,η)² → 0` (`hs2_nuisDm'_le` with `norm_Emat_incr_tendsto`, `hs2_mixed_tendsto`, `int_rdiff_sq_le`). Rates:
`Δₙ → 0`, `Δₙ,βLₙ → 0`, `Δₙ,βlog(1+Aₙ) → 0`, `bₙ → 0` and the tail rate of `μ_T` beyond `Aₙ`. -/
theorem nuisDm_trace_tendsto_repQ (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) {K Dm : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ Dm)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) (hΔL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    {cs : ℝ} (hcs : 0 < cs) (hK1 : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {pbar bbar : ℝ} (hbbar : 0 ≤ bbar) (hpb : 2 * bbar ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar)
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar))) atTop (𝓝 0))
    (hΔA : Tendsto (fun n => Δ n P.iβ * Real.log (1 + Atr n)) atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0)) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (Ha H₁ : Set (P2Vec r)),
      AllHyp ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
        (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂) U 𝒰 Ha H₁ →
      ∀ (u : Fin q → ℝ), ∀ η ∈ H₁,
        Tendsto (fun n => (nuisDm ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) n u η *
          nuisDm ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) n u η).trace)
          atTop (𝓝 0) := by
  intro U 𝒰 Ha H₁ hA u η hη
  obtain ⟨hP, hF1, -, -, -, -, -, hN1, -, -, hB⟩ := hA
  obtain ⟨-, h𝒰b, -, -, -, -, hη0a, -, hH₁, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨CN, hN1'⟩ := hN1
  have hηa : η ∈ Ha := hH₁ hη
  have hηH : η ∈ H := hB η hηa
  have hη0a' : P.η0 ∈ Ha := hη0a
  have hγ' := hSB.γ'_gt
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hγ0 : 0 ≤ γ' := by linarith
  have hu𝒰 : ∀ᶠ n in atTop, u ∈ 𝒰 n :=
    (h𝒰b ‖u‖).mono fun n hn => hn (mem_closedBall_zero_iff.2 le_rfl)
  have h0𝒰 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n :=
    (h𝒰b 0).mono fun n hn => hn (mem_closedBall_self le_rfl)
  have hucal : ∀ᶠ n in atTop, u ∈ P.calU L Δ Θc b n := by
    filter_upwards [hu𝒰, hN1'] with n hn hN'; exact (hN' u hn η hηa).1
  have h0cal : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ P.calU L Δ Θc b n := by
    filter_upwards [h0𝒰, hN1'] with n hn hN'; exact (hN' 0 hn η hηa).1
  have hσ := P.cptN_sub_tendsto L Δ hΔ hΔL u
  have hβeq : ∀ n, |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| = |Δ n P.iβ| * |u P.iβ| := fun n => by
    rw [P.cptN_beta, add_sub_cancel_left, abs_mul]
  have hβ0 : Tendsto (fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ|) atTop (𝓝 0) := by
    simp only [hβeq]; simpa using (hΔ P.iβ).abs.mul_const |u P.iβ|
  have hβ : Tendsto (fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| * Real.log (1 + Atr n)) atTop (𝓝 0) := by
    have h := hΔA.abs.mul_const |u P.iβ|
    rw [abs_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hA1] with n hA
    have hl : 0 ≤ Real.log (1 + Atr n) := Real.log_nonneg (by linarith)
    rw [hβeq, abs_mul, abs_of_nonneg hl]; ring
  have hE1 := P.norm_Emat_incr_tendsto hd L Kd x Δ Wh hN hcs hx hK1 hsep b hbbar hpb hs hbn Atr hA1 hrate
    hucal hσ hβ hηH
  have hE2 := P.norm_Emat_incr_tendsto hd L Kd x Δ Wh hN hcs hx hK1 hsep b hbbar hpb hs hbn Atr hA1 hrate
    hucal hσ hβ hN.η0mem
  have hz : ∀ n, P1CovData.Emat Wh n 0 P.η0 = 0 := fun n => P1CovData.Emat_zero_base Wh n
  simp only [hz, sub_zero] at hE2
  have hM := P.hs2_mixed_tendsto L Kd x Δ Wh hN hSB hK hdec hDm hdens (hucal.mono fun n hn => hn.1) hσ hβ0 hηH
  -- the Hilbert–Schmidt bounds of the nuisance increments
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ := fun n ω =>
    (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  have hb' : ∀ᶠ n in atTop, b n ≤ (γ' - d / 2) / 4 :=
    (hb0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (γ' - d / 2) / 4))).mono fun n hn => hn.le
  set Cd := C₀ * ((Real.exp ((1 + CF) * RΘ + BH) * (Real.exp K * K)) ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-(γ' + d / 2)))
  have hHS : ∀ᶠ n in atTop, hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0) ≤ Cd ∧
      hs2 (P1CovData.Emat Wh n 0 η) ≤ Cd := by
    filter_upwards [hucal, h0cal, hb'] with n hun h0n hbn'
    obtain ⟨i1, b1⟩ := P.int_rdiff_sq_le L Kd x Δ hN Wh hK hγ0 hdec (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' hun hηH
    obtain ⟨i2, b2⟩ := P.int_rdiff_sq_le L Kd x Δ hN Wh hK hγ0 hdec (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' h0n hηH
    have m1 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n u η).sub ((P.p1CovC L Kd x Δ).measurable_rE n u P.η0)
    have m2 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n 0 η ω - (P.p1CovC L Kd x Δ).rE n 0 P.η0 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n 0 η).sub ((P.p1CovC L Kd x Δ).measurable_rE n 0 P.η0)
    refine ⟨?_, ?_⟩
    · rw [P1CovData.Emat_sub_eq]
      exact (P1CovData.hs2_l2Mat_fst_le Wh n m1 i1).trans b1
    · have e : P1CovData.Emat Wh n 0 η = P1CovData.Emat Wh n 0 η - P1CovData.Emat Wh n 0 P.η0 := by
        rw [hz, sub_zero]
      rw [e, P1CovData.Emat_sub_eq]
      exact (P1CovData.hs2_l2Mat_fst_le Wh n m2 i2).trans b2
  -- the bound
  set c := c₁
  have hlim : Tendsto (fun n => 4 * (c⁻¹ ^ 4 * ‖P1CovData.Emat Wh n u P.η0‖ ^ 2 * Cd) +
      4 * (c⁻¹ ^ 2 * hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0 - P1CovData.Emat Wh n 0 η)) +
      2 * (c⁻¹ ^ 4 * ‖P1CovData.Emat Wh n u η - P1CovData.Emat Wh n 0 η‖ ^ 2 * Cd)) atTop (𝓝 0) := by
    have t1 := (((hE2.pow 2).const_mul (c⁻¹ ^ 4)).mul_const Cd).const_mul 4
    have t2 := (hM.const_mul (c⁻¹ ^ 2)).const_mul 4
    have t3 := (((hE1.pow 2).const_mul (c⁻¹ ^ 4)).mul_const Cd).const_mul 2
    simpa using (t1.add t2).add t3
  refine squeeze_zero' ?_ ?_ hlim
  · refine Eventually.of_forall fun n => ?_
    rw [P1CovData.trace_nuisDm_eq hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ) Wh n u η]
    exact hs2_nonneg _
  filter_upwards [hF1ev, hu𝒰, h0𝒰, hHS] with n hFn hun h0n hHSn
  rw [P1CovData.trace_nuisDm_eq hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ) Wh n u η]
  have hsa : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n u η).eigenvalues i := fun i => (hFn u hun η hηa i).1
  have hsb : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n 0 η).eigenvalues i := fun i => (hFn 0 h0n η hηa i).1
  have hsc : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n u P.η0).eigenvalues i :=
    fun i => (hFn u hun P.η0 hη0a' i).1
  refine (hs2_nuisDm'_le (P1CovData.Emat_isHermitian Wh n u η) (P1CovData.Emat_isHermitian Wh n 0 η)
    (P1CovData.Emat_isHermitian Wh n u P.η0) hc₁ hsa hsb hsc).trans ?_
  obtain ⟨h1, h2⟩ := hHSn
  have hc4 : 0 ≤ c⁻¹ ^ 4 := by positivity
  have e1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc4 (sq_nonneg ‖P1CovData.Emat Wh n u P.η0‖))
  have e3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg hc4 (sq_nonneg ‖P1CovData.Emat Wh n u η - P1CovData.Emat Wh n 0 η‖))
  linarith

end NlBetaFamily

end MLEJets.NlBeta
