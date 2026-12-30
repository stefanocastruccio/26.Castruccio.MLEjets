import MLEJets.Bridge.P1CorVerifyPeriodicTaperAliasSep

/-!
# `cor:verify`(b), periodic designs, part 44: the sharp taper Gram bound with a general separation constant

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.466-476), frequencies in the shrunken Voronoi
cell. `TaperSharp` with the ball hypothesis `|k_m| ≤ c₀/h` replaced by the alias separation
`|(ω-k_m)_q| ≥ c` (`ω ∈ C_{h,Λ}`, `q ≠ 0`) for an arbitrary `c > 0`, and `c₀/h` replaced by `c` in the error terms
(through `taperCoef_sub_main_le_sep`). For `k_m ∈ (1−δ)C_{h,Λ}` the separation holds with `c = δπ/(h‖Bᵀ‖_F^{1/2})`
(`sep_of_smul_cell`), so the blocks may fill the cell up to a shell of relative width `δ`.

* **`taperGram_cross_approx_sep`**, **`taperGram_sharp_le_sep`**, **`taperGram_sharp_whiten_sep`**,
  **`taperGram_sharp_op_sep`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The Gram form of a combination of blocks, reduced to the `q = 0` cross form**: for blocks `k_m` (`m ∈ K`,
`|k_m| ≤ c₀/h`) and `y_m ∈ ℂ^p`, with `V = Σ_m v_{y_m}^{k_m}`, `y'_m = D(k_m)^*y_m`, `Y = Σ_m‖y_m‖₁`,
`|Re(V^*Σ[f]V) - ∫_C Re(Σ_{m,l}A^{-2}\bar F_mF_l·y'_m^*G'_h(ω)y'_l)| ≤ (Ye(2Ym + Ye) + YmYe)∫|f|`. -/
theorem taperGram_cross_approx_sep {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {ι : Type*} (K : Finset ι) (k : ι → Fin d → ℝ)
    {c₀ : ℝ} (hc0 : 0 < c₀)
    (hsep : ∀ m ∈ K, ∀ ω ∈ P.cell h, ∀ q, q ≠ 0 → c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - k m) q) : E)‖) (y : ι → Fin p → ℂ) :
    |(∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h χ (k m) rr lam (y m) j) *
        (∑ m ∈ K, P.taperVecY h χ (k m) rr lam (y m) j') *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re -
      ∫ ω in P.cell h, (∑ m ∈ K, ∑ l ∈ K, (((h ^ d * |P.B.det|)⁻¹ ^ 2 : ℝ) : ℂ) *
        ((starRingEnd ℂ) (angFT χ (-WithLp.toLp 2 (ω - k m))) * angFT χ (-WithLp.toLp 2 (ω - k l))) *
          (star ((P.Dph h (k m))ᴴ *ᵥ y m) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h (k l))ᴴ *ᵥ y l)))).re| ≤
      ((∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        ((∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + (∑ m ∈ K, nrm1 (y m)) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        (∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * ((∑ m ∈ K, nrm1 (y m)) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω| := by
  set e := (h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
    (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  set mm := (h ^ d * |P.B.det|)⁻¹ * Cχ
  set Y := ∑ m ∈ K, nrm1 (y m)
  have hN0 : 0 ≤ N := (Nat.cast_nonneg d).trans hN.le
  have hA : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
  have hm : 0 ≤ mm := by positivity
  have he : 0 ≤ e := by
    have := GaussianLean.foldOneConst_nonneg (d := d) (s := r) zero_le_one
    have hF0 := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
    positivity
  have hY : 0 ≤ Y := Finset.sum_nonneg fun m _ => nrm1_nonneg _
  set V : Fin n → ℂ := fun j => ∑ m ∈ K, P.taperVecY h χ (k m) rr lam (y m) j
  set ψ : (Fin d → ℝ) → Fin p → ℂ := fun ω s => ∑ m ∈ K, y m s * P.taperMain h χ s (k m) ω
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun s => Continuous.measurable ?_
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (P.continuous_taperMain h hFc s (k m))
  have hfib : ∀ ω, ∑ j, V j • P.cf h (rr j) (lam j) ω =
      fun s => ∑ m ∈ K, y m s * P.taperCoef h χ s (k m) ω := by
    intro ω
    have e1 : ∑ j, V j • P.cf h (rr j) (lam j) ω =
        ∑ m ∈ K, ∑ j, P.taperVecY h χ (k m) rr lam (y m) j • P.cf h (rr j) (lam j) ω := by
      simp only [V, Finset.sum_smul]
      exact Finset.sum_comm
    rw [e1]
    simp only [fun m => P.taper_fibre_y h rr lam χ hcov hinj (k m) (y m) ω]
    funext s
    simp [Finset.sum_apply]
  have he' : ∀ ω ∈ P.cell h, nrm1 (∑ j, V j • P.cf h (rr j) (lam j) ω - ψ ω) ≤ Y * e := by
    intro ω hω
    rw [hfib]
    unfold nrm1
    simp only [Y, nrm1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    simp only [ψ, Pi.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (P.taperCoef_sub_main_le_sep hh hh1 hr hrN s hc hN hg hCχ hF hc0 (hsep m hm ω hω)) (norm_nonneg _)
  have hM : ∀ ω ∈ P.cell h, nrm1 (ψ ω) ≤ Y * mm := by
    intro ω _
    simp only [Y, nrm1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (P.norm_taperMain_le hh s hCχ hF hN0 (k m) ω) (norm_nonneg _)
  have h0 := P.cellForm_approx hh.ne' rr lam hfm hfi hfe hs V V hψ hψ he' he' hM hM (by positivity)
    (by positivity) (by positivity) (by positivity)
  have hbil : ∀ ω, bil (P.G h f ω) (ψ ω) (ψ ω) = (∑ m ∈ K, ∑ l ∈ K,
      (((h ^ d * |P.B.det|)⁻¹ ^ 2 : ℝ) : ℂ) *
        ((starRingEnd ℂ) (angFT χ (-WithLp.toLp 2 (ω - k m))) * angFT χ (-WithLp.toLp 2 (ω - k l))) *
          (star ((P.Dph h (k m))ᴴ *ᵥ y m) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h (k l))ᴴ *ᵥ y l)))).re := by
    intro ω
    simp only [← P.taperMain_cross_quad h f χ]
    unfold bil
    congr 1
    simp only [ψ, dotProduct, mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Finset.sum_mul,
      Finset.mul_sum]
    have hswap : ∀ T : Fin p → Fin p → ι → ι → ℂ,
        ∑ r, ∑ s, ∑ l ∈ K, ∑ m ∈ K, T s r l m = ∑ m ∈ K, ∑ l ∈ K, ∑ r, ∑ s, T s r l m := by
      intro T
      calc ∑ r, ∑ s, ∑ l ∈ K, ∑ m ∈ K, T s r l m = ∑ r, ∑ s, ∑ m ∈ K, ∑ l ∈ K, T s r l m :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ r, ∑ m ∈ K, ∑ s, ∑ l ∈ K, T s r l m := Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ m ∈ K, ∑ r, ∑ s, ∑ l ∈ K, T s r l m := Finset.sum_comm
        _ = ∑ m ∈ K, ∑ r, ∑ l ∈ K, ∑ s, T s r l m :=
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ m ∈ K, ∑ l ∈ K, ∑ r, ∑ s, T s r l m := Finset.sum_congr rfl fun m _ => Finset.sum_comm
    refine (hswap fun s r l m => (starRingEnd ℂ) (y m r) * (starRingEnd ℂ) (P.taperMain h χ r (k m) ω) *
      (P.G h f ω r s * (y l s * P.taperMain h χ s (k l) ω))).trans ?_
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  simp only [hbil] at h0
  convert h0 using 2

/-- **The sharp upper bound for the taper Gram form over many blocks** (`thm:gdperiodic`, lower bound,
l.466-476, `gd-lem:taperc`(3) with the sharp constant): for a real taper `χ` (`|χ| ≤ B`, support in a cube of side
`L`), a density `f` with `ass:tr-density`(i)-(ii), and every `η > 0`, there is `ρ` such that for all `h ∈ (0,1]`,
lattice blocks `k_m = (2π/L)m` (`m ∈ K`, `|k_m| ≤ c₀/h`, all aliases `k_m + (2π/h)B^{-⊤}q` of norm `≥ ρ`) and
`y_m ∈ ℂ^p`, with `V = Σ_mv_{y_m}^{k_m}`, `y'_m = D(k_m)^*y_m`:
`Re(V^*Σ[f]V) ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·A^{-2}Σ_mRe(y'_m^*G'_h(k_m)y'_m) + ε_h`,
`ε_h = (Ye(2Ym + Ye) + YmYe)∫|f|`, `Y = Σ_m‖y_m‖₁`, `e = O(h^{N-r})`. -/
theorem taperGram_sharp_le_sep {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {c₀ : ℝ}, 0 < c₀ →
      (∀ m ∈ K, ∀ ω ∈ P.cell h, ∀ q, q ≠ 0 →
        c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖) →
      ∀ y : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam (y m) j) *
        (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam (y m) j') *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ∑ m ∈ K, (star ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m) ⬝ᵥ
            (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m))).re) +
      ((∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        ((∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + (∑ m ∈ K, nrm1 (y m)) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        (∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * ((∑ m ∈ K, nrm1 (y m)) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω| := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.main_cell_le hf hii hχ hne a hL hsupp hB η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {c₀} hc₀ hK hKρ y => ?_⟩
  have H1 := P.taperGram_cross_approx_sep hh hh1 hr hrN rr lam hfm hfi hfe hsa hc hN hg
    hχ.cplx.continuous_angFT hCχ hF hcov hinj K (fun m => WithLp.ofLp (lat L m)) hc₀ hK y
  set A := (h ^ d * |P.B.det|)⁻¹
  have H2 := hρ hh.ne' K hKρ hs (fun _ => ((A : ℝ) : ℂ))
    (fun m => (P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m)
  have e : ∀ ω, (∑ m ∈ K, ∑ l ∈ K, (((A ^ 2 : ℝ)) : ℂ) *
        ((starRingEnd ℂ) (angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L m)))) *
          angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l)))) *
          (star ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m) ⬝ᵥ
            (P.Gp h f ω *ᵥ ((P.Dph h (WithLp.ofLp (lat L l)))ᴴ *ᵥ y l)))).re =
      (∑ m ∈ K, ∑ l ∈ K,
        (starRingEnd ℂ) ((A : ℂ) * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L m)))) *
          ((A : ℂ) * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l)))) *
          (star ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m) ⬝ᵥ
            (P.Gp h f ω *ᵥ ((P.Dph h (WithLp.ofLp (lat L l)))ᴴ *ᵥ y l)))).re := fun ω => by
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  simp only [e] at H1
  have hA2 : ‖((A : ℝ) : ℂ)‖ ^ 2 = A ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hA2, ← Finset.mul_sum] at H2
  have := (abs_le.1 H1).2
  linarith

/-- **The sharp upper bound, whitened**: with `S_m^*G'_h(k_m)S_m = 1` and `y_m = D(k_m)S_mz_m`,
`Re(V^*Σ[f]V) ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·A^{-2}Σ_m|z_m|² + ε_h`: the Gram matrix of the whitened test vectors is
`⪯ (A^{-2}(2π)^dL^dB²(1+O(η)) + ε_h)·I`. -/
theorem taperGram_sharp_whiten_sep {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {c₀ : ℝ}, 0 < c₀ →
      (∀ m ∈ K, ∀ ω ∈ P.cell h, ∀ q, q ≠ 0 →
        c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖) →
      ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      ∀ z : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j) *
        (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j') *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re) +
      ((∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        ((∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) +
          (∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        (∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) *
          ((∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω| := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.taperGram_sharp_le_sep hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {c₀} hc₀ hK hKρ S hS z => ?_⟩
  have H := hρ hh hh1 hs hsa rr lam hcov hinj K hc₀ hK hKρ
    (fun m => P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))
  have e : ∑ m ∈ K, (star ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ
      (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) ⬝ᵥ
      (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ
        (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))))).re = ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re :=
    Finset.sum_congr rfl fun m hm => P.quad_whiten (hS m hm) (z m)
  rwa [e] at H

/-- **The operator form of the sharp upper bound**: if moreover `G'_h(k_m) ⪰ cI` (`c > 0`), the Gram form of the
whitened test vectors satisfies `Re(V^*Σ[f]V) ≤ (C_ηA^{-2} + E_h|K|p/c)Σ_m|z_m|²`, with
`C_η = (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²` and `E_h = (e(m+e) + me)∫|f|`, `e = O(A^{-1}h^{N-r})`, `m = A^{-1}C_χ`:
the input `h1` of `trace_info_ge_test_complex_op`. -/
theorem taperGram_sharp_op_sep {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {c₀ : ℝ}, 0 < c₀ →
      (∀ m ∈ K, ∀ ω ∈ P.cell h, ∀ q, q ≠ 0 →
        c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ z : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j) *
        (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j') *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      ((L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          (h ^ d * |P.B.det|)⁻¹ ^ 2 +
        (((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
          ((h ^ d * |P.B.det|)⁻¹ * Cχ + (h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) +
          (h ^ d * |P.B.det|)⁻¹ * Cχ * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) * (∫ ω, |f ω|) * (K.card * (p / c))) *
        ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.taperGram_sharp_whiten_sep hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {c₀} hc₀ hK hKρ {c} hc0 S hS hA z => ?_⟩
  have H := hρ hh hh1 hs hsa rr lam hcov hinj K hc₀ hK hKρ S hS z
  have hY := P.sum_nrm1_sq_le hc0 K (fun m => WithLp.ofLp (lat L m)) S hS hA z
  set e := (h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
    (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  set mm := (h ^ d * |P.B.det|)⁻¹ * Cχ
  set Y := ∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))
  set Z := ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re
  set I := ∫ ω, |f ω|
  have hA0 : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
  have hm : 0 ≤ mm := by positivity
  have he : 0 ≤ e := by
    have := GaussianLean.foldOneConst_nonneg (d := d) (s := r) zero_le_one
    have hF0 := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
    positivity
  have hI : 0 ≤ I := integral_nonneg fun ω => abs_nonneg _
  have hE : 0 ≤ (e * (mm + e) + mm * e) * I := by positivity
  have e1 : (Y * e * (Y * mm + Y * e) + Y * mm * (Y * e)) * I = Y ^ 2 * ((e * (mm + e) + mm * e) * I) := by ring
  rw [e1] at H
  have h2 := mul_le_mul_of_nonneg_right hY hE
  nlinarith [h2]

end MLEJets.Periodic.PerPattern
