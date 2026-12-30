import MLEJets.Bridge.P1CorVerifyPeriodicTaperOp

/-!
# `cor:verify`(b), periodic designs, part 33: a quantitative lower bound for `G'_h(k)`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound*: the `‖y‖₁` error weight of the whitened test
vectors is `≤ p|z|²/λ_min(G'_h(k))` (`whiten_l1_sq_le`, `sum_nrm1_sq_le`), so a lower bound for `λ_min` in terms of
the density on finitely many aliases is needed. The phases `u_q(y) = y·c_q` do not depend on `ω` or `h`; for offsets
distinct modulo `Λ` the `c_q` span `ℂ^p`, hence finitely many of them do, with a frame constant `c₀ > 0`:
`c₀|y|² ≤ Σ_{q∈Q₀}|u_q(y)|²` (`exists_uq_frame`). Then `G'_h(k) ⪰ c₀·min_{q∈Q₀}f(k_q)·I` (`quad_Gp_ge`).

Pattern-level (`MLEJets.Periodic.PerPattern`):
* `cq`, `uq_eq_dot`; `uq_all_zero`: `u_q(y) = 0` for all `q` forces `y = 0`;
* **`exists_uq_frame`**: a finite frame `Q₀` with constant `c₀ > 0`;
* **`quad_Gp_ge`**: `m·c₀|v|² ≤ Re(v^*G'_h(k)v)` when `f(k_q) ≥ m ≥ 0` on `Q₀` and `f ≥ 0` on the aliases;
* **`exists_Gp_ge`**: the combination, `∃ Q₀ c₀ > 0` uniform in `h, k, f`;
* **`alias_norm_ge`**: for `hρ√‖Bᵀ‖_F ≤ 3π/2`, blocks with `ρ ≤ |λ_m| ≤ c₀/h` have all aliases of norm `≥ ρ`;
* `sharpG`, **`taperCols_info_ge_sharp`**: the lower half of `thm:gdperiodic` at fixed `h` with the sharp constant,
  `(Re tr(𝔅U^*Σ̇U))²/(g²·2Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`, `g = C_ηA^{-2} + E_h|K|p/c`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open Matrix GaussianLean.Taper

variable {d p : ℕ} (P : PerPattern d p)

/-- The phase vector `c_q = (e^{-2πi q·x_s})_s`, so that `u_q(y) = y·c_q`. -/
def cq (k : Fin d → ℤ) : Fin p → ℂ :=
  fun s => Complex.exp (-(Complex.I * ((2 * Real.pi * (P.dual k ⬝ᵥ P.x s) : ℝ) : ℂ)))

lemma uq_eq_dot (k : Fin d → ℤ) (y : Fin p → ℂ) : P.uq k y = y ⬝ᵥ P.cq k := rfl

/-- `u_q(y) = 0` for every `q` forces `y = 0` (offsets distinct modulo `Λ`). -/
lemma uq_all_zero (hD : P.Distinct) (y : Fin p → ℂ) (hz : ∀ k, P.uq k y = 0) : y = 0 := by
  have hinj : Function.Injective (P.Dph 1 0 *ᵥ ·) := by
    intro a b hab
    have := congrArg ((P.Dph 1 0)ᴴ *ᵥ ·) hab
    simpa only [mulVec_mulVec, P.conj_mul_Dph, one_mulVec] using this
  have h0 := P.zq_all_zero hD one_ne_zero 0 (P.Dph 1 0 *ᵥ y) fun k => by
    rw [P.zq_Dph one_ne_zero]; exact hz k
  exact hinj (show P.Dph 1 0 *ᵥ y = P.Dph 1 0 *ᵥ 0 by rw [h0, mulVec_zero])

/-- **A finite frame of phases**: there are finitely many aliases `Q₀` and `c₀ > 0` with
`c₀Σ_j|y_j|² ≤ Σ_{q∈Q₀}|u_q(y)|²` for all `y`. -/
theorem exists_uq_frame (hD : P.Distinct) :
    ∃ Q₀ : Finset (Fin d → ℤ), ∃ c₀ > 0, ∀ y : Fin p → ℂ,
      c₀ * ∑ j, ‖y j‖ ^ 2 ≤ ∑ q ∈ Q₀, Complex.normSq (P.uq q y) := by
  classical
  obtain ⟨t, hts, -, hspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range P.cq)
  -- choose an alias for each vector of `t`
  let g : (Fin p → ℂ) → Fin d → ℤ := fun w => if hw : ∃ q, P.cq q = w then hw.choose else 0
  have hg : ∀ w ∈ t, P.cq (g w) = w := fun w hw => by
    have hw' : ∃ q, P.cq q = w := hts hw
    simp only [g, hw', dite_true]
    exact hw'.choose_spec
  have hginj : Set.InjOn g t := fun a ha b hb hab => by rw [← hg a ha, ← hg b hb, hab]
  set Q₀ := t.image g
  set ψ : (Fin p → ℂ) → ℝ := fun y => ∑ q ∈ Q₀, Complex.normSq (P.uq q y)
  have hψt : ∀ y, ψ y = ∑ w ∈ t, Complex.normSq (y ⬝ᵥ w) := fun y => by
    simp only [ψ, Q₀]
    rw [Finset.sum_image hginj]
    exact Finset.sum_congr rfl fun w hw => by rw [uq_eq_dot, hg w hw]
  -- `ψ y = 0` forces `y = 0`
  have hker : ∀ y, ψ y = 0 → y = 0 := fun y hy => by
    rw [hψt] at hy
    have h0 : ∀ w ∈ t, y ⬝ᵥ w = 0 := fun w hw => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => Complex.normSq_nonneg (y ⬝ᵥ w)).1 hy w hw
      exact Complex.normSq_eq_zero.1 this
    refine P.uq_all_zero hD y fun k => ?_
    rw [uq_eq_dot]
    have hk : P.cq k ∈ Submodule.span ℂ (t : Set (Fin p → ℂ)) := by
      rw [hspan]; exact Submodule.subset_span ⟨k, rfl⟩
    refine Submodule.span_induction (p := fun w _ => y ⬝ᵥ w = 0) (fun w hw => h0 w hw) ?_ ?_ ?_ hk
    · exact dotProduct_zero y
    · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
    · intro a b _ hb; rw [dotProduct_smul, hb, smul_zero]
  have hψc : Continuous ψ := by
    refine continuous_finsetSum _ fun q _ => Complex.continuous_normSq.comp ?_
    exact continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const
  have hhom : ∀ (a : ℂ) y, ψ (a • y) = Complex.normSq a * ψ y := fun a y => by
    simp only [ψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [uq_eq_dot, uq_eq_dot, smul_dotProduct, smul_eq_mul, Complex.normSq_mul]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    exact ⟨∅, 1, one_pos, fun y => by simp⟩
  -- minimum of `ψ` on the unit sphere
  have hne : (Metric.sphere (0 : Fin p → ℂ) 1).Nonempty := by
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    exact NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : Fin p → ℂ) 1).exists_isMinOn hne hψc.continuousOn
  have hy₀0 : y₀ ≠ 0 := by
    intro h0; rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at hy₀; exact zero_ne_one hy₀
  have hψ0 : 0 < ψ y₀ := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (fun h => hy₀0 (hker y₀ h.symm))
  refine ⟨Q₀, ψ y₀ / p, div_pos hψ0 (Nat.cast_pos.2 hp), fun y => ?_⟩
  show ψ y₀ / p * ∑ j, ‖y j‖ ^ 2 ≤ ψ y
  rcases eq_or_ne y 0 with rfl | hy
  · simp [ψ, uq_eq_dot]
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hs : ((‖y‖⁻¹ : ℝ) : ℂ) • y ∈ Metric.sphere (0 : Fin p → ℂ) 1 := by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hny.le),
      inv_mul_cancel₀ hny.ne']
  have h1 : ψ y₀ ≤ ψ (((‖y‖⁻¹ : ℝ) : ℂ) • y) := hmin hs
  rw [hhom, Complex.normSq_ofReal] at h1
  -- `Σ|y_j|² ≤ p‖y‖²`
  have h2 : ∑ j, ‖y j‖ ^ 2 ≤ p * ‖y‖ ^ 2 := by
    calc ∑ j, ‖y j‖ ^ 2 ≤ ∑ _j : Fin p, ‖y‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y j) 2
      _ = p * ‖y‖ ^ 2 := by simp
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have h3 : ψ y₀ * ‖y‖ ^ 2 ≤ ψ y := by
    have e : ‖y‖⁻¹ * ‖y‖⁻¹ * ψ y * ‖y‖ ^ 2 = ψ y := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y‖)]
  calc ψ y₀ / p * ∑ j, ‖y j‖ ^ 2 ≤ ψ y₀ / p * (p * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hψ0.le hp'.le)
    _ = ψ y₀ * ‖y‖ ^ 2 := by field_simp
    _ ≤ ψ y := h3

/-- **Lower bound for `G'_h(k)` on a frame**: if `f(k_q) ≥ m ≥ 0` for `q ∈ Q₀` and `f(k_q) ≥ 0` for all aliases,
and `c₀|y|² ≤ Σ_{q∈Q₀}|u_q(y)|²`, then `m·c₀|v|² ≤ Re(v^*G'_h(k)v)`. -/
theorem quad_Gp_ge {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {k : Fin d → ℝ}
    (hs : Summable fun q => f (P.als h k q)) (hf0 : ∀ q, 0 ≤ f (P.als h k q)) (Q₀ : Finset (Fin d → ℤ))
    {c₀ m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ q ∈ Q₀, m ≤ f (P.als h k q))
    (hc₀ : ∀ y : Fin p → ℂ, c₀ * ∑ j, ‖y j‖ ^ 2 ≤ ∑ q ∈ Q₀, Complex.normSq (P.uq q y)) (v : Fin p → ℂ) :
    m * c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f k *ᵥ v)).re := by
  rw [P.quad_Gp hh hs, Complex.ofReal_re, MLEJets.Periodic.re_star_dot_self, mul_assoc]
  have hsum := P.summable_quad_uq hh hs v
  calc m * (c₀ * ∑ j, ‖v j‖ ^ 2) ≤ m * ∑ q ∈ Q₀, Complex.normSq (P.uq q v) :=
        mul_le_mul_of_nonneg_left (hc₀ v) hm0
    _ = ∑ q ∈ Q₀, m * Complex.normSq (P.uq q v) := Finset.mul_sum _ _ _
    _ ≤ ∑ q ∈ Q₀, f (P.als h k q) * Complex.normSq (P.uq q v) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hm q hq) (Complex.normSq_nonneg _)
    _ ≤ ∑' q, f (P.als h k q) * Complex.normSq (P.uq q v) :=
        hsum.sum_le_tsum Q₀ fun q _ => mul_nonneg (hf0 q) (Complex.normSq_nonneg _)

/-- **`λ_min(G'_h(k)) ≥ c₀·min_{q∈Q₀}f(k_q)`** with a finite alias set `Q₀` and `c₀ > 0` depending only on the
pattern. -/
theorem exists_Gp_ge (hD : P.Distinct) :
    ∃ Q₀ : Finset (Fin d → ℤ), ∃ c₀ > 0, ∀ {h : ℝ}, h ≠ 0 → ∀ {f : (Fin d → ℝ) → ℝ} {k : Fin d → ℝ},
      (Summable fun q => f (P.als h k q)) → (∀ q, 0 ≤ f (P.als h k q)) → ∀ {m : ℝ}, 0 ≤ m →
      (∀ q ∈ Q₀, m ≤ f (P.als h k q)) → ∀ v : Fin p → ℂ,
      m * c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f k *ᵥ v)).re := by
  obtain ⟨Q₀, c₀, hc₀, H⟩ := P.exists_uq_frame hD
  exact ⟨Q₀, c₀, hc₀, fun {_} hh {_} {_} hs hf0 {_} hm0 hm v => P.quad_Gp_ge hh hs hf0 Q₀ hm0 hm H v⟩

/-- **The far aliases stay far**: for `0 < h` with `hρ√‖Bᵀ‖_F ≤ 3π/2`, blocks `|λ_m| ≤ π/(2√‖Bᵀ‖_F h)` with
`|λ_m| ≥ ρ` have all their aliases `λ_m + (2π/h)B^{-⊤}q` of norm `≥ ρ` (the hypothesis of `taperGram_sharp_op`). -/
theorem alias_norm_ge {h ρ L : ℝ} (hh : 0 < h) (hhρ : h * ρ * √(frob P.Bᵀ) ≤ 3 * Real.pi / 2)
    {K : Finset (Fin d → ℤ)}
    (hK : ∀ m ∈ K, ‖lat L m‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h) (hKρ : ∀ m ∈ K, ρ ≤ ‖lat L m‖) :
    ∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖ := by
  intro q m hm
  have h0 : P.dualE h 0 = 0 := by
    simp [dualE, dual]
  rcases eq_or_ne q 0 with rfl | hq
  · have e : WithLp.toLp 2 ((2 * Real.pi / h) • P.dual 0) = (0 : EuclideanSpace ℝ (Fin d)) := h0
    rw [e, add_zero]; exact hKρ m hm
  have hv := P.norm_dualE_sub_ge hh hq
  rw [h0, sub_zero] at hv
  have hF := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
  have htri : ‖P.dualE h q‖ - ‖lat L m‖ ≤ ‖lat L m + P.dualE h q‖ := by
    have := norm_sub_norm_le (P.dualE h q) (-(lat L m))
    rw [norm_neg, sub_neg_eq_add, add_comm] at this
    exact this
  have hK' := hK m hm
  have key : ρ ≤ 2 * Real.pi / h / √(frob P.Bᵀ) - Real.pi / (2 * √(frob P.Bᵀ)) / h := by
    have e : 2 * Real.pi / h / √(frob P.Bᵀ) - Real.pi / (2 * √(frob P.Bᵀ)) / h =
        (3 * Real.pi / 2) / (h * √(frob P.Bᵀ)) := by field_simp; ring
    rw [e, le_div_iff₀ (mul_pos hh hF)]
    linarith
  show ρ ≤ ‖lat L m + P.dualE h q‖
  linarith

section Assembled

open MeasureTheory GaussianLean.Poisson

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The operator constant of `taperGram_sharp_op`: `g = C_ηA^{-2} + E_h|K|p/c`. -/
def sharpG (h r N Cχ L Bχ Iχ η If : ℝ) (Kc : ℕ) (c : ℝ) : ℝ :=
  (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ) * (h ^ d * |P.B.det|)⁻¹ ^ 2 +
    (((h ^ d * |P.B.det|)⁻¹ * (Cχ * (Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
      ((h ^ d * |P.B.det|)⁻¹ * Cχ + (h ^ d * |P.B.det|)⁻¹ * (Cχ * (Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) +
      (h ^ d * |P.B.det|)⁻¹ * Cχ * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) * If * (Kc * (p / c))

/-- **The lower half of `thm:gdperiodic` at fixed `h`, with the sharp constant** (l.465-478): for the whitened
taper test matrix `U` (blocks `k_m = (2π/L)m ∈ K`, `G'_h(k_m) ⪰ cI`, `S_m^*G'_h(k_m)S_m = 1`) and a Hermitian symbol
`𝔅`, `(Re tr(𝔅U^*Σ̇U))²/(g²·2Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`, `Σ = Σ[f]`, with
`g = sharpG = (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²A^{-2} + E_h|K|p/c` (`taperGram_sharp_op` + `taperCols_info_ge`). -/
theorem taperCols_info_ge_sharp {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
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
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, ‖lat L m‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p) {Sd : Matrix (Fin n) (Fin n) ℝ},
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef → Sdᵀ = Sd →
      ∀ {Bc : Matrix (Fin M) (Fin M) ℂ}, Bc.IsHermitian → 0 < (Bc * Bc).trace.re →
      0 < P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c →
      (Bc * ((P.taperCols h (cplx χ) L rr lam K S e)ᴴ * Sd.map (fun x : ℝ => (x : ℂ)) *
          P.taperCols h (cplx χ) L rr lam K S e)).trace.re ^ 2 /
          (P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c ^ 2 * (2 * (Bc * Bc).trace.re)) ≤
        ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ * Sd *
          (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
            (fun ω => f (WithLp.ofLp ω)))⁻¹ * Sd).trace := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.taperGram_sharp_op hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K hK hKρ {c} hc0 S hS hA {M} e {Sd} hSg hSd {Bc} hBh hBt
    hg0 => ?_⟩
  exact P.taperCols_info_ge h (cplx χ) L rr lam K S hSg hSd hg0
    (fun z => hρ hh hh1 hs hsa rr lam hcov hinj K hK hKρ hc0 S hS hA z) e hBh hBt

end Assembled

end MLEJets.Periodic.PerPattern
