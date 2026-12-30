import MLEJets.Bridge.P1CorVerifyPeriodicNumAsymp

/-!
# `cor:verify`(b), periodic designs, part 35: the numerator main term, two-sided, alias by alias

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound*, numerator (l.474-476). After
`trace_blockX_approx` the per-block numerator is `Σ_iλ_i∫_{C_h}A^{-2}|F(ω-k)|²Re(y'_i^*G'_h[g](ω)y'_i)`. Here this
cell integral is identified with its main term:

* **`integral_shift_eq_qnorm`**: `∫g(ω+v)|F(ω-k)|² = ∫g|F(·-(k+v))|²` (translation and `Fin d → ℝ ≃ E`);
* **`alias_cell_asymp`**: one alias, two-sided:
  `|∫_{C_h}g(ω+v)|F(ω-k)|² - (∫|F|²)g(k+v)| ≤ (C(1+c₀/h)^{-M'} + η)f(k+v)` for `|k| ≤ c₀/h`, `|k+v| ≥ ρ`
  (`cell_compl_le` + translation + `qform_asymp`), `C` independent of `η`, `ρ` independent of `h, k, v`;
* **`cell_num_asymp`**: summed over the aliases with weights `|u_q(y)|²` (integral-sum interchange on the cell):
  `|∫_{C_h}|F(ω-k)|²Re(y^*G'_h[g](ω)y) - (∫|F|²)Re(y^*G'_h[g](k)y)| ≤ (C(1+c₀/h)^{-M'} + η)Re(y^*G'_h[f](k)y)`
  when every alias `k_q = k + (2π/h)B^{-⊤}q` has `|k_q| ≥ ρ` (`alias_norm_ge`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory GaussianLean GaussianLean.Taper Matrix

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Translation**: `∫_{ℝ^d}g(ω+v)|F(ω-k)|² = qnorm g F (k+v)` (`g` read on `E`). -/
theorem integral_shift_eq_qnorm (g : (Fin d → ℝ) → ℝ) (F : E → ℂ) (k v : Fin d → ℝ) :
    ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 =
      qnorm (fun x : E => g (WithLp.ofLp x)) F (WithLp.toLp 2 (k + v)) := by
  set φ : (Fin d → ℝ) → ℝ := fun ω => g ω * ‖F (WithLp.toLp 2 (ω - (k + v)))‖ ^ 2
  have e : (fun ω => g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) = fun ω => φ (ω + v) := by
    funext ω; simp only [φ]; congr 4; abel
  rw [e, integral_add_right_eq_self φ v]
  unfold qnorm
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [φ, ← WithLp.toLp_sub]

/-- **One alias, two-sided** (main term of the numerator): `C` from the cell tail, `ρ` from `qform_asymp`. -/
theorem alias_cell_asymp {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → ∀ k v : Fin d → ℝ,
      ‖(WithLp.toLp 2 k : E)‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h →
      ρ ≤ ‖(WithLp.toLp 2 (k + v) : E)‖ →
      |(∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - (∫ ζ, ‖F ζ‖ ^ 2) * g (k + v)| ≤
        (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) * f (k + v) := by
  obtain ⟨C, hC0, hC⟩ := P.cell_compl_le hf hgm hSg hgf hF hc M' hM'
  have hgm' : Measurable fun x : E => g (WithLp.ofLp x) := hgm.comp (PiLp.continuous_ofLp 2 _).measurable
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := qform_asymp hf hgm' hSg (fun ω => hgf _) hslow hF hc η hη
  refine ⟨ρ, fun {h} hh k v hk hkv => ?_⟩
  have H1 := (hC hh k v hk).2
  have H2 := hρ _ hkv
  rw [← integral_shift_eq_qnorm] at H2
  have e : (∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - (∫ ζ, ‖F ζ‖ ^ 2) * g (k + v) =
      ((∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
        ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) +
      ((∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - g (k + v) * ∫ ζ, ‖F ζ‖ ^ 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := add_le_add H1 H2
  linarith

/-- **The numerator main term, summed over the aliases** (two-sided): with `w_q = |u_q(y)|²` and `k_q = k + v_q`,
`|∫_{C_h}|F(ω-k)|²Re(y^*G'_h[g](ω)y) - (∫|F|²)Re(y^*G'_h[g](k)y)| ≤ (C(1+c₀/h)^{-M'} + η)Re(y^*G'_h[f](k)y)`
for `|k| ≤ c₀/h` and all aliases `|k_q| ≥ ρ`; `C` independent of `η`, `ρ` independent of `h, k, y`. -/
theorem cell_num_asymp {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → ∀ k : Fin d → ℝ,
      ‖(WithLp.toLp 2 k : E)‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h →
      (∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h k q) : E)‖) →
      (∀ ω, Summable fun q => f (P.als h ω q)) → ∀ y : Fin p → ℂ,
      |(∫ ω in P.cell h, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re) -
          (∫ ζ, ‖F ζ‖ ^ 2) * (star y ⬝ᵥ (P.Gp h g k *ᵥ y)).re| ≤
        (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) * (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re := by
  obtain ⟨C, hC0, hA⟩ := P.alias_cell_asymp hf hgm hSg hgf hslow hF hc M' hM'
  have hfm : Measurable f := hf.meas.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  have hfpos : ∀ ω, 0 < f ω := fun ω => by simpa using hf.pos (WithLp.toLp 2 ω)
  obtain ⟨_Cg, -, hCg⟩ := P.cell_compl_le hf hgm hSg hgf hF hc M' hM'
  obtain ⟨_Cf, -, hCf⟩ := P.cell_compl_le (g := f) hf hfm zero_le_one
    (fun ω => by rw [one_mul, abs_of_pos (hfpos ω)]) hF hc M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh k hk hkq hsf y => ?_⟩
  set R := Real.pi / (2 * √(frob P.Bᵀ)) / h
  set W := ∫ ζ, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg fun ζ => by have := Taper.one_add_norm_pos ζ; positivity
  set N := ∫ ζ, ‖F ζ‖ ^ 2
  set w : (Fin d → ℤ) → ℝ := fun q => Complex.normSq (P.uq q y)
  have hw : ∀ q, 0 ≤ w q := fun q => Complex.normSq_nonneg _
  set vq : (Fin d → ℤ) → (Fin d → ℝ) := fun q => (2 * Real.pi / h) • P.dual q
  have hals : ∀ ω q, P.als h ω q = ω + vq q := fun _ _ => rfl
  have hsg : ∀ ω, Summable fun q => g (P.als h ω q) := fun ω =>
    Summable.of_norm_bounded ((hsf ω).mul_left Sg) fun q => by rw [Real.norm_eq_abs]; exact hgf _
  set Φ : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun q ω => w q * (g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2)
  have hpt : ∀ ω, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re = ∑' q, Φ q ω := by
    intro ω
    rw [P.quad_Gp hh.ne' (hsg ω) y, Complex.ofReal_re, ← tsum_mul_left]
    congr 1; funext q; simp only [Φ, w, hals]; ring
  have hint : ∀ q, Integrable (Φ q) (volume.restrict (P.cell h)) := fun q =>
    (((hCg hh k (vq q) hk).1).const_mul (w q)).integrableOn
  -- `∫_C ‖Φ_q‖ ≤ w_q S_g C_f W f(k_q)`
  have hnb : ∀ q, ∫ ω in P.cell h, ‖Φ q ω‖ ≤ w q * Sg * (Cf * f (P.als h k q) * W) := by
    intro q
    have hfi := (hCf hh k (vq q) hk).1
    calc ∫ ω in P.cell h, ‖Φ q ω‖
        ≤ ∫ ω in P.cell h, w q * Sg * (f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _)
            (hfi.const_mul _).integrableOn (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Φ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw q),
            abs_of_nonneg (sq_nonneg ‖F (WithLp.toLp 2 (ω - k))‖)]
          have := hgf (ω + vq q)
          have h2 : 0 ≤ ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 := sq_nonneg _
          calc w q * (|g (ω + vq q)| * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2)
              ≤ w q * (Sg * f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this h2) (hw q)
            _ = _ := by ring
      _ ≤ ∫ ω, w q * Sg * (f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) :=
          setIntegral_le_integral (hfi.const_mul _) (Filter.Eventually.of_forall fun ω => by
            have := hfpos (ω + vq q); have := hw q; positivity)
      _ = w q * Sg * qnorm (fun x : E => f (WithLp.ofLp x)) F (WithLp.toLp 2 (k + vq q)) := by
          rw [integral_const_mul, integral_shift_eq_qnorm]
      _ ≤ w q * Sg * (Cf * f (P.als h k q) * W) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw q) hSg)
          rw [hals]
          simpa using GaussianLean.TaperGrid.qnorm_le hf hF hc (WithLp.toLp 2 (k + vq q))
  have hsq := P.summable_quad_uq hh.ne' (hsf k) y
  have hsum : Summable fun q => ∫ ω in P.cell h, ‖Φ q ω‖ := by
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun ω => norm_nonneg _) hnb ?_
    refine (hsq.mul_left (Sg * Cf * W)).congr fun q => ?_
    simp only [w]; ring
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hsI : Summable fun q => ∫ ω in P.cell h, Φ q ω :=
    Summable.of_norm_bounded hsum fun q => norm_integral_le_integral_norm _
  have hsM : Summable fun q => w q * (N * g (k + vq q)) := by
    refine ((P.summable_quad_uq hh.ne' (hsg k) y).mul_left N).congr fun q => ?_
    simp only [w, hals]; ring
  have hL : (∫ ω in P.cell h, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re) =
      ∑' q, ∫ ω in P.cell h, Φ q ω := by
    rw [hswap]; exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hM : N * (star y ⬝ᵥ (P.Gp h g k *ᵥ y)).re = ∑' q, w q * (N * g (k + vq q)) := by
    rw [P.quad_Gp hh.ne' (hsg k) y, Complex.ofReal_re, ← tsum_mul_left]
    congr 1; funext q; simp only [w, hals]; ring
  have hR : (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re = ∑' q, w q * f (k + vq q) := by
    rw [P.quad_Gp hh.ne' (hsf k) y, Complex.ofReal_re]
    congr 1; funext q; simp only [w, hals]; ring
  rw [hL, hM, hR, ← hsI.tsum_sub hsM, ← tsum_mul_left]
  have hsR : Summable fun q => (C * (1 + R) ^ (-M') + η) * (w q * f (k + vq q)) := by
    refine (hsq.mul_left (C * (1 + R) ^ (-M') + η)).congr fun q => ?_
    simp only [w, hals]; ring
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hsR.hasSum fun q => ?_
  rw [Real.norm_eq_abs]
  have H := hρ hh k (vq q) hk (hkq q)
  have e : (∫ ω in P.cell h, Φ q ω) - w q * (N * g (k + vq q)) =
      w q * ((∫ ω in P.cell h, g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - N * g (k + vq q)) := by
    simp only [Φ]; rw [integral_const_mul]; ring
  rw [e, abs_mul, abs_of_nonneg (hw q)]
  calc w q * |(∫ ω in P.cell h, g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - N * g (k + vq q)|
      ≤ w q * ((C * (1 + R) ^ (-M') + η) * f (k + vq q)) := mul_le_mul_of_nonneg_left H (hw q)
    _ = _ := by ring

/-- `F(-·)` is rapidly decaying with `F`. -/
theorem rapidDecay_comp_neg {F : E → ℂ} (hF : Taper.RapidDecay F) : Taper.RapidDecay fun x => F (-x) :=
  fun N => by
    obtain ⟨C, hC0, hC⟩ := hF N
    exact ⟨C, hC0, fun ξ => by simpa [norm_neg] using hC (-ξ)⟩

/-- **The per-block numerator, main term** (l.474-476): for a Hermitian block symbol `𝔅_k = Σ_iλ_iu_iu_i^*`,
`|Re tr(𝔅_kX_k) - A^{-2}(∫|𝓕χ|²)Re tr(𝔅_kS^*G'_h[g](k)S)| ≤ Σ_i|λ_i|qErr(y_i)∫|g|
  + Σ_i|λ_i|A^{-2}(C(1+c₀/h)^{-M'} + η)Re((Su_i)^*G'_h[f](k)(Su_i))`
(`trace_blockX_approx` + `cell_num_asymp`); with `𝔅_k = S^*G'_h[g](k)S` the main term is `A^{-2}(∫|𝓕χ|²)tr𝔅_k²`. -/
theorem trace_blockX_main {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ,
      ‖(WithLp.toLp 2 k : E)‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h →
      (∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h k q) : E)‖) →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (S : Matrix (Fin p) (Fin p) ℂ) {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian),
      |(Bk * P.blockX h g χ k rr lam S).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) * (Bk * (Sᴴ * P.Gp h g k * S)).trace.re| ≤
        ∑ i, |hB.eigenvalues i| * (P.qErr h r N Cχ
          (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |g ω|) +
        ∑ i, |hB.eigenvalues i| * ((h ^ d * |P.B.det|)⁻¹ ^ 2 *
          ((C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) *
            (star (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) ⬝ᵥ
              (P.Gp h f k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))).re)) := by
  have hFn : Taper.RapidDecay fun x => angFT χ (-x) := rapidDecay_comp_neg hFr
  have hFnc : Continuous fun x : E => angFT χ (-x) := hFc.comp continuous_neg
  obtain ⟨C, hC0, hA⟩ := P.cell_num_asymp hf hgm hSg hgf hslow hFn hFnc M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 k hk hkq hsf {n} rr lam hcov hinj S Bk hB => ?_⟩
  have hs : ∀ ω, Summable fun q => |g (P.als h ω q)| := fun ω =>
    Summable.of_nonneg_of_le (fun q => abs_nonneg _) (fun q => hgf _) ((hsf ω).mul_left Sg)
  have H1 := P.trace_blockX_approx hh hh1 hr hrN rr lam hgm hgi hge hs hc hN hg hFc hCχ hF hcov hinj hk S hB
  set A2 := (h ^ d * |P.B.det|)⁻¹ ^ 2
  have hA2 : 0 ≤ A2 := by positivity
  set u : Fin p → Fin p → ℂ := fun i r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i
  have hDD : ∀ x : Fin p → ℂ, (P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, P.conj_mul_Dph, one_mulVec]
  have hNn : (∫ ζ, ‖angFT χ (-ζ)‖ ^ 2) = ∫ ζ, ‖angFT χ ζ‖ ^ 2 :=
    integral_neg_eq_self (fun ζ => ‖angFT χ ζ‖ ^ 2) volume
  set N0 := ∫ ζ, ‖angFT χ ζ‖ ^ 2
  -- per-eigenvector main term
  have hI : ∀ i, |(∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re| ≤
      A2 * ((C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h f k *ᵥ (S *ᵥ u i))).re) := by
    intro i
    have H := hρ hh k hk hkq hsf (S *ᵥ u i)
    rw [hNn] at H
    simp only [hDD]
    have e : (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) - A2 * N0 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re =
        A2 * ((∫ ω in P.cell h, ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) -
          N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by
      have hi : (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) =
          A2 * ∫ ω in P.cell h, ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
            (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [mul_assoc])
      rw [hi]; ring
    rw [e, abs_mul, abs_of_nonneg hA2]
    exact mul_le_mul_of_nonneg_left H hA2
  have hT : (Bk * (Sᴴ * P.Gp h g k * S)).trace.re =
      ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re := by
    rw [trace_herm_mul hB, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, quad_conjTranspose]
  rw [hT]
  set M := ∑ i, hB.eigenvalues i * ∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re
  have H2 : |M - A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re| ≤
      ∑ i, |hB.eigenvalues i| * (A2 * ((C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h f k *ᵥ (S *ᵥ u i))).re)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have e : hB.eigenvalues i * (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) =
        hB.eigenvalues i * ((∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left (hI i) (abs_nonneg _)
  have e3 : (Bk * P.blockX h g χ k rr lam S).trace.re -
      A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re =
      ((Bk * P.blockX h g χ k rr lam S).trace.re - M) +
      (M - A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by ring
  rw [e3]
  exact (abs_add_le _ _).trans (add_le_add H1 H2)

/-- A column of the eigenvector unitary is a unit vector. -/
theorem star_dot_eigvec {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} (hB : B.IsHermitian) (i : n) :
    star (fun r => (hB.eigenvectorUnitary : Matrix n n ℂ) r i) ⬝ᵥ
      (fun r => (hB.eigenvectorUnitary : Matrix n n ℂ) r i) = 1 := by
  have hU : star (hB.eigenvectorUnitary : Matrix n n ℂ) * (hB.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (R := Matrix n n ℂ) hB.eigenvectorUnitary.2
  have h : (star (hB.eigenvectorUnitary : Matrix n n ℂ) * (hB.eigenvectorUnitary : Matrix n n ℂ)) i i =
      (1 : Matrix n n ℂ) i i := by rw [hU]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  simp only [dotProduct, Pi.star_apply, Matrix.star_apply]

/-- **Whitened error weights**: if `S^*GS = 1` then `Re((Su_i)^*G(Su_i)) = 1` for the eigenvectors `u_i`. -/
theorem re_whiten_eigvec {S G : Matrix (Fin p) (Fin p) ℂ} (hS : Sᴴ * G * S = 1) {B : Matrix (Fin p) (Fin p) ℂ}
    (hB : B.IsHermitian) (i : Fin p) :
    (star (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) ⬝ᵥ
      (G *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))).re = 1 := by
  rw [← quad_conjTranspose, hS, one_mulVec, star_dot_eigvec, Complex.one_re]

/-- **The per-block numerator, whitened** (`S^*G'_h[f](k)S = 1`, the near-band normalisation of the test):
`|Re tr(𝔅_kX_k) - A^{-2}(∫|𝓕χ|²)Re tr(𝔅_kS^*G'_h[g](k)S)| ≤ Σ_i|λ_i|qErr(y_i)∫|g| + A^{-2}(C(1+c₀/h)^{-M'}+η)Σ_i|λ_i|`;
for `𝔅_k = S^*G'_h[g](k)S` the main term is `A^{-2}(∫|𝓕χ|²)tr𝔅_k²`. -/
theorem trace_blockX_main_whiten {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ,
      ‖(WithLp.toLp 2 k : E)‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h →
      (∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h k q) : E)‖) →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (S : Matrix (Fin p) (Fin p) ℂ), Sᴴ * P.Gp h f k * S = 1 →
      ∀ {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian),
      |(Bk * P.blockX h g χ k rr lam S).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) * (Bk * (Sᴴ * P.Gp h g k * S)).trace.re| ≤
        ∑ i, |hB.eigenvalues i| * (P.qErr h r N Cχ
          (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |g ω|) +
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) *
          ∑ i, |hB.eigenvalues i| := by
  obtain ⟨C, hC0, hA⟩ := P.trace_blockX_main hf hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 k hk hkq hsf {n} rr lam hcov hinj S hS Bk hB => ?_⟩
  refine (hρ hh hh1 k hk hkq hsf rr lam hcov hinj S hB).trans (le_of_eq ?_)
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [re_whiten_eigvec hS hB i]
  ring

/-- **The numerator of the taper test, summed over the blocks** (whitened, `S_m^*G'_h[f](k_m)S_m = 1`):
`|Re tr(𝔅U^*Σ[g]U) - A^{-2}(∫|𝓕χ|²)Σ_mRe tr(𝔅_mS_m^*G'_h[g](k_m)S_m)| ≤ Σ_m(Σ_i|λ_{m,i}|qErr(y_{m,i})∫|g|
  + A^{-2}(C(1+c₀/h)^{-M'}+η)Σ_i|λ_{m,i}|)`, `𝔅 = ⊕_m𝔅_m` (`trace_blkSym_taperCols` + `trace_blockX_main_whiten`). -/
theorem taperCols_num_main {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (L : ℝ) (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ}
        (e : Fin M ≃ K × Fin p) (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, ‖(WithLp.toLp 2 (WithLp.ofLp (lat L m)) : E)‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h) →
      (∀ m ∈ K, ∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h (WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      |(blkSym K e Bm * ((P.taperCols h χ L rr lam K S e)ᴴ *
          (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
            (fun ω => g (WithLp.ofLp ω))).map (fun x : ℝ => (x : ℂ)) * P.taperCols h χ L rr lam K S e)).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) *
            ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re| ≤
        ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErr h r N Cχ
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix _ _ ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|) := by
  obtain ⟨C, hC0, hA⟩ :=
    P.trace_blockX_main_whiten hf hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 hsf {n} rr lam hcov hinj L K S {M} e Bm hBm hK hKρ hSw => ?_⟩
  rw [P.trace_blkSym_taperCols, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact hρ hh hh1 _ (hK m hm) (hKρ m hm) hsf rr lam hcov hinj (S m) (hSw m hm) (hBm m)

end MLEJets.Periodic.PerPattern
