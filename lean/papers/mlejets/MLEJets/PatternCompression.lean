import MLEJets.Part1Lower
import GaussianLean.Matrices.GramCompression

/-!
# `prop:gdpattern`: the fibre representation and the compression (domination) bound

Paper: `supp/part1.tex`, Section `sec:gdperiodic` (definition of `G_h`) and the proof of Proposition
`prop:gdpattern` ("For domination, `G_h^{-1/2}∂_jG_hG_h^{-1/2}` is the compression to a `p`-dimensional subspace of
the fibre of multiplication by `s_j(ω_q)`, of norm at most `sup_q|s_j(ω_q)| ≤ C(1+|ω|)^{-γ_j}` on the Voronoi cell, so
the integrand is at most `Cph^{γ_j+γ_k}|w|^{-γ_j-γ_k}`").

The alias set `Λ*` is an arbitrary index type `ι` with an enumeration `L : ι → ℝ^d` of the dual lattice, the aliases
are `ω_q = ω + (2π/h)L_q`, and
  `G_h(ω)_{rs} = ∑'_q f(ω_q) e^{i⟨ω_q, h(x_r - x_s)⟩}`,  `∂G_h(ω)_{rs} = ∑'_q f(ω_q)s(ω_q) e^{i⟨ω_q, h(x_r - x_s)⟩}`.

* `Gper_eq_gramC`, `Mper_eq_gramOp`: the fibre representation — `G_h(ω)` is the Gram matrix of the vectors
  `z_r = (√f(ω_q) e^{-i⟨ω_q,hx_r⟩})_q ∈ ℓ²(Λ*)` and `∂G_h(ω)` is the compression of multiplication by `s(ω_q)`;
* `norm_infoTr_Gper_le`: `|tr(G_h⁻¹∂_jG_hG_h⁻¹∂_kG_h)(ω)| ≤ p a_j a_k` when `|s_j(ω_q)| ≤ a_j` for all `q`;
* `per_dom`: the domination bound of the proof, `|tr(…)(w/h)| ≤ pC_jC_k h^{γ_j+γ_k}|w|^{-(γ_j+γ_k)}` for `w ≠ 0` in
  the Voronoi cell, from `|s_j(ξ)| ≤ C_j(1+|ξ|)^{-γ_j}`, `γ_j ≥ 0`;
* `prop_gdpattern_ae`: `prop_gdpattern` with the domination hypothesis required only for `w ≠ 0` (at `w = 0` the
  right side `C h^g|0|^{-g}` is `0` for `g ≠ 0`, so the hypothesis of `prop_gdpattern` cannot hold there for the
  model; the integrand is changed on the null set `{0}`);
* `prop_gdpattern_per`: `prop:gdpattern` for the concrete alias sums, with the compression bound discharged.
-/

namespace MLEJets.PatternCompression

noncomputable section

open Filter Topology Matrix MeasureTheory Metric GaussianLean GaussianLean.GramCompression
open MLEJets.Part1Lower
open scoped InnerProductSpace ComplexConjugate Pointwise

variable {d p : ℕ} {ι : Type*}

/-- Aliases `ω_q = ω + (2π/h)L_q`. -/
def aliasF (L : ι → Freq d) (h : ℝ) (ω : Freq d) (q : ι) : Freq d := ω + ((2 * Real.pi) / h) • L q

/-- Fibre amplitudes `√f(ω_q) e^{-i⟨ω_q, hx_r⟩}`. -/
def amp (f : Freq d → ℝ) (L : ι → Freq d) (x : Fin p → Freq d) (h : ℝ) (ω : Freq d) (r : Fin p) (q : ι) : ℂ :=
  (Real.sqrt (f (aliasF L h ω q)) : ℂ) * Complex.exp (-(Complex.I * (⟪aliasF L h ω q, h • x r⟫_ℝ : ℂ)))

/-- The matrix spectral density `G_h(ω)_{rs} = ∑'_q f(ω_q)e^{i⟨ω_q,h(x_r-x_s)⟩}` (with `s ≡ 1`) and its
derivative `∂G_h(ω)_{rs} = ∑'_q f(ω_q)s(ω_q)e^{i⟨ω_q,h(x_r-x_s)⟩}`. -/
def Mper (f s : Freq d → ℝ) (L : ι → Freq d) (x : Fin p → Freq d) (h : ℝ) (ω : Freq d) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r r' => ∑' q, ((f (aliasF L h ω q) * s (aliasF L h ω q) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (⟪aliasF L h ω q, h • (x r - x r')⟫_ℝ : ℂ))

/-- `G_h = ∂G_h` with `s ≡ 1`. -/
def Gper (f : Freq d → ℝ) (L : ι → Freq d) (x : Fin p → Freq d) (h : ℝ) (ω : Freq d) :
    Matrix (Fin p) (Fin p) ℂ := Mper f (fun _ => 1) L x h ω

lemma conj_amp_mul_amp {f : Freq d → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) (L : ι → Freq d) (x : Fin p → Freq d) (h : ℝ)
    (ω : Freq d) (r r' : Fin p) (q : ι) (c : ℝ) :
    conj (amp f L x h ω r q) * ((c : ℂ) * amp f L x h ω r' q) =
      ((f (aliasF L h ω q) * c : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪aliasF L h ω q, h • (x r - x r')⟫_ℝ : ℂ)) := by
  set ξ := aliasF L h ω q
  have hsq : (Real.sqrt (f ξ) : ℂ) * (Real.sqrt (f ξ) : ℂ) = (f ξ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hf ξ)]
  have hc : conj (Complex.exp (-(Complex.I * (⟪ξ, h • x r⟫_ℝ : ℂ)))) =
      Complex.exp (Complex.I * (⟪ξ, h • x r⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hin : (⟪ξ, h • (x r - x r')⟫_ℝ : ℂ) = (⟪ξ, h • x r⟫_ℝ : ℂ) - (⟪ξ, h • x r'⟫_ℝ : ℂ) := by
    rw [smul_sub, inner_sub_right]; push_cast; ring
  have hexp : Complex.exp (Complex.I * ((⟪ξ, h • x r⟫_ℝ : ℂ) - (⟪ξ, h • x r'⟫_ℝ : ℂ))) =
      Complex.exp (Complex.I * (⟪ξ, h • x r⟫_ℝ : ℂ)) * Complex.exp (-(Complex.I * (⟪ξ, h • x r'⟫_ℝ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [amp, map_mul, Complex.conj_ofReal]
  rw [hin, hexp, Complex.ofReal_mul, ← hsq]
  change (Real.sqrt (f ξ) : ℂ) * conj (Complex.exp (-(Complex.I * (⟪ξ, h • x r⟫_ℝ : ℂ)))) *
    ((c : ℂ) * ((Real.sqrt (f ξ) : ℂ) * Complex.exp (-(Complex.I * (⟪ξ, h • x r'⟫_ℝ : ℂ))))) = _
  rw [hc]; ring

/-- The fibre vectors are in `ℓ²(Λ*)` when the alias sum of `f` converges. -/
lemma memℓp_amp {f : Freq d → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) {L : ι → Freq d} {x : Fin p → Freq d} {h : ℝ}
    {ω : Freq d} (hsum : Summable fun q => f (aliasF L h ω q)) (r : Fin p) :
    Memℓp (fun q => amp f L x h ω r q) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine hsum.congr fun q => ?_
  have h1 : ‖amp f L x h ω r q‖ = Real.sqrt (f (aliasF L h ω q)) := by
    simp only [amp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [show -(Complex.I * (⟪aliasF L h ω q, h • x r⟫_ℝ : ℂ)) =
      ((-⟪aliasF L h ω q, h • x r⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [h1, ENNReal.toReal_ofNat, Real.rpow_two, Real.sq_sqrt (hf _)]

/-- Fibre vectors `z_r ∈ ℓ²(Λ*)`. -/
def zvec {f : Freq d → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) (L : ι → Freq d) (x : Fin p → Freq d) (h : ℝ) (ω : Freq d)
    (hsum : Summable fun q => f (aliasF L h ω q)) (r : Fin p) : lp (fun _ : ι => ℂ) 2 :=
  ⟨fun q => amp f L x h ω r q, memℓp_amp hf hsum r⟩

/-- Multiplication by a bounded real sequence on `ℓ²(Λ*)`. -/
def mulOp (s : ι → ℝ) {a : ℝ} (hs : ∀ q, |s q| ≤ a) : lp (fun _ : ι => ℂ) 2 →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 where
  toFun y := ⟨fun q => (s q : ℂ) * y q, by
    refine Memℓp.mono (g := fun q => a * ‖y q‖) ((lp.memℓp y).norm.const_mul a) fun q => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hs q) (norm_nonneg _)⟩
  map_add' y y' := by
    apply lp.ext; funext q
    change (s q : ℂ) * (y + y') q = (s q : ℂ) * y q + (s q : ℂ) * y' q
    simp [mul_add]
  map_smul' c y := by
    apply lp.ext; funext q
    change (s q : ℂ) * (c • y) q = c • ((s q : ℂ) * y q)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma mulOp_apply (s : ι → ℝ) {a : ℝ} (hs : ∀ q, |s q| ≤ a) (y : lp (fun _ : ι => ℂ) 2) (q : ι) :
    (mulOp s hs y) q = (s q : ℂ) * y q := rfl

lemma norm_mulOp_le (s : ι → ℝ) {a : ℝ} (hs : ∀ q, |s q| ≤ a) (ha : 0 ≤ a) (y : lp (fun _ : ι => ℂ) 2) :
    ‖mulOp s hs y‖ ≤ a * ‖y‖ := by
  calc ‖mulOp s hs y‖ ≤ ‖(a : ℂ) • y‖ := lp.norm_mono (by norm_num) fun q => by
        rw [mulOp_apply, norm_mul, FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_right (hs q) (norm_nonneg _)
    _ = a * ‖y‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

/-- **Fibre representation** of `∂G_h`: `∂G_h(ω) = (⟪z_r, S z_{r'}⟫)` with `S` multiplication by `s(ω_q)`. -/
theorem Mper_eq_gramOp {f : Freq d → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) (s : Freq d → ℝ) (L : ι → Freq d)
    (x : Fin p → Freq d) (h : ℝ) (ω : Freq d) (hsum : Summable fun q => f (aliasF L h ω q)) {a : ℝ}
    (hs : ∀ q, |s (aliasF L h ω q)| ≤ a) :
    Mper f s L x h ω = gramOp (mulOp (fun q => s (aliasF L h ω q)) hs) (zvec hf L x h ω hsum) := by
  ext r r'
  simp only [Mper, gramOp, of_apply, lp.inner_eq_tsum, RCLike.inner_apply', mulOp_apply, zvec]
  exact tsum_congr fun q => (conj_amp_mul_amp hf L x h ω r r' q _).symm

/-- **Fibre representation** of `G_h`: the Gram matrix of the `z_r`. -/
theorem Gper_eq_gramC {f : Freq d → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) (L : ι → Freq d) (x : Fin p → Freq d) (h : ℝ)
    (ω : Freq d) (hsum : Summable fun q => f (aliasF L h ω q)) :
    Gper f L x h ω = gramC (zvec hf L x h ω hsum) := by
  ext r r'
  simp only [Gper, Mper, gramC, of_apply, lp.inner_eq_tsum, RCLike.inner_apply', zvec]
  refine tsum_congr fun q => ?_
  have := conj_amp_mul_amp hf L x h ω r r' q 1
  simpa using this.symm

/-- **The compression bound** at one frequency: `|tr(G_h⁻¹∂_jG_hG_h⁻¹∂_kG_h)(ω)| ≤ p a_j a_k` when
`|s_j(ω_q)| ≤ a_j`, `|s_k(ω_q)| ≤ a_k` for every alias. -/
theorem norm_infoTr_Gper_le {f : Freq d → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) (sj sk : Freq d → ℝ) (L : ι → Freq d)
    (x : Fin p → Freq d) (h : ℝ) (ω : Freq d) (hsum : Summable fun q => f (aliasF L h ω q))
    (hdet : IsUnit (Gper f L x h ω).det) {aj ak : ℝ} (haj : 0 ≤ aj) (hak : 0 ≤ ak)
    (hsj : ∀ q, |sj (aliasF L h ω q)| ≤ aj) (hsk : ∀ q, |sk (aliasF L h ω q)| ≤ ak) :
    ‖infoTr (Gper f L x h ω) (Mper f sj L x h ω) (Mper f sk L x h ω)‖ ≤ p * aj * ak := by
  rw [Gper_eq_gramC hf L x h ω hsum] at hdet ⊢
  rw [Mper_eq_gramOp hf sj L x h ω hsum hsj, Mper_eq_gramOp hf sk L x h ω hsum hsk]
  exact norm_trace_gram_inv_le hdet _ _ haj hak (norm_mulOp_le _ hsj haj) (norm_mulOp_le _ hsk hak)

/-- Aliases of `w/h` are the aliases of `w` at scale `1`, divided by `h`. -/
lemma aliasF_smul (L : ι → Freq d) {h : ℝ} (hh : 0 < h) (w : Freq d) (q : ι) :
    aliasF L h (h⁻¹ • w) q = h⁻¹ • (w + (2 * Real.pi) • L q) := by
  simp only [aliasF, smul_add, smul_smul, div_eq_mul_inv]; ring_nf

/-- On the Voronoi cell (`|w| ≤ |w + 2πL_q|` for all `q`), `|s(ω_q)| ≤ C h^γ|w|^{-γ}` at `ω = w/h` from
`|s(ξ)| ≤ C(1+|ξ|)^{-γ}`, `γ ≥ 0`. -/
lemma abs_symb_alias_le (L : ι → Freq d) {s : Freq d → ℝ} {Cs γ : ℝ} (hγ : 0 ≤ γ)
    (hs : ∀ ξ, |s ξ| ≤ Cs * (1 + ‖ξ‖) ^ (-γ)) {h : ℝ} (hh : 0 < h) {w : Freq d} (hw : w ≠ 0)
    (hvor : ∀ q, ‖w‖ ≤ ‖w + (2 * Real.pi) • L q‖) (q : ι) :
    |s (aliasF L h (h⁻¹ • w) q)| ≤ Cs * (h ^ γ * ‖w‖ ^ (-γ)) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hξ : ‖w‖ / h ≤ ‖aliasF L h (h⁻¹ • w) q‖ := by
    rw [aliasF_smul L hh, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hvor q) (inv_nonneg.mpr hh.le)
  set ξ := aliasF L h (h⁻¹ • w) q
  have hpos : 0 < ‖w‖ / h := div_pos hw0 hh
  have h1 : (1 + ‖ξ‖) ^ (-γ) ≤ (‖w‖ / h) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hpos (by linarith [norm_nonneg ξ]) (by linarith)
  have h2 : (‖w‖ / h) ^ (-γ) = h ^ γ * ‖w‖ ^ (-γ) := by
    rw [Real.div_rpow hw0.le hh.le, Real.rpow_neg hh.le, div_inv_eq_mul, mul_comm]
  have hC : 0 ≤ Cs := by
    have := (abs_nonneg _).trans (hs ξ)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  calc |s ξ| ≤ Cs * (1 + ‖ξ‖) ^ (-γ) := hs ξ
    _ ≤ Cs * (‖w‖ / h) ^ (-γ) := mul_le_mul_of_nonneg_left h1 hC
    _ = Cs * (h ^ γ * ‖w‖ ^ (-γ)) := by rw [h2]

/-- **The domination bound of `prop:gdpattern`**: for `w ≠ 0` in the Voronoi cell of `2πΛ*` and `h > 0`,
`|tr(G_h⁻¹∂_jG_hG_h⁻¹∂_kG_h)(w/h)| ≤ pC_jC_k h^{γ_j+γ_k}|w|^{-(γ_j+γ_k)}`. -/
theorem per_dom {f : Freq d → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) {sj sk : Freq d → ℝ} (L : ι → Freq d) (x : Fin p → Freq d)
    {Cj Ck γj γk : ℝ} (hγj : 0 ≤ γj) (hγk : 0 ≤ γk) (hCj : 0 ≤ Cj) (hCk : 0 ≤ Ck)
    (hsj : ∀ ξ, |sj ξ| ≤ Cj * (1 + ‖ξ‖) ^ (-γj)) (hsk : ∀ ξ, |sk ξ| ≤ Ck * (1 + ‖ξ‖) ^ (-γk))
    {h : ℝ} (hh : 0 < h) {w : Freq d} (hw : w ≠ 0) (hvor : ∀ q, ‖w‖ ≤ ‖w + (2 * Real.pi) • L q‖)
    (hsum : Summable fun q => f (aliasF L h (h⁻¹ • w) q)) (hdet : IsUnit (Gper f L x h (h⁻¹ • w)).det) :
    ‖infoTr (Gper f L x h (h⁻¹ • w)) (Mper f sj L x h (h⁻¹ • w)) (Mper f sk L x h (h⁻¹ • w))‖ ≤
      (p * Cj * Ck) * h ^ (γj + γk) * ‖w‖ ^ (-(γj + γk)) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have := norm_infoTr_Gper_le hf sj sk L x h (h⁻¹ • w) hsum hdet
    (mul_nonneg hCj (by positivity)) (mul_nonneg hCk (by positivity))
    (abs_symb_alias_le L hγj hsj hh hw hvor) (abs_symb_alias_le L hγk hsk hh hw hvor)
  refine this.trans_eq ?_
  rw [Real.rpow_add hh, neg_add, Real.rpow_add hw0]; ring

/-- **`prop:gdpattern` with domination off `w = 0`.** As `prop_gdpattern`, with the domination hypothesis required
only for `w ≠ 0` (at `w = 0` the bound `C_dh^g|0|^{-g}` is `0` when `g ≠ 0`, which the integrand of the model does
not satisfy, so `prop_gdpattern` itself is applied to the integrand changed on the null set `{0}`). -/
theorem prop_gdpattern_ae (hd : 0 < d) {C : Set (Freq d)} (hC : MeasurableSet C) {r : ℝ}
    (hCr : C ⊆ closedBall 0 r) {cf β γj γk Cd Dvol : ℝ} (hcf : 0 < cf) (hD : 0 < Dvol) (hg : γj + γk < d)
    (hCd : 0 ≤ Cd)
    (G Mj Mk : ℝ → Freq d → Matrix (Fin p) (Fin p) ℂ) (Ginf Mjinf Mkinf : Freq d → Matrix (Fin p) (Fin p) ℂ)
    (hG : ∀ w ∈ C, w ≠ 0 → Tendsto (fun h => rescale G cf (2 * β) h w) (𝓝[>] 0) (𝓝 (Ginf w)))
    (hMj : ∀ w ∈ C, w ≠ 0 → Tendsto (fun h => rescale Mj cf (2 * β + γj) h w) (𝓝[>] 0) (𝓝 (Mjinf w)))
    (hMk : ∀ w ∈ C, w ≠ 0 → Tendsto (fun h => rescale Mk cf (2 * β + γk) h w) (𝓝[>] 0) (𝓝 (Mkinf w)))
    (hdet : ∀ w ∈ C, w ≠ 0 → (Ginf w).det ≠ 0)
    (hdom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ w ∈ C, w ≠ 0 →
      ‖infoTr (G h (h⁻¹ • w)) (Mj h (h⁻¹ • w)) (Mk h (h⁻¹ • w))‖ ≤ Cd * h ^ (γj + γk) * ‖w‖ ^ (-(γj + γk)))
    (hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun w => infoTr (G h (h⁻¹ • w)) (Mj h (h⁻¹ • w)) (Mk h (h⁻¹ • w))) (volume.restrict C))
    (nn : ℝ → ℝ) (hn : Tendsto (fun h => nn h * h ^ d / Dvol) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun h => ((nn h ^ (-(1 - (γj + γk) / d)) : ℝ) : ℂ) *
        (((Dvol / (2 * (2 * Real.pi) ^ d) : ℝ) : ℂ) * ∫ ω in h⁻¹ • C, infoTr (G h ω) (Mj h ω) (Mk h ω)))
      (𝓝[>] 0)
      (𝓝 (((Dvol ^ ((γj + γk) / d) / (2 * (2 * Real.pi) ^ d) : ℝ) : ℂ) *
        ∫ w in C, infoTr (Ginf w) (Mjinf w) (Mkinf w))) := by
  classical
  let G' : ℝ → Freq d → Matrix (Fin p) (Fin p) ℂ := fun h ω => if ω = 0 then 1 else G h ω
  let Mj' : ℝ → Freq d → Matrix (Fin p) (Fin p) ℂ := fun h ω => if ω = 0 then 0 else Mj h ω
  let Mk' : ℝ → Freq d → Matrix (Fin p) (Fin p) ℂ := fun h ω => if ω = 0 then 0 else Mk h ω
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hne : ∀ {h : ℝ} {w : Freq d}, 0 < h → w ≠ 0 → h⁻¹ • w ≠ 0 := fun hh hw =>
    smul_ne_zero (inv_ne_zero hh.ne') hw
  have hresc : ∀ (A A' : ℝ → Freq d → Matrix (Fin p) (Fin p) ℂ) (e : ℝ) (w : Freq d), w ≠ 0 →
      (∀ h ω, ω ≠ 0 → A' h ω = A h ω) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), rescale A cf e h w = rescale A' cf e h w := fun A A' e w hw hAA => by
    filter_upwards [hpos] with h hh
    simp only [rescale, hAA h _ (hne hh hw)]
  have hfun : ∀ h, 0 < h → ∀ ω : Freq d, ω ≠ 0 →
      infoTr (G' h ω) (Mj' h ω) (Mk' h ω) = infoTr (G h ω) (Mj h ω) (Mk h ω) := fun h _ ω hω => by
    simp only [G', Mj', Mk', hω, ite_false]
  have key := Part1Lower.prop_gdpattern (p := p) hd hC hCr (β := β) (Cd := Cd) hcf hD hg G' Mj' Mk' Ginf Mjinf Mkinf
    (fun w hw hw0 => (hG w hw hw0).congr' (hresc G G' _ w hw0 fun h ω hω => by simp [G', hω]))
    (fun w hw hw0 => (hMj w hw hw0).congr' (hresc Mj Mj' _ w hw0 fun h ω hω => by simp [Mj', hω]))
    (fun w hw hw0 => (hMk w hw hw0).congr' (hresc Mk Mk' _ w hw0 fun h ω hω => by simp [Mk', hω]))
    hdet
    (by
      filter_upwards [hdom, hpos] with h hb hh w hw
      by_cases hw0 : w = 0
      · subst hw0
        simp only [smul_zero, G', Mj', Mk', ite_true, infoTr, Matrix.mul_zero, Matrix.zero_mul,
          trace_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hCd (Real.rpow_nonneg hh.le _)) (Real.rpow_nonneg (le_refl _) _)
      · rw [hfun h hh _ (hne hh hw0)]; exact hb w hw hw0)
    (by
      filter_upwards [hmeas, hpos] with h hm hh
      refine hm.congr ?_
      filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq' hd)] with w hw0
      exact (hfun h hh _ (hne hh hw0)).symm)
    nn hn
  have hint : ∀ h : ℝ, 0 < h → ∫ ω in h⁻¹ • C, infoTr (G' h ω) (Mj' h ω) (Mk' h ω) =
      ∫ ω in h⁻¹ • C, infoTr (G h ω) (Mj h ω) (Mk h ω) := fun h hh => by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq' hd)] with ω hω0
    exact hfun h hh ω hω0
  refine key.congr' ?_
  filter_upwards [hpos] with h hh
  rw [hint h hh]

/-- **`prop:gdpattern` for the periodic-pattern alias sums**, with the domination (compression) bound proved:
`G_h(ω)_{rs} = ∑'_q f(ω_q)e^{i⟨ω_q,h(x_r-x_s)⟩}`, `∂_{j}G_h` with `f s_j`, `ω_q = ω + (2π/h)L_q`, `C` inside the
Voronoi cell of `2πΛ*` (`|w| ≤ |w + 2πL_q|`), `|s_j(ξ)| ≤ C_j(1+|ξ|)^{-γ_j}`, `γ_j ≥ 0`. Then
`n^{-(1-(γ_j+γ_k)/d)}J^per_{h,jk} → κ_{jk}`. Remaining named inputs: the alias-sum limits (`hG`, `hMj`, `hMk`),
`det G∞(w) ≠ 0`, `G_h(ω)` nonsingular off `ω = 0`, convergence of `∑_q f(ω_q)`, measurability. -/
theorem prop_gdpattern_per (hd : 0 < d) {C : Set (Freq d)} (hC : MeasurableSet C) {r : ℝ}
    (hCr : C ⊆ closedBall 0 r) (L : ι → Freq d) (hvor : ∀ w ∈ C, ∀ q, ‖w‖ ≤ ‖w + (2 * Real.pi) • L q‖)
    (x : Fin p → Freq d) {f sj sk : Freq d → ℝ} (hf : ∀ ξ, 0 ≤ f ξ)
    {cf β γj γk Cj Ck Dvol : ℝ} (hcf : 0 < cf) (hD : 0 < Dvol) (hg : γj + γk < d)
    (hγj : 0 ≤ γj) (hγk : 0 ≤ γk) (hCj : 0 ≤ Cj) (hCk : 0 ≤ Ck)
    (hsj : ∀ ξ, |sj ξ| ≤ Cj * (1 + ‖ξ‖) ^ (-γj)) (hsk : ∀ ξ, |sk ξ| ≤ Ck * (1 + ‖ξ‖) ^ (-γk))
    (hsum : ∀ h, 0 < h → ∀ ω, Summable fun q => f (aliasF L h ω q))
    (hGdet : ∀ h, 0 < h → ∀ ω : Freq d, ω ≠ 0 → IsUnit (Gper f L x h ω).det)
    (Ginf Mjinf Mkinf : Freq d → Matrix (Fin p) (Fin p) ℂ)
    (hG : ∀ w ∈ C, w ≠ 0 → Tendsto (fun h => rescale (Gper f L x) cf (2 * β) h w) (𝓝[>] 0) (𝓝 (Ginf w)))
    (hMj : ∀ w ∈ C, w ≠ 0 →
      Tendsto (fun h => rescale (Mper f sj L x) cf (2 * β + γj) h w) (𝓝[>] 0) (𝓝 (Mjinf w)))
    (hMk : ∀ w ∈ C, w ≠ 0 →
      Tendsto (fun h => rescale (Mper f sk L x) cf (2 * β + γk) h w) (𝓝[>] 0) (𝓝 (Mkinf w)))
    (hdet : ∀ w ∈ C, w ≠ 0 → (Ginf w).det ≠ 0)
    (hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun w => infoTr (Gper f L x h (h⁻¹ • w)) (Mper f sj L x h (h⁻¹ • w)) (Mper f sk L x h (h⁻¹ • w)))
      (volume.restrict C))
    (nn : ℝ → ℝ) (hn : Tendsto (fun h => nn h * h ^ d / Dvol) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun h => ((nn h ^ (-(1 - (γj + γk) / d)) : ℝ) : ℂ) *
        (((Dvol / (2 * (2 * Real.pi) ^ d) : ℝ) : ℂ) *
          ∫ ω in h⁻¹ • C, infoTr (Gper f L x h ω) (Mper f sj L x h ω) (Mper f sk L x h ω)))
      (𝓝[>] 0)
      (𝓝 (((Dvol ^ ((γj + γk) / d) / (2 * (2 * Real.pi) ^ d) : ℝ) : ℂ) *
        ∫ w in C, infoTr (Ginf w) (Mjinf w) (Mkinf w))) := by
  refine prop_gdpattern_ae hd hC hCr (β := β) (Cd := p * Cj * Ck) hcf hD hg (by positivity)
    (Gper f L x) (Mper f sj L x) (Mper f sk L x) Ginf Mjinf Mkinf hG hMj hMk hdet ?_ hmeas nn hn
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) w hw hw0
  exact per_dom hf L x hγj hγk hCj hCk hsj hsk hh hw0 (hvor w hw) (hsum h hh _)
    (hGdet h hh _ (smul_ne_zero (inv_ne_zero hh.ne') hw0))

end

end MLEJets.PatternCompression
