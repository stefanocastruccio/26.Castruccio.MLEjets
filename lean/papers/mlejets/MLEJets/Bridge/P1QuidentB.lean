import MLEJets.Bridge.P1QuPbConcrete
import MLEJets.Bridge.P1CorVerifyGridEnv

/-!
# `prop:quident`, step (b): Construction 3 for a general (nonlinear) symbol

Paper: `supp/part1.tex`, proof of `prop:quident` (and of `prop:quorders`, *Construction 3 on quasi-uniform designs*);
`supp/tool_test.tex`, `lem:quclose`(c); `supp/tool_kl.tex`, `prop:kl-ID`; `supp/part2.tex`, `ass:nlglobal`.

`Constr3HypC` (`Constr3Lower.lean`) carries the Rayleigh clause of Construction 3 only for the linear symbols `s_v`.
The proof of `prop:quident` applies the same test vectors to the nonlinear symbol `r_ϑ = f_ϑ/f₀ - 1`
(`d_k(r_ϑ) ≤ Cϵ m(k)` by `lem:quclose`(c)). Here:

* `rayleigh_csBasis_whiten` (general): `Re⟨M_g Wᵀa, Wᵀa⟩ = ∫ g f₀ |∑ a_t e^{i⟨x_t,·⟩}|²` for every even `g`;
* `hs_sub_le` (general): `‖Π'M_gΠ'‖²_HS ≤ ‖ΠM_gΠ‖²_HS` for a sub-design (any whitenings);
* `Constr3HypG`: Construction 3 data with the Rayleigh clause for **every** even measurable symbol `g` with a power
  envelope `|g| ≤ ∑_b B_b w_{γ_b}` (error `ε'∑_b B_b w_{γ_b}(k)`);
* `constr3HypG_of_lpr`, `constr3HypG_concrete`: it holds for the LPR sub-designs of `constr3HypC_concrete`
  (`quad_pCoef_paper` is stated for any such `g`);
* `constr3G_tr_lower`: `lem:tv-sum`(d) for every such `g` with an envelope system, the trace on the **full** design:
  `κ{(1-η)(∫_{ρ≤|ω|≤K} g² - E_lat) - η⁻¹E_diag} ≤ tr((ΠM_gΠ)²)`, `κ` fixed (`kappaU_anti`);
* `envSys_of_grad_fun` (general): the power envelope system of a single symbol from `|g|` and `‖∇g‖` bounds;
* `P1ScoreFamily.rTh`, `rTh_bounds`: `r_ϑ` and its envelope/gradient bounds on `Θ ⊆ U` (`ass:nlglobal`, gradient
  bounds in `ω` at every parameter); `trG_eq_rTh`: `trG = tr((ΠM_{r_ϑ}Π)²)`;
* **`trG_ge_constr3`**: (ID1) of `prop:kl-ID` for `r_ϑ` on the concrete model,
  `κ{(1-η)(∫_{ρ≤|ω|≤ε/h}r_ϑ² - E_lat) - η⁻¹E_diag} ≤ tr(Eₙ(u)²)` uniformly in `u ∈ Uₙ`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.WeightedL2 GaussianLean.WaveCoords GaussianLean.ModelCoords GaussianLean.L2Compression MLEJets.TvClose
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Rayleigh quotient of a compression in whitened coordinates** (general): for `WWᵀ` invertible, an even
`f₀ > 0` and an even symbol `g` with `gf₀` integrable, `Re⟨(W⁻¹Σ[gf₀]W⁻ᵀ)Wᵀa, Wᵀa⟩ = ∫ g f₀ |∑_t a_t e^{i⟨x_t,·⟩}|²`. -/
theorem rayleigh_csBasis_whiten {f0 : E → ℝ} (hf0 : ∀ ω, 0 ≤ f0 ω) (hf0m : Measurable f0)
    (heven : ∀ ω, f0 (-ω) = f0 ω) {k : ℕ} (x' : Fin k → E) (W : Matrix (Fin k) (Fin k) ℝ) (hW : IsUnit W.det)
    {g : E → ℝ} (hgm : AEStronglyMeasurable g volume) (hgi : Integrable fun ω => g ω * f0 ω)
    (hge : ∀ ω, g (-ω) = g ω) (a : Fin k → ℂ) :
    (star ((Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ a) ⬝ᵥ
        ((l2Mat (csMeas volume) (csBasis f0 x' W⁻¹) (fun p => g p.1)).map (fun r : ℝ => (r : ℂ)) *ᵥ
          ((Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ a))).re =
      ∫ ω, g ω * f0 ω * ‖∑ t, a t * Christoffel.wave (x' t) ω‖ ^ 2 := by
  rw [l2Mat_csBasis hf0 hf0m hgm hgi x' W⁻¹, star_whiten_quad W _ hW a]
  exact re_star_specCov_quad hgi (fun ω => by simp only [hge, heven]) x' a

/-- **A sub-design has a smaller Hilbert–Schmidt norm** (general): `‖Π'M_gΠ'‖²_HS ≤ ‖ΠM_gΠ‖²_HS` in the `csBasis`
coordinates of any whitenings of the sub-design and of the design. -/
theorem hs_sub_le {f0 : E → ℝ} (hf0p : ∀ ω, 0 < f0 ω) (hf0m : Measurable f0) (hf0i : Integrable f0) {m k : ℕ}
    (x : Fin m → E) (hx : Function.Injective x) (e : Fin k → Fin m) (he : Function.Injective e)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W * Wᵀ = specCov volume x f0) (hWu : IsUnit W.det)
    (W' : Matrix (Fin k) (Fin k) ℝ) (hW' : W' * W'ᵀ = specCov volume (x ∘ e) f0) (hWu' : IsUnit W'.det)
    {g : E → ℝ} (hgm : AEStronglyMeasurable g volume) (hgi : Integrable fun ω => g ω * f0 ω) :
    (l2Mat (csMeas volume) (csBasis f0 (x ∘ e) W'⁻¹) (fun p => g p.1) *
        l2Mat (csMeas volume) (csBasis f0 (x ∘ e) W'⁻¹) (fun p => g p.1)).trace ≤
      (l2Mat (csMeas volume) (csBasis f0 x W⁻¹) (fun p => g p.1) *
        l2Mat (csMeas volume) (csBasis f0 x W⁻¹) (fun p => g p.1)).trace := by
  have hf0 : ∀ ω, 0 ≤ f0 ω := fun ω => (hf0p ω).le
  have hG : (specCov volume x f0).PosDef := specCov_posDef hx hf0i hf0p
  have key : ∀ {k' : ℕ} (y : Fin k' → E) (V : Matrix (Fin k') (Fin k') ℝ), V * Vᵀ = specCov volume y f0 →
      IsUnit V.det →
      (l2Mat (csMeas volume) (csBasis f0 y V⁻¹) (fun p => g p.1) *
        l2Mat (csMeas volume) (csBasis f0 y V⁻¹) (fun p => g p.1)).trace =
      ((specCov volume y f0)⁻¹ * specCov volume y (fun ω => g ω * f0 ω) * (specCov volume y f0)⁻¹ *
        specCov volume y (fun ω => g ω * f0 ω)).trace := by
    intro k' y V hV hVu
    have hM := l2Mat_csBasis (μ := volume) hf0 hf0m hgm hgi y V⁻¹
    have hGi : (specCov volume y f0)⁻¹ = V⁻¹ᵀ * V⁻¹ := by
      rw [← hV, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
    have := Bridge.P1CovData.trace_whiten_sq _ V⁻¹ (specCov volume y (fun ω => g ω * f0 ω)) _ hGi hM
      (l2Mat_transpose _ _)
    rw [trace_mul_self_eq_sum_sq _ (l2Mat_transpose _ _)]
    linarith
  rw [key (x ∘ e) W' hW' hWu', key x W hW hWu, specCov_comp, specCov_comp]
  exact trace_info_submatrix_le _ _ hG (specCov_symm _ _) e he

/-- **Construction 3 data with the Rayleigh clause for every symbol with a power envelope** (`lem:quclose`(c) for
any even `g` with `|g| ≤ ∑_b B_bw_{γ_b}`, error `ε'∑_bB_bw_{γ_b}(k)`): `Constr3HypC` without the restriction to
the linear symbols `s_v`. -/
def Constr3HypG (C : Bridge.P1CovData q N d) (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
    (Wh' : (C.sub k e).Whitening) (γ : Fin q → ℝ) (χ : E → ℝ) (L : ℝ) (K ρ ε' εU : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → Fin (k n) → ℂ)
      (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → (Fin (k n) ⊕ Fin M') → ℂ),
    (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
    (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) ∧
    (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℂ,
      (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
        (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
    ∀ (g : E → ℝ) (Bw : Fin q → ℝ), (∀ b, 0 ≤ Bw b) → Measurable g → (∀ ω, g (-ω) = g ω) →
      Integrable (fun ω => g ω * C.f0 ω) → (∀ ω, |g ω| ≤ ∑ b, Bw b * wP (γ b) ω) → ∀ i,
      |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => g p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re - g (lcPt d (2 * Real.pi / L) i.1)| ≤
        ekC C.f0 χ g (lcPt d (2 * Real.pi / L) i.1) +
          ε' n * ∑ b, Bw b * wP (γ b) (lcPt d (2 * Real.pi / L) i.1)

/-- **`Constr3HypG` from LPR weights** (the construction of `constr2HypCN_of_L2`/`constr2HypCN_of_lpr`, with the
Rayleigh clause of `quad_pCoef_paper` for every even `g` with a power envelope). -/
theorem constr3HypG_of_lpr (C : Bridge.P1CovData q N d) {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {L : ℝ} (hL : 0 < L)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) :
    ∃ Cq γG : ℝ, 0 ≤ Cq ∧ 0 ≤ γG ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
      (Wh' : (C.sub k e).Whitening) (K ρ ε : ℕ → ℝ),
      (∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ 1 / 4 ∧ ∃ (u : Fin (k n) → E → ℝ) (K₁ : Set E) (h CW κ : ℝ) (m : ℕ),
        IsLPRWeights ((C.sub k e).x n) u K₁ h CW κ m ∧ (∀ x, x ∉ K₁ → χ x = 0) ∧
        (∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (C.f0 ω) *
            ‖lprM ((C.sub k e).x n) u (tvComb χ L (annIdx d (2 * Real.pi / L) (ρ n) (K n))
                (tvCoef C.f0 χ L c)) ω -
              angFT (tvComb χ L (annIdx d (2 * Real.pi / L) (ρ n) (K n)) (tvCoef C.f0 χ L c)) ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (ε n ^ 2 * ∑ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (K n), ‖c i‖ ^ 2)) ∧
        ∀ i : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)),
          (∫⁻ ω, ENNReal.ofReal (C.f0 ω) * ‖lprM ((C.sub k e).x n) u (modul (lat L i.1) (cplx χ)) ω -
              angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
            ENNReal.ofReal ((ε n * (eLpNorm (fun ω => angFT (cplx χ) (ω - lat L i.1)) 2
              (wμ volume C.f0)).toReal) ^ 2)) ∧
          ∀ b, ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ b)) * C.f0 ω) *
              ‖lprM ((C.sub k e).x n) u (modul (lat L i.1) (cplx χ)) ω - angFT (cplx χ) (ω - lat L i.1)‖ₑ ^ 2 ≤
            ENNReal.ofReal (ε n ^ 2 * (1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1))) →
      Constr3HypG C k e Wh' γ χ L K ρ (fun n => Cq * ε n) (fun n => 2 * (1 + Real.sqrt γG) * ε n) := by
  obtain ⟨Cq, hCq, Hq⟩ := quad_pCoef_paper.{0} hf C.f0_int hχ hne (Finset.univ : Finset (Fin q)) γ
    (fun b _ => hγ b)
  obtain ⟨γG, hγG, HG⟩ := TaperGrid.norm_sum_nrmz_qVec_le hf C.f0_int hχ hne hL
  refine ⟨Cq, γG, hCq, hγG, fun k e Wh' K ρ ε hev => ?_⟩
  have hfi : Integrable C.f0 := C.f0_int
  have hf0 : ∀ ω, 0 ≤ C.f0 ω := fun ω => (C.f0_pos ω).le
  filter_upwards [hev] with n ⟨hε0, hε, uw, K₁, h, CW, κ, m, hW, hK₁, hb, hloc⟩
  set S := annIdx d (2 * Real.pi / L) (ρ n) (K n)
  set x' := (C.sub k e).x n
  obtain ⟨h0, ha1, ha2⟩ := pVec_close_coords hW hf C.f0_int hχ hne hK₁ L S hε0 hε hb hγG (fun c => HG S c)
  set a : ↥S → Fin (k n) → ℂ := fun i => pCoef C.f0 χ x' uw (lat L i.1)
  set W := Wh'.W n
  have hWu : IsUnit W.det := Wh'.unit n
  have hWW : W⁻¹ * specCov volume x' C.f0 * W⁻¹ᵀ = 1 := Wh'.inv_eq n
  set φ : Fin (k n) → Lp ℂ 2 (wμ volume C.f0) := fun i => ∑ t, ((W⁻¹ i t : ℝ) : ℂ) • waveVec C.f0 (x' t)
  have hφ : Orthonormal ℂ φ := orthonormal_whiten_wave C.f0_meas hf0 hfi heven x' W⁻¹ hWW
  set u : ↥S → Fin (k n) → ℂ := fun i => (Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ a i
  have hsyn : ∀ i, ∑ j, u i j • φ j = ∑ t, a i t • waveVec C.f0 (x' t) := fun i =>
    synth_whiten (fun t => waveVec C.f0 (x' t)) W hWu (a i)
  obtain ⟨M', ut, hgram, hclose⟩ :=
    exists_model_coords hφ (fun i : ↥S => ModelClose.nrmz ℂ (qVec C.f0 χ (lat L i.1)))
  refine ⟨M', u, ut, fun i => ?_, fun i l => ?_, fun c => ?_, fun g Bw hBw hgm hge hgi hgB i => ?_⟩
  · have h1 : ⟪∑ j, u i j • φ j, ∑ j, u i j • φ j⟫_ℂ = star (u i) ⬝ᵥ u i := by
      rw [hφ.inner_sum (u i) (u i) Finset.univ]; simp [dotProduct]
    rw [← h1, hsyn, inner_self_eq_norm_sq_to_K]
    rw [show (∑ t, a i t • waveVec C.f0 (x' t)) =
      ∑ j, pCoef C.f0 χ x' uw (lat L i.1) j • vec volume C.f0 (Christoffel.wave (x' j)) from rfl, ha1 i]
    simp
  · rw [hgram]; exact inner_nrmz_qVec hf hfi hχ _ _
  · rw [hclose u c]
    simp_rw [hsyn]
    exact ha2 c
  · have hval := rayleigh_csBasis_whiten hf0 C.f0_meas heven x' W hWu hgm.aestronglyMeasurable hgi hge (a i)
    have hgB' : ∀ ω, |g ω| ≤ ∑ b ∈ Finset.univ, Bw b * (1 + ‖ω‖) ^ (-γ b) := hgB
    have hD := Hq x' uw (lat L i.1) Bw (fun b _ => hBw b) hε0 hε hgm hgB' (hloc i).1 (fun b _ => (hloc i).2 b)
      (h0 i)
    have hlc : lcPt d (2 * Real.pi / L) i.1 = lat L i.1 := rfl
    rw [hlc]
    have e1 : (star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
        (fun p => g p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re =
        ∫ ω, g ω * C.f0 ω * ‖∑ t, a i t * Christoffel.wave (x' t) ω‖ ^ 2 := hval
    rw [e1]
    refine hD.trans (le_of_eq ?_)
    simp only [wP, mul_assoc]

set_option maxHeartbeats 1000000 in
/-- **`Constr3HypG` on the concrete model** (Construction 3 at `K = ε/h`, `lem:quclose`(a)–(c)): the sub-designs and
constants of `constr3HypC_concrete`, with the Rayleigh clause for every even symbol with a power envelope. -/
theorem constr3HypG_concrete (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₂ : Set E} (hK₂ : tsupport χ ⊆ interior K₂) (m : ℕ)
    (hβm : 2 * β + d < 2 * (m : ℝ) + 2)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d)
    (hx : ∀ n, Function.Injective (C.x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n) (ρ : ℕ → ℝ) :
    ∃ A Cq γG : ℝ, 0 ≤ A ∧ 0 ≤ Cq ∧ 0 ≤ γG ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → A * ε ^ (2 * β) ≤ 1 / 16 →
      ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
        (Wh' : (C.sub k e).Whitening),
        Constr3HypG C k e Wh' γ χ L (fun n => ε / h n) ρ
          (fun _ => Cq * Real.sqrt (A * ε ^ (2 * β)))
          (fun _ => 2 * (1 + Real.sqrt γG) * Real.sqrt (A * ε ^ (2 * β))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) :=
    densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
  set CW := lprCW d m
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hq⟩ := qnorm_ge hf hχ.cplx hne'
  have hMd : (d : ℝ) < 2 * β + d := by linarith
  have hKa : ∀ b, ∃ K : ℝ, 0 ≤ K ∧ _ := fun b =>
    QuCloseC.quclose_a_tv_power.{0} CW m hχ (γ := γ b) (b := β) (cf := cf) (Cf := Cf) (M := 2 * β + d) (hγ b)
      hβ (by linarith [hγd b]) hcf hCf.le (by linarith [hγd b]) hMd
  choose Ka hKa0 HA using hKa
  obtain ⟨Ka0, hKa00, HA0⟩ := QuCloseC.quclose_a_tv_power.{0} CW m hχ (γ := 0) (b := β) (cf := cf) (Cf := Cf)
    (M := 2 * β + d) le_rfl hβ (by linarith) hcf hCf.le (by linarith) hMd
  obtain ⟨Kb, hKb0, HB⟩ := QuClose.lem_quclose_b_tv.{0} CW m hχ hne a0 hL h1 hsupp (Cr := Cf / cf)
    (Mr := 2 * β) (b := β) (cf := cf) (Cf := Cf) (M := 2 * β + d) (by positivity) hβ (by linarith) hcf hCf.le
    le_rfl hMd
  set A : ℝ := (Ka0 + ∑ b, Ka b + Kb) * (1 + 1 / cq) with hA
  have hSa : 0 ≤ ∑ b, Ka b := Finset.sum_nonneg fun b _ => hKa0 b
  have hA0 : 0 ≤ A := by positivity
  have hAa : ∀ b, Ka b ≤ A := fun b => by
    have : Ka b ≤ ∑ b, Ka b := Finset.single_le_sum (f := Ka) (fun b _ => hKa0 b) (Finset.mem_univ b)
    have : 0 ≤ (Ka0 + ∑ b, Ka b + Kb) * (1 / cq) := by positivity
    simp only [hA]; nlinarith
  have hAb : Kb ≤ A := by
    have : 0 ≤ (Ka0 + ∑ b, Ka b + Kb) * (1 / cq) := by positivity
    simp only [hA]; nlinarith
  have hA0' : Ka0 ≤ A * cq := by
    have e : A * cq = (Ka0 + ∑ b, Ka b + Kb) * (cq + 1) := by simp only [hA]; field_simp
    rw [e]; nlinarith
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_subset_of_compact hχ.compact.isCompact hK₂
  have hsel : ∀ n, ∃ (k : ℕ) (e : Fin k → Fin (C.K n)) (u : Fin k → E → ℝ), Function.Injective e ∧
      (((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) →
        IsLPRWeights (fun i => C.x n (e i)) u (tsupport χ) (h n) CW (lprKappa d m * h n ^ d) m) := by
    intro n
    by_cases hP : ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂)
    · obtain ⟨k, e, u, he, -, hW⟩ := exists_isLPRWeights_sub m (C.x n) (hh n) (tsupport χ) K₂
        (isClosed_tsupport χ).measurableSet hP.1 hP.2
      exact ⟨k, e, u, he, fun _ => hW⟩
    · exact ⟨0, Fin.elim0, fun _ _ => 0, fun i => Fin.elim0 i, fun h' => absurd h' hP⟩
  choose k e u he hW using hsel
  obtain ⟨Cq, γG, hCq, hγG, H⟩ := constr3HypG_of_lpr C hf heven hχ hne hL γ hγ
  refine ⟨A, Cq, γG, hA0, hCq, hγG, fun ε hε0 hε2 hAε => ?_⟩
  set ϵ : ℝ := Real.sqrt (A * ε ^ (2 * β)) with hϵ
  have hϵ0 : 0 ≤ ϵ := Real.sqrt_nonneg _
  have hϵ2 : ϵ ^ 2 = A * ε ^ (2 * β) := Real.sq_sqrt (by positivity)
  have hϵ4 : ϵ ≤ 1 / 4 := by
    rw [hϵ, show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hAε
  set Kp : ℕ → ℝ := fun n => ε / h n with hKpdef
  refine ⟨k, e, he, (C.sub k e).sqrtWhitening (C.sub_inj hx he), H k e _ Kp ρ (fun _ => ϵ) ?_⟩
  have hP : ∀ᶠ n in atTop, ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
      ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) := by
    have h4 : Tendsto (fun n => 4 * markovConst d m * h n) atTop (𝓝 0) := by
      simpa using hh0.const_mul (4 * markovConst d m)
    filter_upwards [hfill, h4.eventually (ge_mem_nhds hδ)] with n hn1 hn2
    exact ⟨hn1, fun x hx => (Metric.closedBall_subset_closedBall hn2).trans (hball x hx)⟩
  filter_upwards [hP, hh0.eventually (ge_mem_nhds hε0)] with n hPn hhε
  have hK₁ : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hK₁c : IsCompact (tsupport χ) := hχ.compact.isCompact
  have hhn := hh n
  have hSp : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ ε / h n := fun i hi =>
    ((mem_annIdx (by positivity) i).1 hi).2
  have hWn := hW n hPn
  refine ⟨hϵ0, hϵ4, u n, tsupport χ, h n, CW, _, m, hWn, hK₁, fun c => ?_, fun i => ⟨?_, fun b => ?_⟩⟩
  · have hB := HB (fun i => C.x n (e n i)) (u n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
      hhε hε2 (annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) hSp c hf hflo hfup
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hB.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact congrArg (fun z => ENNReal.ofReal (C.f0 ω) * ‖z‖ₑ ^ 2)
        (lprM_sub_angFT_tvComb hWn hχ.smooth.continuous hχ.compact hK₁ L _ (tvCoef C.f0 χ L c) ω)
    · rw [hϵ2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAb (by positivity))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hk := hSp i.1 i.2
    have H0 := HA0 (fun i => C.x n (e n i)) (u n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
      hhε hε2 hk C.f0_meas hflo hfup
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul] at H0
    refine H0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, taper_qnorm_eq hf C.f0_int hχ, hϵ2]
    have hq := Hq (lat L i.1)
    have hfk : 0 ≤ C.f0 (lat L i.1) := (hf.pos _).le
    have hεb : 0 ≤ ε ^ (2 * β) := by positivity
    calc Ka0 * ε ^ (2 * β) * C.f0 (lat L i.1) ≤ A * cq * ε ^ (2 * β) * C.f0 (lat L i.1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA0' hεb) hfk
      _ = A * ε ^ (2 * β) * (cq * C.f0 (lat L i.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  · have hk := hSp i.1 i.2
    have Hγ := HA b (fun i => C.x n (e n i)) (u n) (tsupport χ) (h n) (lprKappa d m * h n ^ d) hWn hK₁c hK₁ hhn
      hhε hε2 hk C.f0_meas hflo hfup
    refine Hγ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hϵ2]
    have := (hf.pos (lat L i.1)).le
    have hX0 : 0 ≤ ε ^ (2 * β) * ((1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1)) := by positivity
    calc Ka b * ε ^ (2 * β) * ((1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1))
        = Ka b * (ε ^ (2 * β) * ((1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1))) := by ring
      _ ≤ A * (ε ^ (2 * β) * ((1 + ‖lat L i.1‖) ^ (-(2 * γ b)) * C.f0 (lat L i.1))) :=
          mul_le_mul_of_nonneg_right (hAa b) hX0
      _ = _ := by ring

/-- **`lem:tv-sum`(d) for every symbol of the class, on the full design** (Construction 3, fixed `κ`): from
`Constr3HypG` with `ε_U ≤ 1` eventually, there are `κ > 0`, `C_b`, `C_c`, `ρ₁` such that, for all `R ≥ 0`,
`η ∈ (0,1]` and `ρ ≥ max(ρ₁, 2R, 2r_L, 1)`, eventually in `n`, for every whitening of the full design and every even
measurable `g` with `|g| ≤ ∑_bB_bw_{γ_b}` and the power envelope system `(C₀∑B_bw_{γ_b}, C₀∑B_bw_{γ_b}w_1)`:
`κ{(1-η)(∫_{ρ≤|ω|≤K}g² - E_lat) - η⁻¹E_diag(ε'/C₀)} ≤ tr((ΠM_gΠ)²)`. -/
theorem constr3G_tr_lower (C : Bridge.P1CovData q N d) (γ : Fin q → ℝ)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (c0 : Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (hx : ∀ n, Function.Injective (C.x n)) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n))
      (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening) (Kp ρ ε' εU : ℕ → ℝ),
      Constr3HypG C k e Wh' γ χ L Kp ρ ε' εU →
      (∀ n, 0 ≤ εU n) → (∀ᶠ n in atTop, εU n ≤ 1) →
      ∀ R η : ℝ, 0 ≤ R → 0 < η → η ≤ 1 →
      (∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n) →
      ∀ᶠ n in atTop, ∀ (Wh : C.Whitening) (g : E → ℝ) (Bw : Fin q → ℝ) (C₀ : ℝ), 0 < C₀ → (∀ b, 0 ≤ Bw b) →
        Measurable g → (∀ ω, g (-ω) = g ω) → Integrable (fun ω => g ω * C.f0 ω) →
        (∀ ω, |g ω| ≤ ∑ b, Bw b * wP (γ b) ω) →
        EnvSys (latK d (2 * Real.pi / L) (ρ n) (Kp n)) g (powM C₀ Bw γ) (powO C₀ Bw γ) Cs →
        κ * ((1 - η) * ((∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), g ω ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ Bw γ) (powO C₀ Bw γ)) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n / C₀) (ρ n) (Kp n)
              (powM C₀ Bw γ) (powO C₀ Bw γ)) ≤
          (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1) *
            l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1)).trace := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := lem_tv_sum_d_paper_unif_pair hf hχ hne ha Cs L hL
  obtain ⟨ρ₁, hρ₁⟩ := hGt_pair_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB 1 one_pos
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set κ : ℝ := kappaU 0 1 (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹ with hκdef
  have hκ : 0 < κ := mul_pos (kappaU_pos' le_rfl zero_le_one (by linarith)) (by positivity)
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun hx k e he Wh' Kp ρ ε' εU hC3 hεU0 hεU1 R η hR hη0 hη1 hρ => ?_⟩
  filter_upwards [hC3, hεU1, hρ] with n hn hUn hρn Wh g Bw C₀ hC₀ hBw hgm hge hgi hgB hen
  obtain ⟨M', u, ut, hu1, hgram, hclose, hray⟩ := hn
  have h1 := (le_max_left _ _).trans hρn
  have h2 := (le_max_right _ _).trans hρn
  set U : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) × Fin 2 → (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M') → ℝ :=
    fun p => rvec (unitTwo p.2 • (Sum.elim (u p.1) 0 : Fin (k n) ⊕ Fin M' → ℂ)) with hUdef
  set Ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) × Fin 2 → (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M') → ℝ :=
    fun p => rvec (unitTwo p.2 • ut p.1) with hUtdef
  have hgramR : ∀ p p', Ut p ⬝ᵥ Ut p' =
      ((star (unitTwo p.2) * unitTwo p'.2) * TaperGrid.gramT C.f0 χ (lat L p.1.1) (lat L p'.1.1)).re := by
    intro p p'
    simp only [Ut, rvec_dot, star_smul_dot_smul, hgram]
  have hGt := hρ₁ (ρ n) (Kp n) ((le_max_left _ _).trans h1) Ut hgramR
  set M : Matrix (Fin (k n)) (Fin (k n)) ℝ := l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
    (fun p => g p.1) with hMdef
  have hMt : Mᵀ = M := l2Mat_transpose _ _
  have hUu : ∀ p, U p ⬝ᵥ U p = 1 := fun p => by
    simp only [U, dot_realify_unit, hu1 p.1, Complex.one_re]
  have hclR : ∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (Kp n)) × Fin 2 → ℝ,
      (∑ p, c p • (U p - Ut p)) ⬝ᵥ (∑ p, c p • (U p - Ut p)) ≤ εU n ^ 2 * ∑ p, c p ^ 2 := by
    intro c
    have := rvec_pair_close c (fun i => (Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ)) ut
    simp only [U, Ut]
    rw [this, ← sum_norm_sq_pair]
    exact hclose _
  have hdk : ∀ ω ∈ latK d (2 * Real.pi / L) (ρ n) (Kp n),
      ε' n * ∑ b, Bw b * wP (γ b) ω ≤ ε' n / C₀ * powM C₀ Bw γ ω := fun ω _ => by
    unfold powM; apply le_of_eq; field_simp
  have h := hT (α := (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M')) (β := Fin 0) (ρ n) (Kp n) R hR
    ((le_max_right _ _).trans h1) ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) 1 (by simp)
    (by simp) (realify (cBlock M)) (realify_cBlock_transpose M hMt) (fun _ => 1) U Ut (fun _ => 0) 0 (εU n)
    (γ₀ + 1) (fun _ => one_pos) (fun _ => le_rfl) hUu (fun p => by rw [testVec_blockOne]; exact hUu p)
    (fun p => by simp) (fun c => by simp) le_rfl (hεU0 n) (by linarith) hGt hclR 0 (ε' n / C₀)
    g (powM C₀ Bw γ) (powO C₀ Bw γ) (fun ω => ε' n * ∑ b, Bw b * wP (γ b) ω)
    hgm (continuous_powM _ _ _).measurable (continuous_powO _ _ _).measurable hen hdk
    (fun p => by
      simp only [U]
      rw [rayleigh_realify_blockOne]
      simp only [zero_add]
      exact hray g Bw hBw hgm hge hgi hgB p.1) η hη0 hη1
  rw [trace_realify_blockOne_sq, trace_mul_self_eq_sum_sq M hMt] at h
  simp only [zero_add] at h
  set Br := (1 - η) * ((∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), g ω ^ 2) -
        ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ Bw γ) (powO C₀ Bw γ)) -
        η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n / C₀) (ρ n) (Kp n) (powM C₀ Bw γ)
          (powO C₀ Bw γ) with hBr
  set S := ∑ i, ∑ l, M i l ^ 2
  set κn := kappaU 0 (εU n) (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹
  have hκS : κn * Br ≤ S := by linarith
  have hsub := hs_sub_le (fun ω => C.f0_pos ω) C.f0_meas C.f0_int (C.x n) (hx n) (e n) (he n) (Wh.W n)
    (Wh.eq_f0 n) (Wh.unit n) (Wh'.W n) (Wh'.eq_f0 n) (Wh'.unit n) hgm.aestronglyMeasurable hgi
  have hSM : S = (M * M).trace := (trace_mul_self_eq_sum_sq M hMt).symm
  have hSI : S ≤ (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1) *
      l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1)).trace := by
    rw [hSM]; exact hsub
  have hk : κ ≤ κn :=
    mul_le_mul_of_nonneg_right (kappaU_anti le_rfl le_rfl (hεU0 n) hUn (by linarith)) (by positivity)
  rcases le_or_gt 0 Br with hB0 | hB0
  · exact ((mul_le_mul_of_nonneg_right hk hB0).trans hκS).trans hSI
  · have : κ * Br ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hB0.le
    have : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
    linarith

/-- **Power envelope system for a single symbol from its gradient** (general; `envSys_pow_of_grad` for a symbol that
is not a linear combination of fixed scores): if `|g| ≤ C_e∑_bB_bw_{γ_b}` everywhere and `g` is differentiable off
the origin with `‖∇g‖ ≤ C_g∑_bB_bw_{γ_b+1}`, then `(C₀∑_bB_bw_{γ_b}, C₀∑_bB_bw_{γ_b}w_1)` is an envelope system for
`g` on every set, with `C₀`, `C_s` depending only on `C_e`, `C_g`, `d`. -/
theorem envSys_of_grad_fun {γ : Fin q → ℝ} (hγ : ∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2) (Ce Cg : ℝ) :
    ∃ C₀ Cs : ℝ, 0 < C₀ ∧ ∀ (K : Set E) (g : E → ℝ) (Dg : E → E →L[ℝ] ℝ) (Bw : Fin q → ℝ), (∀ b, 0 ≤ Bw b) →
      (∀ ω, |g ω| ≤ Ce * ∑ b, Bw b * wP (γ b) ω) →
      (∀ ω, ω ≠ 0 → HasFDerivAt g (Dg ω) ω) → (∀ ω, ω ≠ 0 → ‖Dg ω‖ ≤ Cg * ∑ b, Bw b * wP (γ b + 1) ω) →
      EnvSys K g (powM C₀ Bw γ) (powO C₀ Bw γ) Cs := by
  set G : ℝ := (d : ℝ) / 2 + 1 with hGdef
  have hG1 : 1 ≤ G := by simp only [hGdef]; have : (0 : ℝ) ≤ d / 2 := by positivity
                         linarith
  set T : ℝ := (2 : ℝ) ^ G with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by linarith)
  set C₀ : ℝ := max (max (2 * max Ce 0) (max Cg 0 * T)) 1 with hC₀
  have hC₀p : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC₀0 : 0 ≤ C₀ := hC₀p.le
  have hCe2 : 2 * max Ce 0 ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hCgT : max Cg 0 * T ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hγG : ∀ a, γ a ≤ G := fun a => by have := (hγ a).2; simp only [hGdef]; linarith
  refine ⟨C₀, T ^ 2, hC₀p, fun K g Dg Bw hBw hgb hgd hgD => ?_⟩
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hnear : ∀ (ω k : E), ‖ω - k‖ ≤ ‖k‖ / 2 → ∀ a,
      wP (γ a) ω ≤ T * wP (γ a) k ∧ wP (γ a) k ≤ T * wP (γ a) ω := fun ω k h a =>
    rpow_neg_near h (hγ a).1 (hγG a)
  have hnear1 : ∀ (ω k : E), ‖ω - k‖ ≤ ‖k‖ / 2 →
      wP 1 ω ≤ T * wP 1 k ∧ wP 1 k ≤ T * wP 1 ω := fun ω k h =>
    rpow_neg_near h zero_le_one hG1
  have hT0 : 0 < T := by linarith
  have hS0 : ∀ ω : E, 0 ≤ ∑ b, Bw b * wP (γ b) ω := fun ω =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hBw b) (wP_nonneg _ _)
  have hgb' : ∀ ω : E, |g ω| ≤ max Ce 0 * ∑ b, Bw b * wP (γ b) ω := fun ω =>
    (hgb ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hS0 ω))
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω k h => ?_, fun ω k h => ?_, fun ω _ => ?_, fun k _ ω => ?_,
    fun k _ ω h => ?_⟩
  · unfold powM; exact mul_nonneg hC₀0 (hS0 ω)
  · unfold powO
    exact mul_nonneg hC₀0 (Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (hBw a) (wP_nonneg _ _)) (wP_nonneg _ _))
  · have hup : ∑ a, Bw a * wP (γ a) ω ≤ T ^ 2 * ∑ a, Bw a * wP (γ a) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e1 := mul_le_mul_of_nonneg_left (hnear ω k h a).1 (hBw a)
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTT (wP_nonneg (γ a) k)) (hBw a)
      nlinarith
    have hlo : ∑ a, Bw a * wP (γ a) k ≤ T ^ 2 * ∑ a, Bw a * wP (γ a) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e1 := mul_le_mul_of_nonneg_left (hnear ω k h a).2 (hBw a)
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTT (wP_nonneg (γ a) ω)) (hBw a)
      nlinarith
    unfold powM
    have hT2 : 0 < T ^ 2 := by positivity
    constructor
    · rw [inv_mul_le_iff₀ hT2]; nlinarith
    · nlinarith
  · have hprod : ∀ a, Bw a * wP (γ a) ω * wP 1 ω ≤ T ^ 2 * (Bw a * wP (γ a) k * wP 1 k) ∧
        Bw a * wP (γ a) k * wP 1 k ≤ T ^ 2 * (Bw a * wP (γ a) ω * wP 1 ω) := by
      intro a
      obtain ⟨h1, h2⟩ := hnear ω k h a
      obtain ⟨h3, h4⟩ := hnear1 ω k h
      have := wP_nonneg (γ a) k; have := wP_nonneg (γ a) ω; have := wP_nonneg 1 k; have := wP_nonneg 1 ω
      have hv := hBw a
      constructor
      · have : wP (γ a) ω * wP 1 ω ≤ (T * wP (γ a) k) * (T * wP 1 k) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
        nlinarith
      · have : wP (γ a) k * wP 1 k ≤ (T * wP (γ a) ω) * (T * wP 1 ω) :=
          mul_le_mul h2 h4 (by positivity) (by positivity)
        nlinarith
    have hup : ∑ a, Bw a * wP (γ a) ω * wP 1 ω ≤ T ^ 2 * ∑ a, Bw a * wP (γ a) k * wP 1 k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hprod a).1
    have hlo : ∑ a, Bw a * wP (γ a) k * wP 1 k ≤ T ^ 2 * ∑ a, Bw a * wP (γ a) ω * wP 1 ω := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hprod a).2
    unfold powO
    have hT2 : 0 < T ^ 2 := by positivity
    constructor
    · rw [inv_mul_le_iff₀ hT2]; nlinarith
    · nlinarith
  · -- (S1a)
    unfold powM
    refine (hgb' ω).trans (mul_le_mul_of_nonneg_right ?_ (hS0 ω))
    have := le_max_right Ce 0
    linarith
  · -- (S1b), Peetre
    rw [finrank_euclideanSpace_fin]
    have hP : 1 ≤ 1 + ‖ω - k‖ := by linarith [norm_nonneg (ω - k)]
    set P : ℝ := (1 + ‖ω - k‖) ^ ((d : ℝ) / 2)
    have hP1 : 1 ≤ P := Real.one_le_rpow hP (by positivity)
    have hw : ∀ b, wP (γ b) ω ≤ P * wP (γ b) k := fun b => by
      unfold wP
      refine (peetre_rpow ω k (hγ b).1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Real.rpow_le_rpow_of_exponent_le hP (hγ b).2
    have hsw : ∑ b, Bw b * wP (γ b) ω ≤ P * ∑ b, Bw b * wP (γ b) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have := mul_le_mul_of_nonneg_left (hw b) (hBw b)
      linarith
    have hS1 : ∑ b, Bw b * wP (γ b) k ≤ P * ∑ b, Bw b * wP (γ b) k := le_mul_of_one_le_left (hS0 k) hP1
    have hCe0 := le_max_right Ce 0
    unfold powM
    calc |g ω - g k| ≤ |g ω| + |g k| := abs_sub _ _
      _ ≤ max Ce 0 * ∑ b, Bw b * wP (γ b) ω + max Ce 0 * ∑ b, Bw b * wP (γ b) k := add_le_add (hgb' ω) (hgb' k)
      _ ≤ max Ce 0 * (P * ∑ b, Bw b * wP (γ b) k) + max Ce 0 * (P * ∑ b, Bw b * wP (γ b) k) := by
          gcongr
      _ = P * (2 * max Ce 0 * ∑ b, Bw b * wP (γ b) k) := by ring
      _ ≤ P * (C₀ * ∑ b, Bw b * wP (γ b) k) := by
          gcongr
          · exact hS0 k
  · -- (S2), mean value theorem on `B(k, |k|/2)`
    rcases eq_or_ne k 0 with hk0 | hk0
    · subst hk0
      have : ω = 0 := by simpa using h
      subst this
      simp only [sub_self, abs_zero, norm_zero, zero_mul, le_refl]
    have hconv : Convex ℝ (Metric.closedBall k (‖k‖ / 2)) := convex_closedBall _ _
    have hne0 : ∀ ξ ∈ Metric.closedBall k (‖k‖ / 2), ξ ≠ 0 := by
      intro ξ hξ h0
      rw [Metric.mem_closedBall, dist_eq_norm, h0, zero_sub, norm_neg] at hξ
      have : 0 < ‖k‖ := norm_pos_iff.2 hk0
      linarith
    have hbd : ∀ ξ ∈ Metric.closedBall k (‖k‖ / 2),
        ‖Dg ξ‖ ≤ max Cg 0 * T * ∑ b, Bw b * wP (γ b) k * wP 1 k := by
      intro ξ hξ
      have hξ' := hξ
      rw [Metric.mem_closedBall, dist_eq_norm] at hξ'
      have hb : ∀ b, wP (γ b + 1) ξ ≤ T * (wP (γ b) k * wP 1 k) := fun b => by
        have h1 := (rpow_neg_near hξ' (by linarith [(hγ b).1] : 0 ≤ γ b + 1)
          (by linarith [hγG b, (hγ b).2] : γ b + 1 ≤ G)).1
        have : wP (γ b + 1) ξ ≤ T * wP (γ b + 1) k := h1
        rwa [wP_add_one (γ b) k] at this
      have hsum : ∑ b, Bw b * wP (γ b + 1) ξ ≤ T * ∑ b, Bw b * wP (γ b) k * wP 1 k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have := mul_le_mul_of_nonneg_left (hb b) (hBw b)
        linarith
      have hs0 : 0 ≤ ∑ b, Bw b * wP (γ b + 1) ξ :=
        Finset.sum_nonneg fun b _ => mul_nonneg (hBw b) (wP_nonneg _ _)
      calc ‖Dg ξ‖ ≤ Cg * ∑ b, Bw b * wP (γ b + 1) ξ := hgD ξ (hne0 ξ hξ)
        _ ≤ max Cg 0 * ∑ b, Bw b * wP (γ b + 1) ξ := mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
        _ ≤ max Cg 0 * (T * ∑ b, Bw b * wP (γ b) k * wP 1 k) :=
            mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
        _ = _ := by ring
    have hk : k ∈ Metric.closedBall k (‖k‖ / 2) := Metric.mem_closedBall_self (by positivity)
    have hω : ω ∈ Metric.closedBall k (‖k‖ / 2) := by rw [Metric.mem_closedBall, dist_eq_norm]; exact h
    have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun ξ hξ => (hgd ξ (hne0 ξ hξ)).hasFDerivWithinAt) hbd hk hω
    rw [Real.norm_eq_abs] at hmv
    have hS1 : 0 ≤ ∑ b, Bw b * wP (γ b) k * wP 1 k :=
      Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hBw b) (wP_nonneg _ _)) (wP_nonneg _ _)
    unfold powO
    have hn := norm_nonneg (ω - k)
    calc |g ω - g k| ≤ (max Cg 0 * T * ∑ b, Bw b * wP (γ b) k * wP 1 k) * ‖ω - k‖ := hmv
      _ ≤ (C₀ * ∑ b, Bw b * wP (γ b) k * wP 1 k) * ‖ω - k‖ := by
          apply mul_le_mul_of_nonneg_right _ hn
          exact mul_le_mul_of_nonneg_right hCgT hS1
      _ = _ := by ring

end MLEJets.Part1Lower

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower GaussianLean.L2CosSin GaussianLean.L2Compression

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The nonlinear symbol `r_ϑ = f_{ϑ,η₀}/f₀ - 1`. -/
noncomputable def rTh (θ : Fin q → ℝ) (ω : E) : ℝ :=
  Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1

/-- **Envelope bounds for the nonlinear symbol** (`ass:nlglobal`: `ass:scorebounds` with the bounds on the
`ω`-gradients at every parameter): on `Θ ⊆ U`, `|r_ϑ| ≤ C_e∑_a|ϑ_a-ϑ₀_a|w_{γ_a}` everywhere, and off the origin
`r_ϑ` is differentiable with `‖∇r_ϑ‖ ≤ C_g∑_a|ϑ_a-ϑ₀_a|w_{γ_a+1}`, from `‖∇log f_ϑ - ∇log f₀‖ ≤
A∑_a|ϑ_a-ϑ₀_a|w_{γ_a}w_1`. -/
theorem rTh_bounds {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω)) :
    ∃ Ce Cg : ℝ, ∀ θ ∈ Θ, (∀ ω, |P.rTh θ ω| ≤ Ce * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω) ∧
      (∀ ω : E, ω ≠ 0 → HasFDerivAt (P.rTh θ)
        (Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) • (Lω θ ω - Lω P.θ0 ω)) ω) ∧
      ∀ ω : E, ω ≠ 0 → ‖Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) • (Lω θ ω - Lω P.θ0 ω)‖ ≤
        Cg * ∑ a, |θ a - P.θ0 a| * wP (P.γ a + 1) ω := by
  set Kx : ℝ := P.Cℓ * (q * P.RU)
  refine ⟨Real.exp Kx * P.Cℓ, Real.exp Kx * max A 0, fun θ hθ => ?_⟩
  have hθU := hΘU hθ
  set δ : Fin q → ℝ := θ - P.θ0
  have hθe : P.θ0 + δ = θ := by simp [δ]
  have hδ : ∀ a, |δ a| ≤ P.RU := fun a =>
    (norm_le_pi_norm δ a).trans (P.U_bd θ hθU)
  have hRU : 0 ≤ P.RU := by simpa using P.U_bd P.θ0 P.θ0_mem
  have hw : ∀ a (ω : E), wN (P.γ a) ‖ω‖ = wP (P.γ a) ω := fun a ω => by simp only [wP, wN, abs_norm]
  have hw1 : ∀ a (ω : E), wP (P.γ a) ω ≤ 1 := fun a ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [P.γ_nonneg a])
  have hS0 : ∀ ω : E, 0 ≤ ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω := fun ω =>
    Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
  have hx : ∀ ω : E, |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω := by
    intro ω
    have := P.ell_loc_sub_le (δ := δ) (by rw [hθe]; exact hθU) ω
    rw [hθe] at this
    simpa only [δ, Pi.sub_apply, hw] using this
  have hxK : ∀ ω : E, |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ Kx := by
    intro ω
    refine (hx ω).trans (mul_le_mul_of_nonneg_left ?_ P.Cℓ_nonneg)
    calc ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω ≤ ∑ _a : Fin q, P.RU := Finset.sum_le_sum fun a _ => by
          have := hδ a; have := hw1 a ω; have := wP_nonneg (P.γ a) ω
          simp only [δ, Pi.sub_apply] at *
          nlinarith [abs_nonneg (θ a - P.θ0 a)]
      _ = q * P.RU := by simp
  have hr : P.rTh θ = fun ω => Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) - 1 := by
    funext ω; simp only [rTh, Real.exp_sub]
  refine ⟨fun ω => ?_, fun ω hω => ?_, fun ω hω => ?_⟩
  · rw [hr]
    refine (abs_exp_sub_one_le' _).trans ?_
    calc Real.exp |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω| * |P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω|
        ≤ Real.exp Kx * (P.Cℓ * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω) :=
          mul_le_mul (Real.exp_le_exp.2 (hxK ω)) (hx ω) (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  · rw [hr]
    exact (((hLd θ hθ ω hω).sub (hLd P.θ0 hθ0 ω hω)).exp).sub_const 1
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) ≤ Real.exp Kx :=
      Real.exp_le_exp.2 ((le_abs_self _).trans (hxK ω))
    have hS : 0 ≤ ∑ a, |θ a - P.θ0 a| * wP (P.γ a + 1) ω :=
      Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
    have h2 : ‖Lω θ ω - Lω P.θ0 ω‖ ≤ max A 0 * ∑ a, |θ a - P.θ0 a| * wP (P.γ a + 1) ω := by
      refine (hLdiff θ hθ ω hω).trans ?_
      simp only [wP_add_one]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by simpa only [wP_add_one] using hS)
    calc Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) * ‖Lω θ ω - Lω P.θ0 ω‖
        ≤ Real.exp Kx * (max A 0 * ∑ a, |θ a - P.θ0 a| * wP (P.γ a + 1) ω) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

/-- `tr(Eₙ(u)²)` is the squared compression of `r_ϑ`, `ϑ = ϑ₀ + Δₙu`. -/
lemma trG_eq_rTh {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    (u : Fin q → ℝ) :
    P.trG K x hx n u =
      (l2Mat (csMeas volume) (csBasis (P.cov K x (P.Δn K x hx)).f0 ((P.cov K x (P.Δn K x hx)).x n)
          (((P.cov K x (P.Δn K x hx)).sqrtWhitening hx).W n)⁻¹)
          (fun p => P.rTh (p3Loc P.θ0 (P.Δn K x hx n) u) p.1) *
        l2Mat (csMeas volume) (csBasis (P.cov K x (P.Δn K x hx)).f0 ((P.cov K x (P.Δn K x hx)).x n)
          (((P.cov K x (P.Δn K x hx)).sqrtWhitening hx).W n)⁻¹)
          (fun p => P.rTh (p3Loc P.θ0 (P.Δn K x hx n) u) p.1)).trace := by
  unfold trG L2Rep.Eη
  rfl

set_option maxHeartbeats 1000000 in
/-- **(ID1) of `prop:kl-ID` for the nonlinear symbol on the concrete model** (proof of `prop:quident`, Construction 3
at `K = ε/h` applied to `r_ϑ`, `lem:quclose`(c), `lem:tv-sum`(d)): there are constants such that for every
`ε ∈ (0,½]` with `Aε^{2β} ≤ 1/16` and `ε_U = 2(1+√γ_G)(Aε^{2β})^{1/2} ≤ 1`, all `R ≥ 0`, `η ∈ (0,1]` and inner radii
`ρ_n ≥ max(ρ₁, 2R, 2r_L, 1)`, eventually in `n` and for every `u` with `ϑ = ϑ₀ + Δₙu ∈ Θ`,
`κ{(1-η)(∫_{ρ≤|ω|≤ε/h}r_ϑ² - E_lat) - η⁻¹E_diag} ≤ tr(Eₙ(u)²)`, with the power envelopes of the coefficients
`v_a = C_e(ϑ_a - ϑ₀_a)` and `E_diag` at closeness `C_q(Aε^{2β})^{1/2}/C₀`. -/
theorem trG_ge_constr3 (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ y, χ y ≠ 0) (h1 : ∀ y, |χ y| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L) {K₂ : Set E} (hK₂ : tsupport χ ⊆ interior K₂) (m : ℕ)
    (hβm : P.s + d < 2 * (m : ℝ) + 2) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ h n) (ρ : ℕ → ℝ) :
    ∃ Aε Cq γG κ Cb Cc ρ₁ C₀ Ce : ℝ, 0 ≤ Aε ∧ 0 ≤ Cq ∧ 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ 0 < C₀ ∧ 0 < Ce ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → Aε * ε ^ P.s ≤ 1 / 16 →
      2 * (1 + Real.sqrt γG) * Real.sqrt (Aε * ε ^ P.s) ≤ 1 →
      ∀ R η : ℝ, 0 ≤ R → 0 < η → η ≤ 1 →
      (∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n) →
      ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
        κ * ((1 - η) * ((∫ ω in (closedAnnulus (ρ n) (ε / h n) : Set E),
              P.rTh (p3Loc P.θ0 (P.Δn K x hx n) u) ω ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (ε / h n) 0
              (powM C₀ (fun a => |Ce * (p3Loc P.θ0 (P.Δn K x hx n) u a - P.θ0 a)|) P.γ)
              (powO C₀ (fun a => |Ce * (p3Loc P.θ0 (P.Δn K x hx n) u a - P.θ0 a)|) P.γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) (P.s + (d : ℝ) / 2) R)
            (Cq * Real.sqrt (Aε * ε ^ P.s) / C₀) (ρ n) (ε / h n)
            (powM C₀ (fun a => |Ce * (p3Loc P.θ0 (P.Δn K x hx n) u a - P.θ0 a)|) P.γ)
            (powO C₀ (fun a => |Ce * (p3Loc P.θ0 (P.Δn K x hx n) u a - P.θ0 a)|) P.γ)) ≤
        P.trG K x hx n u := by
  classical
  set β : ℝ := P.s / 2 with hβdef
  have h2β : 2 * β = P.s := by ring
  have hβ : (d : ℝ) < 2 * β := by rw [h2β]; exact P.s_gt
  have hβ0 : 0 < β := by linarith
  set C := P.cov K x (P.Δn K x hx) with hCdef
  have hflo : ∀ ω : E, P.c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω := fun ω => by rw [h2β]; exact P.lo ω
  have hfup : ∀ ω : E, C.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by rw [h2β]; exact P.hi ω
  have hf : DensityRatio C.f0 (P.C0 / P.c0) (2 * β) :=
    densityRatio_of_power P.c0_pos hβ0.le C.f0_meas hflo hfup
  have heven : ∀ ω : E, C.f0 (-ω) = C.f0 ω := fun ω => by
    show Real.exp _ = Real.exp _; rw [P.even]
  have hγ' : ∀ a, 0 ≤ P.γ a ∧ P.γ a ≤ (d : ℝ) / 2 := fun a => ⟨P.γ_nonneg a, by linarith [hγd a]⟩
  obtain ⟨Ce0, Cg, hrb⟩ := P.rTh_bounds hΘU hθ0 Lω hLd hLdiff
  set Ce : ℝ := max Ce0 1 with hCedef
  have hCe : 0 < Ce := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C₀, Cs, hC₀, henv⟩ := envSys_of_grad_fun (d := d) hγ' 1 (Cg / Ce)
  obtain ⟨Aε, Cq, γG, hA0, hCq, hγG, H3⟩ := constr3HypG_concrete C hd P.c0_pos P.C0_pos hβ hflo hfup heven hχ hne
    h1 a0 hL hsupp hK₂ m (by rw [h2β]; exact hβm) P.γ P.γ_nonneg hγd hx h hh hh0 hfill ρ
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hlow⟩ := constr3G_tr_lower C P.γ hf hslow hχ hne a0 hL hsupp h1
    (aτ := 2 * β + (d : ℝ) / 2) le_rfl Cs
  refine ⟨Aε, Cq, γG, κ, Cb, Cc, ρ₁, C₀, Ce, hA0, hCq, hκ, hCb, hCc, hC₀, hCe,
    fun ε hε0 hε2 hAε hU1 R η hR hη0 hη1 hbig => ?_⟩
  rw [← h2β] at hAε hU1 ⊢
  obtain ⟨k, e, he, Wh', hC3⟩ := H3 ε hε0 hε2 hAε
  have hfin := hlow hx k e he Wh' (fun n => ε / h n) ρ _ _ hC3 (fun _ => by positivity)
    (Eventually.of_forall fun _ => hU1) R η hR hη0 hη1 hbig
  filter_upwards [hfin] with n hn u hu
  set θ := p3Loc P.θ0 (P.Δn K x hx n) u
  have hθ : θ ∈ Θ := hu
  obtain ⟨hb1, hb2, hb3⟩ := hrb θ hθ
  set g : E → ℝ := P.rTh θ
  set Bw : Fin q → ℝ := fun a => |Ce * (θ a - P.θ0 a)|
  have hBw : ∀ a, 0 ≤ Bw a := fun a => abs_nonneg _
  have hBwe : ∀ a, Bw a = Ce * |θ a - P.θ0 a| := fun a => by
    simp only [Bw, abs_mul, abs_of_pos hCe]
  have hgm : Measurable g := by
    have h1' : Measurable fun ω : E => Real.exp (P.ℓ θ P.η0 ω) := Real.measurable_exp.comp (P.meas _ _)
    have h2' : Measurable fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω) := Real.measurable_exp.comp (P.meas _ _)
    exact (h1'.div h2').sub_const 1
  have hge : ∀ ω, g (-ω) = g ω := fun ω => by simp only [g, rTh, P.even]
  have hgi : Integrable fun ω => g ω * C.f0 ω := by
    refine ((P.integrable_exp θ P.η0).sub (P.integrable_exp P.θ0 P.η0)).congr
      (Eventually.of_forall fun ω => ?_)
    have : Real.exp (P.ℓ P.θ0 P.η0 ω) ≠ 0 := (Real.exp_pos _).ne'
    show _ = (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)
    rw [sub_mul, div_mul_cancel₀ _ this, one_mul]
    rfl
  have hgB : ∀ ω, |g ω| ≤ ∑ b, Bw b * wP (P.γ b) ω := fun ω => by
    refine (hb1 ω).trans ?_
    have hS : 0 ≤ ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω := Finset.sum_nonneg fun a _ =>
      mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
    calc Ce0 * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω ≤ Ce * ∑ a, |θ a - P.θ0 a| * wP (P.γ a) ω :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS
      _ = ∑ b, Bw b * wP (P.γ b) ω := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [hBwe]; ring
  have hgB1 : ∀ ω, |g ω| ≤ 1 * ∑ b, Bw b * wP (P.γ b) ω := fun ω => by rw [one_mul]; exact hgB ω
  have hgD : ∀ ω : E, ω ≠ 0 → ‖Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) • (Lω θ ω - Lω P.θ0 ω)‖ ≤
      Cg / Ce * ∑ b, Bw b * wP (P.γ b + 1) ω := fun ω hω => by
    refine (hb3 ω hω).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hBwe]; field_simp
  have hE := henv (latK d (2 * Real.pi / L) (ρ n) (ε / h n)) g
    (fun ω => Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) • (Lω θ ω - Lω P.θ0 ω)) Bw hBw hgB1 hb2 hgD
  have key := hn ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) g Bw C₀ hC₀ hBw hgm hge hgi hgB hE
  rw [trG_eq_rTh]
  exact key

end MLEJets.Bridge.P1ScoreFamily
