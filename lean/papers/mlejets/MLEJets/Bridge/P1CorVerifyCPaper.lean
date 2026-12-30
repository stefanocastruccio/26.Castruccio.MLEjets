import MLEJets.Bridge.P1CorVerifyGridEnv
import MLEJets.Bridge.P1CorVerifyGridMain
import MLEJets.Bridge.P1CorVerifyCGridCount

/-!
# `cor:verify`(c) at paper level: regular grids

Paper: `supp/part1.tex`, Corollary `cor:verify`(c) (l.253): "*Grids*, under the conditions of Theorem `M-thm:main2`
(for Assumption `ass:ident`, together with Assumption `ass:global`), with `Γₙ` converging to the normalised Whittle
information"; proof l.417-419 ("(c) is Theorem `M-thm:grid`"). Conditions: `sections/part1.tex` l.49-57 (`thm:main2`),
`supp/part3.tex` l.12-16 (`ass:global`), l.32-56 (Assumptions A-C), `supp/notation.tex` l.51-61 (`ass:info`,
`ass:ident`).

* `whJL_pos`: `J_{h,aa} > 0` from the first part of Assumption C.
* **`P1ScoreLocal'.cor_verify_c_paper`**: on the Part 1 model (the `retΘ` extension of `P : P1ScoreLocal' q`, any
  `q`, with nuisance) on the grid `G_h = hℤ^d ∩ D`, with `ass:global` in the paper's form
  `∫_{C_h}(f_{ϑ,η₀,h}/f_{ϑ₀,η₀,h} - 1)² ≥ c|Δ_h^{-1}(ϑ-ϑ₀)|² - C`, `Δ_h = diag(Ĩ_h)^{-1/2}`:
  `thm:grid`(a) `Δ_h(Iₙ - Ĩ_h)Δ_h → 0`; `Δ_hIₙΔ_h → Γ`; `Γₙ = ΔₙIₙΔₙ → Γ` with the `Δₙ = diag(Iₙ)^{-1/2}` of
  `ass:info`; `ass:info`; `ass:ident` (full `IdentAss`); both clauses of `thm:main1`(b).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix Module
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal'

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreLocal' q N d)

/-- `f_ϑ = f_{ϑ,η₀}` in coordinates `ℝ^d` (the density of `ass:global`). -/
noncomputable def fθL (θ : Fin q → ℝ) (v : Fin d → ℝ) : ℝ := Real.exp (P.ℓ θ P.η0 (WithLp.toLp 2 v))

/-- `J_{h,aa} > 0` from the first part of Assumption C (`∫_{C_h} m_a² ≤ C J_{h,aa}`, `c_D > 0`). -/
lemma whJL_pos {cD : ℝ} (hcD : 0 < cD) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    (n : ℕ) (a : Fin q) : 0 < P.whJL cD h n a a := by
  obtain ⟨C1, hC1⟩ := hC1
  have hI : 0 < ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      (integrableOn_gridCube ((continuous_mEnv _ _).pow 2) _ _)]
    have hsupp : Function.support (fun ω => mEnv (d := d) (h n) (P.γ a) ω ^ 2) = Set.univ :=
      Set.eq_univ_of_forall fun ω => (pow_pos (mEnv_pos _ _ ω) 2).ne'
    rw [hsupp, Set.univ_inter, pos_iff_ne_zero]
    intro h0
    have hr : (0 : ℝ) ≤ (1 - 0) * π / h n := div_nonneg (by simp [pi_pos.le]) (hh n).le
    have hv := volume_gridCube (d := d) hr
    rw [h0, ENNReal.toReal_zero] at hv
    have : 0 < (2 * ((1 - 0) * π / h n)) ^ d :=
      pow_pos (mul_pos two_pos (div_pos (by simp [pi_pos]) (hh n))) _
    linarith
  have hJ0 : 0 ≤ P.whJL cD h n a a :=
    mul_nonneg (by positivity) (setIntegral_nonneg (gridCube_measurable _ _) fun ω _ => mul_self_nonneg _)
  rcases hJ0.lt_or_eq with h' | h'
  · exact h'
  · have := hC1 n a; rw [← h', mul_zero] at this; linarith

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 1600000 in
/-- **`cor:verify`(c), regular grids, at paper level** (`supp/part1.tex` l.253, proof l.417-419).

Model: `P : P1ScoreLocal' q N d` (any number `q` of jet coordinates, nuisance `η ∈ N`, `ass:ellip` and
`ass:score`(a) on `Θ' × H'` = `P.U × P.H'`), the `retΘ` extension `Pe` of `genmle_paper_F5`, observed on the grid
`x_j = h m_j`, `{m_j} = {k : hk ∈ D}` (`Nₙ ≥ 1`; `Nₙ → ∞` is derived, `grid_card_tendsto`). Hypotheses and the paper lines (`thm:main2` = `sections/part1.tex` l.49-52;
the precise conditions are Assumptions A-C of `supp/part3.tex` l.32-56 and `ass:global` l.12-16):
* `Dd`: `D` bounded, measurable, `|D̄| > 0`, `|∂D| = 0` (`G_h = hℤ^d ∩ D`, `supp/part3.tex` l.3); `h → 0`, `h ≤ 1`.
* `Θ` compact convex, `Θ ∈ 𝓝 ϑ₀`, `Θ ⊆ Θ'` (`ass:global` l.13: "`Θ` a compact box containing `ϑ₀` in its
  interior"; a box is a special case).
* `hC2`: `ϑ ↦ f_ϑ` `C²` (Assumption B, l.37).
* `hfω, hfω'`, `hgω, hgω'`: (B2) at the truth, `|∇_ω f| ≤ C(1+|ω|)⁻¹f`, `|∇_ω ∂_jf| ≤ Cw_j(1+|ω|)⁻¹f`
  (l.40, (B2); "`log f` varying slowly in frequency", `thm:main2`).
* `hγd`: `γ_j ≤ d/2` (Assumption B, l.37).
* `hC1`: first part of Assumption C, `∫_{C_h} m_j² ≤ C Ĩ_{h,jj}` (l.55).
* `hΓ, hW`: second part of Assumption C, `Δ_hĨ_hΔ_h → Γ ≻ 0` (l.55; "Whittle information nondegenerate").
* `H`: `H ⊆ H'`, compact, convex, `η₀ ∈ H`, nonempty interior (`ass:global` l.13-14, `ass:ident`); `H ⊆ B(η₀,R)` is
  the radius of the `retΘ` extension (as in `cor_verify_a_paper`).
* `Lω, hLd, hLb, hL0, hLdiff`: the `ω`-gradient bounds "at every point" of `ass:global` (l.14): `f_ϑ` is `C¹` in
  `ω ≠ 0`, `|∇_ω log f_ϑ| ≤ C`, `|∇_ω log f_{ϑ₀}| ≤ Cw_1`, and the gradient bound of (B2) for `∂_j f_ϑ` in the
  integrated form `|∇_ω log f_ϑ - ∇_ω log f_{ϑ₀}| ≤ C ∑_j |ϑ_j - ϑ₀_j| w_j w_1`.
* `hglob`: the inequality of `ass:global` (l.15) verbatim, with `|Δ_h^{-1}(ϑ-ϑ₀)|² = ∑_a Ĩ_{h,aa}(ϑ_a-ϑ₀_a)²`.

Conclusions (`Iₙ` the Fisher information of the grid data at the truth, `Ĩ_h = J_h` the Whittle information,
`Δ_h = diag(Ĩ_h)^{-1/2}`):
1. `thm:grid`(a): `Δ_h(Iₙ - Ĩ_h)Δ_h → 0`;
2. `Δ_hIₙΔ_h → Γ` (the limit of the normalised Whittle information);
3. `Γₙ = ΔₙIₙΔₙ → Γ` with `Δₙ = diag(Iₙ)^{-1/2}` (`ass:info`'s `Γₙ`);
4. `ass:info`; 5. `ass:ident` (full `IdentAss`);
6.-7. `thm:main1`(b), both clauses of `genmle_paper_F5`. -/
theorem cor_verify_c_paper (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hN1 : ∀ n, 1 ≤ Nn n)
    (hC2 : P.ScoreC2)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0L (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0L a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    (Lω : (Fin q → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 →
      HasFDerivAt (fun w' : Fin d → ℝ => P.ℓ θ P.η0 (WithLp.toLp 2 w')) (Lω θ w) w)
    (hLb : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w‖ ≤ AL)
    (hL0 : ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω P.θ0 w‖ ≤ AL * wN 1 ‖(WithLp.toLp 2 w : E)‖)
    (hLdiff : ∀ θ ∈ Θ, ∀ w : Fin d → ℝ, w ≠ 0 → ‖Lω θ w - Lω P.θ0 w‖ ≤
      AL * ∑ a, |θ a - P.θ0 a| * (wN (P.γ a) ‖(WithLp.toLp 2 w : E)‖ * wN 1 ‖(WithLp.toLp 2 w : E)‖))
    (hglob : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ∑ a, P.whJL cD h n a a * (θ a - P.θ0 a) ^ 2 - C ≤
        ∫ ω in (Ch (h n) : Set E), (foldE (h n) (P.fθL θ) ω / foldE (h n) P.f0L ω - 1) ^ 2) :
    let M := P1ScoreFamily.model (Pe) Nn x hx Θ Dd (P1ScoreFamily.fieldO (Pe) Nn x hx Dd)
      (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx) (P1ScoreFamily.klM' (Pe) Nn x hx)
    let Δh : ℕ → Fin q → ℝ := fun n a => P.whJL cD h n a a ^ (-(1 : ℝ) / 2)
    (∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ Nn x hx n a b - P.whJL cD h n a b) * Δh n b) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => Δh n a * (Pe).Iθ Nn x hx n a b * Δh n b) atTop (𝓝 (Γ a b))) ∧
    (∀ a b, Tendsto (fun n => (Pe).Δn Nn x hx n a * (Pe).Iθ Nn x hx n a b * (Pe).Δn Nn x hx n b) atTop
      (𝓝 (Γ a b))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField (Pe).μ0] AsymptoticStats.fieldLogLik (Pe).μ0 Dd ((Pe).Qf η)) ∧
          MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q) (Pe).μ0 x Lc H S) := by
  intro M Δh
  have hNt : Tendsto Nn atTop atTop := grid_card_tendsto hd hDd0 hDf hh hgrid hh0
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hf : (Pe).f0R = P.f0L := P.ret_f0R Dr hR
  have hg : (Pe).g0R = P.g0L := P.ret_g0R Dr hR
  have hJ : ∀ n a b, (Pe).whJ cD h n a b = P.whJL cD h n a b := fun n a b => by
    unfold P1ScoreFamily.whJ whJL; rw [hf, hg]
  have hcD0 : 0 < cD := by rw [hcD]; exact div_pos hDd0 (pow_pos (by positivity) _)
  have hJpos : ∀ n a, 0 < P.whJL cD h n a a := P.whJL_pos hcD0 hh hC1
  have hΔpos : ∀ n a, 0 < Δh n a := fun n a => rpow_pos_of_pos (hJpos n a) _
  -- `Δ_hIₙΔ_h → Γ` (`cor_verify_c_info` on `Pe`)
  have hci := (Pe).cor_verify_c_info hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hAω
      (by rw [hf]; exact hfω) (by rw [hf]; exact hfω') (by rw [hg]; exact hgω) (by rw [hf]; exact hgω')
      hh0 hγd hcD (by simp only [hJ]; exact hC1) hΓ (by simp only [hJ]; exact hW) Θ Dd
      (P1ScoreFamily.fieldO (Pe) Nn x hx Dd) (P1ScoreFamily.trG (Pe) Nn x hx) (P1ScoreFamily.klG (Pe) Nn x hx)
      (P1ScoreFamily.klM' (Pe) Nn x hx)
  have hconv : ∀ a b, Tendsto (fun n => Δh n a * (Pe).Iθ Nn x hx n a b * Δh n b) atTop (𝓝 (Γ a b)) := by
    intro a b; simpa only [hJ] using hci.1 a b
  -- `thm:grid`(a)
  have hgridA : ∀ a b, Tendsto (fun n => Δh n a * ((Pe).Iθ Nn x hx n a b - P.whJL cD h n a b) * Δh n b) atTop
      (𝓝 0) := by
    intro a b
    have := (hconv a b).sub (hW a b)
    rw [sub_self] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Δh]; ring
  have hdiag : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    exact (P1ScoreFamily.rpow_half_mul_self_mul (hJpos n a)).symm
  obtain ⟨hratio, hconv'⟩ := rescale_diag hΔpos hconv hdiag
  have hΔnI : ∀ a b, Tendsto (fun n => (Pe).Δn Nn x hx n a * (Pe).Iθ Nn x hx n a b * (Pe).Δn Nn x hx n b) atTop
      (𝓝 (Γ a b)) := hconv'
  -- `ass:global` in the paper's form ⇒ the local form of `cor_verify_c_main1b_full`
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => by
    obtain ⟨ε, hε, hm'⟩ := P1ScoreLocal.retΘ_margin P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hm' θ hθ θ (by simpa using hε)
  have hℓ : ∀ θ ∈ Θ, ∀ ω, (Pe).ℓ θ (Pe).η0 ω = P.ℓ θ P.η0 ω := fun θ hθ ω =>
    Dr.ℓe_eq R hR (hΘW hθ) ⟨P.η0_mem, mem_ball_self hR⟩ ω
  have hev : ∀ᶠ n in atTop, ∀ a, 1 / 4 ≤ P.whJL cD h n a a * (Pe).Δn Nn x hx n a ^ 2 := by
    rw [eventually_all]; intro a
    filter_upwards [(hratio a).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with n hn
    have hΔ := hΔpos n a
    have h1 : Δh n a / 2 ≤ (Pe).Δn Nn x hx n a := by
      have := (lt_div_iff₀ hΔ).1 hn
      show Δh n a / 2 ≤ 1 / √((Pe).Iθ Nn x hx n a a)
      linarith
    have h2 : P.whJL cD h n a a * Δh n a ^ 2 = 1 := by
      simp only [Δh]; rw [P1ScoreFamily.rpow_half_sq' (hJpos n a), mul_inv_cancel₀ (hJpos n a).ne']
    have h3 : (Δh n a / 2) ^ 2 ≤ (Pe).Δn Nn x hx n a ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hJa := hJpos n a
    nlinarith [mul_le_mul_of_nonneg_left h3 hJa.le]
  obtain ⟨c, C, hc, hgl⟩ := hglob
  have hglob' : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : P3Vec q,
      WithLp.ofLp v ∈ (Pe).locSet ((Pe).Δn Nn x hx) Θ n →
      c * ‖v‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E), (Pe).rGrid ((Pe).Δn Nn x hx) h n v ω ^ 2 := by
    refine ⟨c / 4, C, by positivity, ?_⟩
    filter_upwards [hgl, hev] with n hn hevn v hv
    set θ := p3Loc (Pe).θ0 ((Pe).Δn Nn x hx n) (WithLp.ofLp v) with hθdef
    have hθ : θ ∈ Θ := hv
    have hr : ∀ ω, (Pe).rGrid ((Pe).Δn Nn x hx) h n v ω =
        foldE (h n) (P.fθL θ) ω / foldE (h n) P.f0L ω - 1 := by
      intro ω
      unfold P1ScoreFamily.rGrid
      rw [hf]
      congr 3
      funext w
      unfold P1ScoreFamily.fLoc fθL
      rw [hℓ θ hθ]
    have hint' : ∫ ω in (Ch (h n) : Set E), (Pe).rGrid ((Pe).Δn Nn x hx) h n v ω ^ 2 =
        ∫ ω in (Ch (h n) : Set E), (foldE (h n) (P.fθL θ) ω / foldE (h n) P.f0L ω - 1) ^ 2 := by
      congr 1; funext ω; rw [hr ω]
    rw [hint']
    refine le_trans ?_ (hn θ hθ)
    have hθa : ∀ a, θ a - P.θ0 a = (Pe).Δn Nn x hx n a * WithLp.ofLp v a := by
      intro a
      have e : (Pe).θ0 a = P.θ0 a := rfl
      simp only [hθdef, p3Loc, Pi.add_apply, e]; ring
    have hnv : ‖v‖ ^ 2 = ∑ a, WithLp.ofLp v a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hsum : ∑ a, WithLp.ofLp v a ^ 2 / 4 ≤ ∑ a, P.whJL cD h n a a * (θ a - P.θ0 a) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hθa a]
      have := hevn a
      have hv2 := sq_nonneg (WithLp.ofLp v a)
      nlinarith [mul_le_mul_of_nonneg_right this hv2]
    rw [hnv]
    have : c / 4 * ∑ a, WithLp.ofLp v a ^ 2 = c * ∑ a, WithLp.ofLp v a ^ 2 / 4 := by
      rw [← Finset.sum_div]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hsum hc.le
    linarith
  have hfull := P.cor_verify_c_main1b_full (hR := hR) (hΘc := hΘc) (hΘcv := hΘcv) (hΘU := hΘU) (hΘ := hΘ) hd hDm
    hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hN1 hNt hC2 hAω hfω hfω' hgω hgω' hh0 hγd hcD hC1 hΓ hW
    (fun η hη => ⟨hH hη, hHR hη⟩) hHc hHv hη₀ hint Lω hAL hLd hLb hL0 hLdiff hglob' hH hHR hηs
  obtain ⟨hinfo, hid, -⟩ := hfull
  have hxD : ∀ n j, x n j ∈ Dd := fun n j => by
    rw [hxm n]; exact (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hmain := genmle_paper_F5 P hR (K := Nn) (x := x) hx (Dset := Dd) hΘc hΘcv hΘU hΘ hC2 hDd hxD hN1 hNt hγd
    hinfo hid hH hHR hηs
  exact ⟨hgridA, hconv, hΔnI, hinfo, hid, hmain.1, hmain.2⟩

end Main

end P1ScoreLocal'

end MLEJets.Bridge
