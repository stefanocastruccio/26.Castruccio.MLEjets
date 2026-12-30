import MLEJets.Bridge.CorKlIntPaper_57b
import MLEJets.KLIdent

/-!
# `prop:kl-ID` (supp/tool_kl.tex) on `H = L²(ν) ⊕ ℂ^β` and for the paper's designs

* `kl_ID_a_57b`, `kl_ID_b_57b`: (a), (b) for a sequence of spaces `V_n ⊂ L²(ν_n) ⊕ ℂ^{β_n}`, `dim V_n = n` (`ν_n` arbitrary: also
  grids, `dω` on `C_h`), `μ_n = specMeas_57b (V_n)`; `trunc_ind_57b`, `trunc_const_57b`: the two instances in (b);
* **`prop_kl_ID_paper_57b`**: (a) with the divergences, (b), (c) for `P_p = N(0, Σ[f_p]+σ_ε²(p)I)`, `n` locations.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.TV57b

open MeasureTheory Set Filter Topology GaussianLean.Taper GaussianLean GaussianLean.R1 ProbabilityTheory
open MLEJets.TrSigmaR55e (muT_55e)
open scoped InnerProductSpace ComplexConjugate ENNReal

section General

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ν : ∀ n, Measure (Ω n)} {β : ℕ → Type*} [∀ n, Fintype (β n)]
  (V : ∀ n, Submodule ℂ (HS_57b (ν n) (β n))) [∀ n, FiniteDimensional ℂ (V n)] {Par : Type*}

/-- **(ID1)-(ID2)** for symbols `r_p`: for large `n` and `p ∈ P_n`, `Q ≥ 0`, `B ≥ 0`, `B ≥ c₁Q - C₁`,
`tr(E²) ≥ κ{B - ½c₁Q - C₁} - C₂N'r_n²` for some `κ ≥ κ₀`; `N' = o(n)`; and either `r_n = 0` (no noise), or `μ(Ω) = o(n)`,
`∫r_p²dμ ≤ C₃(Q+1)`. -/
structure IDHyp_57b (P : ℕ → Set Par) (r : ∀ n, Par → Ω n → ℝ) (rn Q B : ℕ → Par → ℝ) (N' : ℕ → ℝ) (κ₀ c₁ C₁ C₂ C₃ : ℝ) :
    Prop where
  κ₀_pos : 0 < κ₀
  c₁_pos : 0 < c₁
  C₂_nonneg : 0 ≤ C₂
  Q_nonneg : ∀ᶠ n in atTop, ∀ p ∈ P n, 0 ≤ Q n p
  B_nonneg : ∀ᶠ n in atTop, ∀ p ∈ P n, 0 ≤ B n p
  N'_nonneg : ∀ᶠ n in atTop, 0 ≤ N' n
  N'_o : Tendsto (fun n : ℕ => N' n / n) atTop (𝓝 0)
  id1 : ∀ᶠ n in atTop, ∀ p ∈ P n, c₁ * Q n p - C₁ ≤ B n p ∧ ∃ κ, κ₀ ≤ κ ∧
    κ * (B n p - 1 / 2 * c₁ * Q n p - C₁) - C₂ * N' n * rn n p ^ 2 ≤ trSq_57b (symOp_57b (V n) (r n p) (rn n p))
  id2 : (∀ᶠ n in atTop, ∀ p ∈ P n, rn n p = 0) ∨
    (Tendsto (fun n : ℕ => (specMeas_57b (V n)).real univ / n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ p ∈ P n, ∫ ω, r n p ω ^ 2 ∂(specMeas_57b (V n)) ≤ C₃ * (Q n p + 1))

variable {V}

/-- **`prop:kl-ID`(a)**, the bound on `tr(E_p²)`. -/
theorem kl_ID_a_57b (hdim : ∀ᶠ n : ℕ in atTop, Module.finrank ℂ (V n) = n) {P : ℕ → Set Par} {r : ∀ n, Par → Ω n → ℝ}
    {rn Q B : ℕ → Par → ℝ} {N' : ℕ → ℝ} {κ₀ c₁ C₁ C₂ C₃ : ℝ} (hA : ∀ᶠ n in atTop, ∀ p ∈ P n, Adm_57b (V n) (r n p))
    (h : IDHyp_57b V P r rn Q B N' κ₀ c₁ C₁ C₂ C₃) :
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ p ∈ P n,
      c * Q n p + c * n * rn n p ^ 2 - C ≤ trSq_57b (symOp_57b (V n) (r n p) (rn n p)) := by
  have hκ₀ := h.κ₀_pos
  have hc₁ := h.c₁_pos
  rcases h.id2 with h0 | ⟨hN, hI⟩
  · -- without noise
    refine ⟨κ₀ * c₁ / 2, by positivity, max (2 * κ₀ * C₁) C₂, ?_⟩
    filter_upwards [h0, h.id1, hA, h.N'_nonneg] with n h0 h1 hA hN' p hp
    obtain ⟨hB, κ, hκ, hT⟩ := h1 p hp
    have h2 := kl_ID_a_core hκ₀ hκ h.C₂_nonneg hN' (trSq_nonneg_57b (symm_symOp_57b (hA p hp) (rn n p))) hB
      (by rw [show c₁ * Q n p / 2 = 1 / 2 * c₁ * Q n p by ring]; exact hT)
    rw [h0 p hp] at h2 ⊢
    refine le_trans (le_of_eq ?_) h2
    ring
  · -- with noise
    choose! κ hκ using fun (n : ℕ) (p : Par) (hx : ∃ κ, κ₀ ≤ κ ∧ κ * (B n p - 1 / 2 * c₁ * Q n p - C₁) - C₂ * N' n * rn n p ^ 2 ≤
      trSq_57b (symOp_57b (V n) (r n p) (rn n p))) => hx
    set nobs : ℕ → ℝ := fun n => max (n : ℝ) 1
    have hnn : ∀ᶠ n : ℕ in atTop, nobs n = n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact max_eq_left (by exact_mod_cast hn)
    have hC3 : 0 < max C₃ 1 := lt_max_of_lt_right one_pos
    obtain ⟨c, hc, C, hf⟩ := kl_ID_a (P := P) (T := fun n p => trSq_57b (symOp_57b (V n) (r n p) (rn n p))) (Q := Q) (B := B)
      (κ := κ) (rn := rn) (I := fun n p => ∫ ω, r n p ω ^ 2 ∂(specMeas_57b (V n))) (nobs := nobs)
      (N := fun n => (specMeas_57b (V n)).real univ) (N' := fun n => max (N' n) 0) (κ₀ := κ₀) (c₁ := c₁) (C₁ := C₁) (C₂ := C₂)
      (C₃ := max C₃ 1) hκ₀ hc₁ h.C₂_nonneg hC3 (fun n => lt_max_of_lt_right one_pos) (fun n => le_max_right _ _)
      (hN.congr' (hnn.mono fun n hn => by simp only [hn]))
      (h.N'_o.congr' ((hnn.and h.N'_nonneg).mono fun n hn => by simp only [hn.1, max_eq_left hn.2])) (by
        filter_upwards [h.id1, hA, h.N'_nonneg, h.Q_nonneg, hI, hnn, hdim] with n h1 hA hN' hQ hI hnn hdim p hp
        obtain ⟨hB, hex⟩ := h1 p hp
        obtain ⟨k1, k2⟩ := hκ n p hex
        have hA' := hA p hp
        refine ⟨trSq_nonneg_57b (symm_symOp_57b hA' (rn n p)), hQ p hp, k1, hB, ?_, integral_nonneg fun ω => sq_nonneg _, ?_,
          fun δ hδ hδ1 => ?_⟩
        · rw [max_eq_left hN', show c₁ * Q n p / 2 = 1 / 2 * c₁ * Q n p by ring]; exact k2
        · exact (hI p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hQ p hp]))
        · have := kl_c_57b hA' (rn n p) hδ hδ1
          rwa [hdim, ← hnn] at this)
    refine ⟨c, hc, C, ?_⟩
    filter_upwards [hf, hnn] with n h1 h2 p hp
    have := h1 p hp
    rwa [h2] at this

/-- **`prop:kl-ID`(b)** (Truncation): if `∫(r_p-r_p^≤)²dμ ≤ C₀` on `P_n` and (ID1)-(ID2) hold for `r_p^≤`, the bound of (a) holds for
`r_p`. -/
theorem kl_ID_b_57b (hdim : ∀ᶠ n : ℕ in atTop, Module.finrank ℂ (V n) = n) {P : ℕ → Set Par} {r rl : ∀ n, Par → Ω n → ℝ}
    {rn Q B : ℕ → Par → ℝ} {N' : ℕ → ℝ} {κ₀ c₁ C₁ C₂ C₃ C₀ : ℝ} (hA : ∀ᶠ n in atTop, ∀ p ∈ P n, Adm_57b (V n) (r n p))
    (hAl : ∀ᶠ n in atTop, ∀ p ∈ P n, Adm_57b (V n) (rl n p))
    (hC₀ : ∀ᶠ n in atTop, ∀ p ∈ P n, ∫ ω, (r n p ω - rl n p ω) ^ 2 ∂(specMeas_57b (V n)) ≤ C₀)
    (h : IDHyp_57b V P rl rn Q B N' κ₀ c₁ C₁ C₂ C₃) :
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ p ∈ P n,
      c * Q n p + c * n * rn n p ^ 2 - C ≤ trSq_57b (symOp_57b (V n) (r n p) (rn n p)) := by
  obtain ⟨c, hc, C, h1⟩ := kl_ID_a_57b hdim hAl h
  refine ⟨c / 2, by positivity, C / 2 + C₀, ?_⟩
  filter_upwards [h1, hA, hAl, hC₀] with n h1 hA hAl hC₀ p hp
  have hd := (hA p hp).sub (hAl p hp)
  have e : symOp_57b (V n) (r n p) (rn n p) =
      symOp_57b (V n) (rl n p) (rn n p) + symOp_57b (V n) (fun ω => r n p ω - rl n p ω) 0 := by
    rw [← symOp_add_57b (hAl p hp) hd, add_zero]
    congr 1
    funext ω; ring
  rw [e]
  have h2 := trSq_add_ge_57b (symm_symOp_57b (hAl p hp) (rn n p)) (symm_symOp_57b hd 0)
  have h3 := trSq_le_int_57b hd
  have h4 := h1 p hp
  have h5 := hC₀ p hp
  linarith

end General

section Trunc

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {β : Type*} [Fintype β] {V : Submodule ℂ (HS_57b ν β)}
  [FiniteDimensional ℂ V]

/-- `r^≤ = c + (r-c)1_S`, `S` measurable (`c = 0`: `r1_S`), is admissible, and `∫(r-r^≤)²dμ = ∫_{Sᶜ}(r-c)²dμ`. -/
theorem trunc_57b {r : Ω → ℝ} (hr : Adm_57b V r) (c : ℝ) {S : Set Ω} (hS : MeasurableSet S) :
    Adm_57b V (fun ω => c + S.indicator (fun ω => r ω - c) ω) ∧
      ∫ ω, (r ω - (c + S.indicator (fun ω => r ω - c) ω)) ^ 2 ∂(specMeas_57b V) = ∫ ω in Sᶜ, (r ω - c) ^ 2 ∂(specMeas_57b V) := by
  constructor
  · refine (adm_const_57b c).add fun w hw => ?_
    refine (((hr.sub (adm_const_57b c)) w hw).indicator hS.nullMeasurableSet).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ S <;> simp [mulF_57b, h]
  · rw [← integral_indicator hS.compl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ S <;> simp [h]

end Trunc

variable {d : ℕ}

/-- **`prop:kl-ID`(c) for a general `V`** (one `n`, one `p`). -/
theorem kl_ID_c_57b {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {L : ℝ} (hL : 0 < L) {Cf Mf : ℝ} (hCf : 0 < Cf) (Cs : ℝ) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f₀ Cf Mf →
      ∀ {β : Type} [Fintype β] (V : Submodule ℂ (HS_57b (nuF_57b f₀) β)) [FiniteDimensional ℂ V] (ρ Kb R : ℝ),
      0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      let kp : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℝ (Fin d) := fun k => lcPt d (2 * Real.pi / L) k
      let ϖ : ℝ := (2 * Real.pi / L) ^ d
      let τ : ℝ := tauR (angFT (cplx χ)) (2 * Mf + 2 * d) R
      ∀ (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ) (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Lp ℂ 2 (nuF_57b f₀))
        (w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℂ β) (εW : ℝ), TestVec_57b V r u w εW →
      ∀ (cp rn ε' : ℝ) (gp m o : EuclideanSpace ℝ (Fin d) → ℝ), Measurable gp → Measurable m → Measurable o →
      Integrable (fun ω => (cp + gp ω) ^ 2 * f₀ ω) → Adm_57b V (fun ω => cp + gp ω) →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) gp m o Cs →
      (∀ k, dK_57b gp (gp (kp k)) (u k) (qL_57b f₀ χ (kp k)) ≤ ε' * m (kp k)) →
      let κU := kappaU εW ‖syn_57b u - syn_57b (fun k => qL_57b f₀ χ (kp k))‖ ‖gramOp_57b fun k => qL_57b f₀ χ (kp k)‖
      ∀ κ₀ c₁ C₁ CW Q : ℝ, 2 * κ₀ ≤ κU * ϖ⁻¹ → εW ≤ CW →
        ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb cp m o + 8 * (1 + CW ^ 2) ^ 2 * EdiagC d Cb R τ ε' ρ Kb m o ≤
          1 / 2 * c₁ * Q + C₁ →
        κ₀ ≤ 1 / 2 * (κU * ϖ⁻¹) ∧
        1 / 2 * (κU * ϖ⁻¹) * ((∫ ω in closedAnnulus ρ Kb, (cp + gp ω) ^ 2) - 1 / 2 * c₁ * Q - C₁) -
          4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 / ϖ * (ϖ * Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb)) * rn ^ 2 ≤
        trSq_57b (symOp_57b V (fun ω => cp + gp ω) rn) := by
  obtain ⟨Cb, Cc, hCb, hCc, H⟩ := kl_int_57b (d := d) (Mf := Mf) hχ hne hL hCf Cs
  refine ⟨Cb, Cc, hCb, hCc, ?_⟩
  intro f₀ hf β _ V _ ρ Kb R hR hRρ hrρ hρ1 kp ϖ τ r u w εW h cp rn ε' gp m o hgm hmm hom hg2 hA henv hdk κU κ₀ c₁ C₁ CW Q
    hκ hCW hE
  refine ⟨by linarith, ?_⟩
  obtain ⟨hEd, hκ1, hH⟩ := H f₀ hf V ρ Kb R hR hRρ hrρ hρ1 r u w εW h cp rn ε' gp m o hgm hmm hom hg2 hA henv hdk
  refine le_trans ?_ (hH (1 / 2) (by norm_num) (by norm_num))
  have hϖ : 0 < ϖ := by positivity
  have hκ0 : 0 ≤ κU := by show 0 ≤ kappaU _ _ _; unfold kappaU; positivity
  have hεW := h.εW_nonneg
  set Ed := EdiagC d Cb R τ ε' ρ Kb m o
  set El := ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb cp m o
  set I := ∫ ω in closedAnnulus ρ Kb, (cp + gp ω) ^ 2
  set N : ℝ := (Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set M := (1 + εW ^ 2) ^ 2
  have hM : 0 < M := by positivity
  have hsq : εW ^ 2 ≤ CW ^ 2 := pow_le_pow_left₀ hεW hCW 2
  have hMC : M ≤ (1 + CW ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 : εW ^ 4 ≤ CW ^ 4 := pow_le_pow_left₀ hεW hCW 4
  have e : M * κU * ϖ⁻¹ * ((1 - 1 / 2) / M * (I - El) - 2 / (1 / 2) * Ed - 2 / (1 / 2) * εW ^ 4 * (ϖ * N) * rn ^ 2) =
      1 / 2 * (κU * ϖ⁻¹) * (I - El - 8 * M * Ed) - 4 * M * εW ^ 4 * (κU * N) * rn ^ 2 := by
    field_simp; ring
  rw [e]
  have h1 : 1 / 2 * (κU * ϖ⁻¹) * (I - 1 / 2 * c₁ * Q - C₁) ≤ 1 / 2 * (κU * ϖ⁻¹) * (I - El - 8 * M * Ed) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right hMC hEd
    linarith
  have h2 : κU * N ≤ N := by
    rcases hκ1 with h5 | h5
    · exact mul_le_of_le_one_left hN h5
    · have : N = 0 := by simp only [N]; exact_mod_cast h5
      rw [this, mul_zero]
  have h3 : 4 * M * εW ^ 4 * (κU * N) * rn ^ 2 ≤ 4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 / ϖ * (ϖ * N) * rn ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [show 4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 / ϖ * (ϖ * N) = 4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 * N by field_simp]
    have h6 : M * εW ^ 4 ≤ (1 + CW ^ 2) ^ 2 * CW ^ 4 := mul_le_mul hMC h4 (by positivity) (by positivity)
    have h7 : 0 ≤ κU * N := mul_nonneg hκ0 hN
    calc 4 * M * εW ^ 4 * (κU * N) = 4 * (M * εW ^ 4) * (κU * N) := by ring
      _ ≤ 4 * ((1 + CW ^ 2) ^ 2 * CW ^ 4) * N := mul_le_mul (by linarith) h2 h7 (by positivity)
      _ = _ := by ring
  linarith

/-- The data of `prop:kl-ID` for the paper's designs: `n` locations `t n`, `σ_ε = s n` (`s n = 0`: no noise, distinct locations), true
density `f₀ n` (it may depend on `n`), parameter values `p ∈ P n` with density `f_p` and noise s.d. `σ_ε(p) = sp n p`,
`∫f_p²/f₀ < ∞`. -/
structure IDSetup_57b (d : ℕ) (Par : Type*) where
  t : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin d)
  s : ℕ → ℝ
  f₀ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  fp : ℕ → Par → EuclideanSpace ℝ (Fin d) → ℝ
  sp : ℕ → Par → ℝ
  P : ℕ → Set Par
  int : ∀ n, Integrable (f₀ n)
  pos : ∀ n ω, 0 < f₀ n ω
  even : ∀ n ω, f₀ n (-ω) = f₀ n ω
  meas : ∀ n, Measurable (f₀ n)
  dens : ∀ n, ∀ p ∈ P n, DensP_57b (f₀ n) (fp n p)
  noise : ∀ n p, s n = 0 → sp n p = 0
  loc : ∀ n, s n ≠ 0 ∨ Function.Injective (t n)

namespace IDSetup_57b

variable {Par : Type*} (X : IDSetup_57b d Par)

/-- `V`. -/
abbrev V (n : ℕ) : Submodule ℂ (HS_57b (nuF_57b (X.f₀ n)) (Fin n)) := VD_57b (X.f₀ n) (X.s n) (X.t n)
/-- `r_p`. -/
def r (n : ℕ) (p : Par) : EuclideanSpace ℝ (Fin d) → ℝ := rP_57b (X.f₀ n) (X.fp n p)
/-- `r_n` (`0` without noise). -/
def rn (n : ℕ) (p : Par) : ℝ := rN_57b (X.s n) (X.sp n p)
/-- `tr(E_p²)`. -/
def T (n : ℕ) (p : Par) : ℝ := trSq_57b (symOp_57b (X.V n) (X.r n p) (X.rn n p))

/-- (ID1)-(ID2) for real even symbols `r_p` (in (a): `X.r`; in (b): `r_p^≤`), with `μ = μ_T`: `B_n ≥ 0`, `N'_n = o(n)`, for large `n`
and `p ∈ P_n`: `B_n(p) ≥ c₁Q_n(p) - C₁`, `tr((Π(r_p⊕r_n)Π)²) ≥ κ{B_n(p) - ½c₁Q_n(p) - C₁} - C₂N'_nr_n²`, `κ ≥ κ₀`; without noise nothing
more; with noise `μ(ℝ^d) = o(n)`, `∫r_p²dμ ≤ C₃(Q_n(p)+1)`. -/
structure ID (r : ∀ _ : ℕ, Par → EuclideanSpace ℝ (Fin d) → ℝ) (Q B : ℕ → Par → ℝ) (N' : ℕ → ℝ) (κ₀ c₁ C₁ C₂ C₃ : ℝ) :
    Prop where
  κ₀_pos : 0 < κ₀
  c₁_pos : 0 < c₁
  C₂_nonneg : 0 ≤ C₂
  Q_nonneg : ∀ᶠ n in atTop, ∀ p ∈ X.P n, 0 ≤ Q n p
  B_nonneg : ∀ᶠ n in atTop, ∀ p ∈ X.P n, 0 ≤ B n p
  N'_nonneg : ∀ᶠ n in atTop, 0 ≤ N' n
  N'_o : Tendsto (fun n : ℕ => N' n / n) atTop (𝓝 0)
  id1 : ∀ᶠ n in atTop, ∀ p ∈ X.P n, c₁ * Q n p - C₁ ≤ B n p ∧ ∃ κ, κ₀ ≤ κ ∧
    κ * (B n p - 1 / 2 * c₁ * Q n p - C₁) - C₂ * N' n * X.rn n p ^ 2 ≤ trSq_57b (symOp_57b (X.V n) (r n p) (X.rn n p))
  id2 : (∀ᶠ n in atTop, X.s n = 0) ∨
    (Tendsto (fun n : ℕ => (muT_55e (X.f₀ n) (X.s n) (X.t n)).real univ / n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ p ∈ X.P n, ∫ ω, r n p ω ^ 2 ∂(muT_55e (X.f₀ n) (X.s n) (X.t n)) ≤ C₃ * (Q n p + 1))

/-- `KL(P_p ‖ P₀)`. -/
def KL₁ (n : ℕ) (p : Par) : ℝ := (InformationTheory.klDiv (multivariateGaussian 0 (Sig_57b (X.fp n p) (X.sp n p) (X.t n)))
  (multivariateGaussian 0 (Sig_57b (X.f₀ n) (X.s n) (X.t n)))).toReal
/-- `KL(P₀ ‖ P_p)`. -/
def KL₂ (n : ℕ) (p : Par) : ℝ := (InformationTheory.klDiv (multivariateGaussian 0 (Sig_57b (X.f₀ n) (X.s n) (X.t n)))
  (multivariateGaussian 0 (Sig_57b (X.fp n p) (X.sp n p) (X.t n)))).toReal

lemma mu (n : ℕ) : specMeas_57b (X.V n) = muT_55e (X.f₀ n) (X.s n) (X.t n) :=
  specMeas_design_57b (X.int n) (X.pos n) (X.even n) (X.meas n) (X.loc n)

lemma dim (n : ℕ) : Module.finrank ℂ (X.V n) = n :=
  (trSq_design_57b (X.int n) (X.pos n) (X.even n) (X.meas n) (X.loc n) (g := fun _ => 0) measurable_const (fun _ => rfl)
    (by simp) 0).1

lemma adm (n : ℕ) {p : Par} (hp : p ∈ X.P n) : Adm_57b (X.V n) (X.r n p) := by
  obtain ⟨h1, -, h2⟩ := (X.dens n p hp).rP_facts (X.int n) (X.pos n) (X.even n) (X.meas n)
  exact adm_design_57b (X.int n) (X.pos n) (X.meas n) h1 h2

lemma ID.toHyp {X : IDSetup_57b d Par} {r : ∀ _ : ℕ, Par → EuclideanSpace ℝ (Fin d) → ℝ} {Q B : ℕ → Par → ℝ} {N' : ℕ → ℝ}
    {κ₀ c₁ C₁ C₂ C₃ : ℝ} (h : X.ID r Q B N' κ₀ c₁ C₁ C₂ C₃) :
    IDHyp_57b (fun n => X.V n) X.P r X.rn Q B N' κ₀ c₁ C₁ C₂ C₃ where
  κ₀_pos := h.κ₀_pos
  c₁_pos := h.c₁_pos
  C₂_nonneg := h.C₂_nonneg
  Q_nonneg := h.Q_nonneg
  B_nonneg := h.B_nonneg
  N'_nonneg := h.N'_nonneg
  N'_o := h.N'_o
  id1 := h.id1
  id2 := by
    rcases h.id2 with h0 | h1
    · exact Or.inl (h0.mono fun n hn p _ => by unfold rn rN_57b; rw [ite_eq_left hn])
    · refine Or.inr ?_
      simp only [X.mu]; exact h1

end IDSetup_57b

/-- **`prop:kl-ID`** (supp/tool_kl.tex).
(a) (ID1)-(ID2) ⇒ `tr(E_p²) ≥ cQ_n(p) + cnr_n² - C` for large `n`, `p ∈ P_n`; if the spectrum of `I+E_p` on `V` lies in `[c₀,C₀]`,
both divergences are at least `c'{Q_n(p)+nr_n²} - C'`.
(b) real even `r_p^≤` with `∫(r_p-r_p^≤)²dμ ≤ C₀` on `P_n` and (ID1)-(ID2) for `r_p^≤` ⇒ the same bound for `tr(E_p²)`; and the two
instances `r_p1_{|ω|≤A_n}`, `c_p+g_p1_{|ω|≤A_n}` satisfy `∫(r_p-r_p^≤)²dμ = ∫_{|ω|>A_n}(r_p-c_p)²dμ` (`c_p = 0` for the first).
(c) with `B_n(p) = ∫_{ρ≤|ω|≤K}r_p²` and the tapered test vectors of `cor:kl-int`: the inequality of (ID1) with `κ = ½κ_Uϖ⁻¹ ≥ κ₀`,
`N' = ϖ#𝒦`, `C₂ = 4(1+C_W²)²C_W⁴/ϖ`; `C_b, C_c` (in `E_diag`, `E_lat`) before `n`, the design and `p`. -/
theorem prop_kl_ID_paper_57b :
    -- (a), (b)
    (∀ {d : ℕ} {Par : Type} (X : IDSetup_57b d Par) (Q B : ℕ → Par → ℝ) (N' : ℕ → ℝ) (κ₀ c₁ C₁ C₂ C₃ : ℝ),
      (X.ID X.r Q B N' κ₀ c₁ C₁ C₂ C₃ →
        (∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ p ∈ X.P n, c * Q n p + c * n * X.rn n p ^ 2 - C ≤ X.T n p) ∧
        ∀ c₀ C₀ : ℝ, 0 < c₀ →
          (∀ᶠ n in atTop, ∀ p ∈ X.P n, SpecV_57b (symOp_57b (X.V n) (X.r n p) (X.rn n p)) c₀ C₀) →
          ∃ c' > (0 : ℝ), ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop, ∀ p ∈ X.P n,
            c' * (Q n p + n * X.rn n p ^ 2) - C' ≤ X.KL₁ n p ∧ c' * (Q n p + n * X.rn n p ^ 2) - C' ≤ X.KL₂ n p) ∧
      (∀ (rl : ∀ _ : ℕ, Par → EuclideanSpace ℝ (Fin d) → ℝ) (C₀ : ℝ),
        (∀ n, ∀ p ∈ X.P n, Measurable (rl n p) ∧ (∀ ω, rl n p (-ω) = rl n p ω) ∧ Integrable fun ω => rl n p ω ^ 2 * X.f₀ n ω) →
        (∀ᶠ n in atTop, ∀ p ∈ X.P n, ∫ ω, (X.r n p ω - rl n p ω) ^ 2 ∂(muT_55e (X.f₀ n) (X.s n) (X.t n)) ≤ C₀) →
        X.ID rl Q B N' κ₀ c₁ C₁ C₂ C₃ →
        ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ p ∈ X.P n, c * Q n p + c * n * X.rn n p ^ 2 - C ≤ X.T n p)) ∧
    -- the instances in (b)
    (∀ {d : ℕ} {Par : Type} (X : IDSetup_57b d Par) (n : ℕ), ∀ p ∈ X.P n, ∀ cp A : ℝ,
      let rl : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => cp + {ω | ‖ω‖ ≤ A}.indicator (fun ω => X.r n p ω - cp) ω
      (Measurable rl ∧ (∀ ω, rl (-ω) = rl ω) ∧ Integrable fun ω => rl ω ^ 2 * X.f₀ n ω) ∧
        ∫ ω, (X.r n p ω - rl ω) ^ 2 ∂(muT_55e (X.f₀ n) (X.s n) (X.t n)) =
          ∫ ω in {ω | A < ‖ω‖}, (X.r n p ω - cp) ^ 2 ∂(muT_55e (X.f₀ n) (X.s n) (X.t n))) ∧
    -- (c)
    ∀ {d : ℕ} {χ : EuclideanSpace ℝ (Fin d) → ℝ}, IsTaper χ → (∃ x, χ x ≠ 0) → ∀ {L : ℝ}, 0 < L → ∀ {Cf Mf : ℝ}, 0 < Cf →
      ∀ Cs : ℝ, ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧
      ∀ {Par : Type} (X : IDSetup_57b d Par) (n : ℕ), DensityRatio (X.f₀ n) Cf Mf → ∀ p ∈ X.P n, ∀ ρ Kb R : ℝ,
      0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      let kp : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℝ (Fin d) := fun k => lcPt d (2 * Real.pi / L) k
      let ϖ : ℝ := (2 * Real.pi / L) ^ d
      let τ : ℝ := tauR (angFT (cplx χ)) (2 * Mf + 2 * d) R
      ∀ (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ) (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Lp ℂ 2 (nuF_57b (X.f₀ n)))
        (w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℂ (Fin n)) (εW : ℝ), TestVec_57b (X.V n) r u w εW →
      ∀ (cp ε' : ℝ) (gp m o : EuclideanSpace ℝ (Fin d) → ℝ), (∀ ω, X.r n p ω = cp + gp ω) → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) gp m o Cs →
      (∀ k, dK_57b gp (gp (kp k)) (u k) (qL_57b (X.f₀ n) χ (kp k)) ≤ ε' * m (kp k)) →
      let κU := kappaU εW ‖syn_57b u - syn_57b (fun k => qL_57b (X.f₀ n) χ (kp k))‖
        ‖gramOp_57b fun k => qL_57b (X.f₀ n) χ (kp k)‖
      ∀ κ₀ c₁ C₁ CW Q : ℝ, 2 * κ₀ ≤ κU * ϖ⁻¹ → εW ≤ CW →
        ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb cp m o + 8 * (1 + CW ^ 2) ^ 2 * EdiagC d Cb R τ ε' ρ Kb m o ≤
          1 / 2 * c₁ * Q + C₁ →
        κ₀ ≤ 1 / 2 * (κU * ϖ⁻¹) ∧
        1 / 2 * (κU * ϖ⁻¹) * ((∫ ω in closedAnnulus ρ Kb, X.r n p ω ^ 2) - 1 / 2 * c₁ * Q - C₁) -
          4 * (1 + CW ^ 2) ^ 2 * CW ^ 4 / ϖ * (ϖ * Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb)) * X.rn n p ^ 2 ≤
        X.T n p := by
  refine ⟨fun {d Par} X Q B N' κ₀ c₁ C₁ C₂ C₃ => ⟨fun h => ?_, fun rl C₀ hrl hC₀ h => ?_⟩, ?_, ?_⟩
  · have hA : ∀ᶠ n in atTop, ∀ p ∈ X.P n, Adm_57b (X.V n) (X.r n p) := Eventually.of_forall fun n p hp => X.adm n hp
    have ha := kl_ID_a_57b (Eventually.of_forall X.dim) hA h.toHyp
    refine ⟨ha, fun c₀ C₀ hc₀ hsp => ?_⟩
    obtain ⟨c, hc, C, ha⟩ := ha
    obtain ⟨l, _, hl, -, hkl⟩ := kl_two_sided_57b (C₀ := C₀) hc₀
    refine ⟨l * c, by positivity, l * C, ?_⟩
    filter_upwards [ha, hsp] with n ha hsp p hp
    obtain ⟨k1, -, k3, -⟩ := hkl (X.int n) (X.pos n) (X.even n) (X.meas n) (X.dens n p hp) (X.noise n p) (X.loc n) (hsp p hp)
    have h1 := mul_le_mul_of_nonneg_left (ha p hp) hl.le
    have e : l * c * (Q n p + n * X.rn n p ^ 2) - l * C = l * (c * Q n p + c * n * X.rn n p ^ 2 - C) := by ring
    rw [e]
    exact ⟨h1.trans k1, h1.trans k3⟩
  · refine kl_ID_b_57b (rl := rl) (C₀ := C₀) (Eventually.of_forall X.dim) (Eventually.of_forall fun n p hp => X.adm n hp)
      (Eventually.of_forall fun n p hp => ?_) (hC₀.mono fun n hn p hp => ?_) h.toHyp
    · obtain ⟨h1, -, h2⟩ := hrl n p hp
      exact adm_design_57b (X.int n) (X.pos n) (X.meas n) h1 h2
    · rw [X.mu]; exact hn p hp
  · intro d Par X n p hp cp A rl
    obtain ⟨h1, h2, h3⟩ := (X.dens n p hp).rP_facts (X.int n) (X.pos n) (X.even n) (X.meas n)
    have hS : MeasurableSet {ω : EuclideanSpace ℝ (Fin d) | ‖ω‖ ≤ A} := measurableSet_le measurable_norm measurable_const
    have hrm : Measurable rl := ((h1.sub_const cp).indicator hS).const_add cp
    refine ⟨⟨hrm, fun ω => ?_, ?_⟩, ?_⟩
    · have h4 : X.r n p (-ω) = X.r n p ω := h2 ω
      by_cases h : ‖ω‖ ≤ A <;> simp [rl, h, h4]
    · refine ((h3.const_mul 1).add ((X.int n).const_mul (cp ^ 2))).mono'
        ((hrm.pow_const 2).mul (X.meas n)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      have hf := X.pos n ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases h : ‖ω‖ ≤ A
      · have e : rl ω = X.r n p ω := by simp [rl, h]
        rw [e]
        have : 0 ≤ cp ^ 2 * X.f₀ n ω := by positivity
        simp only [IDSetup_57b.r, Pi.add_apply, one_mul]; linarith
      · have e : rl ω = cp := by simp [rl, h]
        rw [e]
        have : 0 ≤ rP_57b (X.f₀ n) (X.fp n p) ω ^ 2 * X.f₀ n ω := by positivity
        simp only [Pi.add_apply, one_mul]; linarith
    · have h4 := (trunc_57b (X.adm n hp) cp hS).2
      rw [X.mu] at h4
      rw [h4]
      congr 2
      ext ω; simp
  · intro d χ hχ hne L hL Cf Mf hCf Cs
    obtain ⟨Cb, Cc, hCb, hCc, H⟩ := kl_ID_c_57b (d := d) (Mf := Mf) hχ hne hL hCf Cs
    refine ⟨Cb, Cc, hCb, hCc, ?_⟩
    intro Par X n hf p hp ρ Kb R hR hRρ hrρ hρ1 kp ϖ τ r u w εW h cp ε' gp m o hcg hmm hom henv hdk κU κ₀ c₁ C₁ CW Q h1 h2 h3
    obtain ⟨hrm, -, hr2⟩ := (X.dens n p hp).rP_facts (X.int n) (X.pos n) (X.even n) (X.meas n)
    have er : X.r n p = fun ω => cp + gp ω := funext hcg
    have hA := X.adm n hp
    have hgm : Measurable gp := by
      have : gp = fun ω => X.r n p ω - cp := funext fun ω => by rw [hcg]; ring
      rw [this]; exact hrm.sub_const _
    have hr2' : Integrable fun ω => (cp + gp ω) ^ 2 * X.f₀ n ω := by
      simp only [← hcg]; exact hr2
    unfold IDSetup_57b.T
    rw [er] at hA ⊢
    exact H (X.f₀ n) hf (X.V n) ρ Kb R hR hRρ hrρ hρ1 r u w εW h cp (X.rn n p) ε' gp m o hgm hmm hom hr2' hA henv hdk
      κ₀ c₁ C₁ CW Q h1 h2 h3

end MLEJets.TV57b

#print axioms MLEJets.TV57b.prop_kl_ID_paper_57b
