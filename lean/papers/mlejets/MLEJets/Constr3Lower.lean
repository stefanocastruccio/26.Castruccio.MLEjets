import MLEJets.NlPbLower
import MLEJets.LowerTraceLink

/-!
# Construction 3 without noise: the lower bound `eq:pb-lower` with a fixed `κ`

Paper: `supp/part1.tex`, *Construction 3 on quasi-uniform designs* and the proof of `prop:quorders`
(*Lower bound*): `Lemma lem:tv-sum`(d) with `η = ½` and `κ_Uϖ⁻¹ ≥ c_χ{1 - Cϵ - o(1)}`.

In Construction 3 (`K = ε/h`) the closeness `ε_U ≤ Cϵ` does not tend to `0`, unlike Construction 2. Here
`ε_U ≤ 1` is enough: `κ_U(0, ε_U, γ₀+1)` is antitone in `ε_U` (`kappaU_anti`), so
`κ = κ_U(0, 1, γ₀+1)ϖ⁻¹ > 0` is a fixed constant (the paper's `c_χ{1 - Cϵ}` with `ϵ ≤ 1/4`, up to the value
of the constant).

* `Constr3HypC`: the Construction 3 data on a sub-design `T'`, complex test vectors `u_k ∈ ℂ^{T'}`,
  `𝒦 = (2π/L)ℤ^d ∩ {ρ ≤ |k| ≤ K}`, model vectors with the taper Gram matrix, closeness `ε_U`, and the
  Rayleigh clause `|⟨M_vu_k,u_k⟩ - s_v(k)| ≤ e_k(s_v) + ε'm(k)` **for every direction `v`** (`d_k ≤ ε'm(k)`,
  `lem:quclose`(c)). It is `Constr2HypC` without the restriction `v_J = 1`.
* **`constr3_pb_lower`**: from `Constr3HypC` with `ε_U ≤ 1` eventually and the power envelope system of `s_v`,
  for all `R ≥ 0`, `η ∈ (0,1]`, eventually in `n` and for every `v`:
  `κ{(1-η)(∫_{ρ≤|ω|≤K}s_v² - E_lat) - η⁻¹E_diag} ≤ 2vᵀIₙv`, with `Iₙ` the information on the full design.
  - Proof: `lem_tv_sum_d_paper_unif_pair` on the realification (as in `subHSLowerHyp_of_constr2C`), with the
    Gram bound `hGt_pair_of_gram_op_asymp` at `η' = 1`, the fixed `κ` of `kappaU_anti`, then
    `vᵀI_{T'}v = ½‖Π'S_vΠ'‖²_HS` (`quad_info_eq_hs`) and `I_{T'} ⪯ Iₙ` (`quad_info_sub_le`).
  - This is the noiseless analogue of `noisy_pb_lower_fixed`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression
open scoped Classical

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Construction 3 data on a sub-design `T'`** (complex form): `Constr2HypC` with the Rayleigh clause for every
direction `v`. In Construction 3, `K = ε/h`, `ε_U ≤ Cϵ` and `ε' = Cϵ` (`lem:quclose`(c)). -/
def Constr3HypC (C : Bridge.P1CovData q N d) (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
    (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (K ρ ε' εU : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → Fin (k n) → ℂ)
      (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → (Fin (k n) ⊕ Fin M') → ℂ),
    (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
    (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) ∧
    (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℂ,
      (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
        (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
    ∀ v : Fin q → ℝ, ∀ i,
      |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
        ∑ b, v b * s b (lcPt d (2 * Real.pi / L) i.1)| ≤
      ekC C.f0 χ (fun ω => ∑ b, v b * s b ω) (lcPt d (2 * Real.pi / L) i.1) +
        ε' n * powM C₀ (fun b => |v b|) γ (lcPt d (2 * Real.pi / L) i.1)

/-- `Constr3HypC` gives `Constr2HypC` for any distinguished coordinate. -/
lemma Constr3HypC.toC {C : Bridge.P1CovData q N d} {k : ℕ → ℕ} {e : ∀ n, Fin (k n) → Fin (C.K n)}
    {Wh' : (C.sub k e).Whitening} {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ : Fin q → ℝ} {C₀ : ℝ}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} {K ρ ε' εU : ℕ → ℝ}
    (h : Constr3HypC C k e Wh' DrE s γ C₀ χ L K ρ ε' εU) (J : Fin q) :
    Constr2HypC C k e Wh' DrE J s γ C₀ χ L K ρ ε' εU := by
  filter_upwards [h] with n ⟨M', u, ut, h1, h2, h3, h4⟩
  exact ⟨M', u, ut, h1, h2, h3, fun v _ => h4 v⟩

/-- **`eq:pb-lower` for Construction 3 without noise, with a fixed `κ`**: from `Constr3HypC` with `ε_U ≤ 1`
eventually (`K = ε/h`, `ε_U ≤ Cϵ ≤ 1`) and the power envelope system of `s_v` on `𝒦`, there are `κ > 0`, `C_b`,
`C_c`, `ρ₁` such that, for all `R ≥ 0`, `η ∈ (0,1]` and `ρ ≥ max(ρ₁, 2R, 2r_L, 1)`, eventually in `n` and for every
direction `v`, `κ{(1-η)(∫_{ρ≤|ω|≤K}s_v² - E_lat) - η⁻¹E_diag} ≤ 2vᵀIₙv` (`Iₙ` the information on the full design). -/
theorem constr3_pb_lower (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ) (hsm : ∀ b, Measurable (s b))
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (c0 : Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
      (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening) (Kp ρ ε' εU : ℕ → ℝ),
      Constr3HypC C k e Wh' DrE s γ C₀ χ L Kp ρ ε' εU →
      (∀ n, 0 ≤ εU n) → (∀ᶠ n in atTop, εU n ≤ 1) →
      (∀ᶠ n in atTop, ∀ v : Fin q → ℝ, EnvSys (latK d (2 * Real.pi / L) (ρ n) (Kp n))
        (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs) →
      ∀ R η : ℝ, 0 ≤ R → 0 < η → η ≤ 1 →
      (∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n) →
      ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
        κ * ((1 - η) * ((∫ ω in (closedAnnulus (ρ n) (Kp n) : Set (EuclideanSpace ℝ (Fin d))),
              (∑ b, v b * s b ω) ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b|) γ)
              (powO C₀ (fun b => |v b|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n)
              (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)) ≤
        2 * (v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v)) := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := lem_tv_sum_d_paper_unif_pair hf hχ hne ha Cs L hL
  obtain ⟨ρ₁, hρ₁⟩ := hGt_pair_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB 1 one_pos
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set κ : ℝ := kappaU 0 1 (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹ with hκdef
  have hκ : 0 < κ := mul_pos (kappaU_pos' le_rfl zero_le_one (by linarith)) (by positivity)
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun k e he Wh' Kp ρ ε' εU hC3 hεU0 hεU1 henv R η hR hη0 hη1 hρ => ?_⟩
  filter_upwards [hC3, hεU1, henv, hρ] with n hn hUn hen hρn v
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
    (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1) with hMdef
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
  have h := hT (α := (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M')) (β := Fin 0) (ρ n) (Kp n) R hR
    ((le_max_right _ _).trans h1) ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) 1 (by simp)
    (by simp) (realify (cBlock M)) (realify_cBlock_transpose M hMt) (fun _ => 1) U Ut (fun _ => 0) 0 (εU n)
    (γ₀ + 1) (fun _ => one_pos) (fun _ => le_rfl) hUu (fun p => by rw [testVec_blockOne]; exact hUu p)
    (fun p => by simp) (fun c => by simp) le_rfl (hεU0 n) (by linarith) hGt hclR 0 (ε' n)
    (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)
    (fun ω => ε' n * powM C₀ (fun b => |v b|) γ ω)
    (Finset.measurable_sum _ fun b _ => (hsm b).const_mul _) (continuous_powM _ _ _).measurable
    (continuous_powO _ _ _).measurable (hen v) (fun _ _ => le_rfl)
    (fun p => by
      simp only [U]
      rw [rayleigh_realify_blockOne]
      simp only [zero_add]
      exact hray v p.1) η hη0 hη1
  rw [trace_realify_blockOne_sq, trace_mul_self_eq_sum_sq M hMt] at h
  simp only [zero_add] at h
  set Br := (1 - η) * ((∫ ω in (closedAnnulus (ρ n) (Kp n) : Set (EuclideanSpace ℝ (Fin d))),
          (∑ b, v b * s b ω) ^ 2) -
        ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (Kp n) 0 (powM C₀ (fun b => |v b|) γ)
          (powO C₀ (fun b => |v b|) γ)) -
        η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (Kp n) (powM C₀ (fun b => |v b|) γ)
          (powO C₀ (fun b => |v b|) γ) with hBr
  set S := ∑ i, ∑ l, M i l ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  set κn := kappaU 0 (εU n) (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹
  have hκS : κn * Br ≤ S := by linarith
  -- `vᵀI_{T'}v = ½S ≤ vᵀIₙv`
  have hs := Bridge.P1CovData.quad_info_eq_hs (C := C.sub k e) (C.sub_inj hx he) (C.sub_pos hpos) (DrE := DrE)
    hdrm hdri Wh' n v
  have hm := Bridge.P1CovData.quad_info_sub_le hx hpos hdri he n v
  have hSI : S ≤ 2 * (v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v)) := by
    have : (1 / 2) * S ≤ v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v) := (le_of_eq hs.symm).trans hm
    linarith
  have hk : κ ≤ κn :=
    mul_le_mul_of_nonneg_right (kappaU_anti le_rfl le_rfl (hεU0 n) hUn (by linarith)) (by positivity)
  rcases le_or_gt 0 Br with hB0 | hB0
  · exact ((mul_le_mul_of_nonneg_right hk hB0).trans hκS).trans hSI
  · have : κ * Br ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hB0.le
    linarith

end MLEJets.Part1Lower
