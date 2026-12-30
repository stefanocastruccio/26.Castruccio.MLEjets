import MLEJets.Constr3Lower

/-!
# Construction 3 without noise: `eq:pb-lower` for any envelope system (logarithmic envelopes included)

Paper: `supp/part1.tex`, proof of `prop:quorders` (*Lower bound*): "`s_v = v'_τ + g'`, where `g'` has the sum of
power envelope systems with constants `C|v_a|` and the logarithmic one with `B = C|v_β|` […] Lemma `lem:tv-sum`(d)
with `η = ½` gives `vᵀIₙv ≥ ½c_χ{1 − Cϵ − o(1)}{…}`".

`constr3_pb_lower` (Constr3Lower) is stated for the power envelope system `powM`, `powO` of `s_v` with the constant
`0`. Here the same bound is proved, at one `n`, for **any** split `s_v = c + g'` of the symbol
`s_v = ∂r_{0,η₀}v` (`P1CovData.sv`) with **any** envelope system `(g', m, o)` and any Rayleigh error `d_k ≤ ε'm(k)`;
this is what the smoothness coordinate needs (the constant part `v'_τ`, the logarithmic envelope of `s_β^{(K)}`).

* **`constr3_pb_lower_gen`**: `κ{(1−η)(∫_{ρ≤|ω|≤K}s_v² − E_lat(c,m,o)) − η⁻¹E_diag(ε',m,o)} ≤ 2vᵀIₙv`, with a
  fixed `κ > 0` (the closeness `ε_U ≤ 1` of Construction 3 only enters through `kappaU_anti`).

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

set_option maxHeartbeats 1000000 in
/-- **`eq:pb-lower` for Construction 3 without noise, any envelope system** (see the module docstring). -/
theorem constr3_pb_lower_gen (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (c0 : Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
      (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening) (n : ℕ) (ρ Kb R : ℝ), 0 ≤ R →
      max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ →
      ∀ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Fin (k n) → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → (Fin (k n) ⊕ Fin M') → ℂ) (εU : ℝ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) →
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εU → εU ≤ 1 →
      ∀ (v : Fin q → ℝ) (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m →
      Measurable o → EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k' ∈ latK d (2 * Real.pi / L) ρ Kb, dk k' ≤ ε' * m k') →
      (∀ ω, c + g' ω = Bridge.P1CovData.sv DrE n C.η0 v ω) →
      (∀ i, |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          Bridge.P1CovData.sv DrE n C.η0 v (lcPt d (2 * Real.pi / L) i.1)| ≤
        ekC C.f0 χ (Bridge.P1CovData.sv DrE n C.η0 v) (lcPt d (2 * Real.pi / L) i.1) +
          dk (lcPt d (2 * Real.pi / L) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      κ * ((1 - η) * ((∫ ω in (closedAnnulus ρ Kb : Set (EuclideanSpace ℝ (Fin d))),
              Bridge.P1CovData.sv DrE n C.η0 v ω ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        2 * (v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v)) := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := lem_tv_sum_d_paper_unif_pair hf hχ hne ha Cs L hL
  obtain ⟨ρ₁, hρ₁⟩ := hGt_pair_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB 1 one_pos
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set κ : ℝ := kappaU 0 1 (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹ with hκdef
  have hκ : 0 < κ := mul_pos (kappaU_pos' le_rfl zero_le_one (by linarith)) (by positivity)
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun k e he Wh' n ρ Kb R hR hρn M' u ut εU hu1 hgram hclose hεU0 hUn
    v c ε' g' m o dk hgm hmm hom henv hdk hcg hray η hη0 hη1 => ?_⟩
  have h1 := (le_max_left _ _).trans hρn
  have h2 := (le_max_right _ _).trans hρn
  set U : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M') → ℝ :=
    fun p => rvec (unitTwo p.2 • (Sum.elim (u p.1) 0 : Fin (k n) ⊕ Fin M' → ℂ)) with hUdef
  set Ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M') → ℝ :=
    fun p => rvec (unitTwo p.2 • ut p.1) with hUtdef
  have hgramR : ∀ p p', Ut p ⬝ᵥ Ut p' =
      ((star (unitTwo p.2) * unitTwo p'.2) * TaperGrid.gramT C.f0 χ (lat L p.1.1) (lat L p'.1.1)).re := by
    intro p p'
    simp only [Ut, rvec_dot, star_smul_dot_smul, hgram]
  have hGt := hρ₁ ρ Kb ((le_max_left _ _).trans h1) Ut hgramR
  set M : Matrix (Fin (k n)) (Fin (k n)) ℝ := l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
    (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1) with hMdef
  have hMt : Mᵀ = M := l2Mat_transpose _ _
  have hUu : ∀ p, U p ⬝ᵥ U p = 1 := fun p => by
    simp only [U, dot_realify_unit, hu1 p.1, Complex.one_re]
  have hclR : ∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
      (∑ p, c p • (U p - Ut p)) ⬝ᵥ (∑ p, c p • (U p - Ut p)) ≤ εU ^ 2 * ∑ p, c p ^ 2 := by
    intro c
    have := rvec_pair_close c (fun i => (Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ)) ut
    simp only [U, Ut]
    rw [this, ← sum_norm_sq_pair]
    exact hclose _
  have hsv : Bridge.P1CovData.sv DrE n C.η0 v = fun ω => c + g' ω := funext fun ω => (hcg ω).symm
  have h := hT (α := (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M')) (β := Fin 0) ρ Kb R hR
    ((le_max_right _ _).trans h1) ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) 1 (by simp)
    (by simp) (realify (cBlock M)) (realify_cBlock_transpose M hMt) (fun _ => 1) U Ut (fun _ => 0) 0 εU
    (γ₀ + 1) (fun _ => one_pos) (fun _ => le_rfl) hUu (fun p => by rw [testVec_blockOne]; exact hUu p)
    (fun p => by simp) (fun c => by simp) le_rfl hεU0 (by linarith) hGt hclR c ε' g' m o dk hgm hmm hom henv hdk
    (fun p => by
      simp only [U]
      rw [rayleigh_realify_blockOne]
      have hr := hray p.1
      rw [hcg, show (fun ω => c + g' ω) = Bridge.P1CovData.sv DrE n C.η0 v from hsv.symm]
      exact hr) η hη0 hη1
  rw [trace_realify_blockOne_sq, trace_mul_self_eq_sum_sq M hMt] at h
  have hint : (∫ ω in (closedAnnulus ρ Kb : Set (EuclideanSpace ℝ (Fin d))), (c + g' ω) ^ 2) =
      ∫ ω in (closedAnnulus ρ Kb : Set (EuclideanSpace ℝ (Fin d))), Bridge.P1CovData.sv DrE n C.η0 v ω ^ 2 := by
    rw [hsv]
  rw [hint] at h
  set Br := (1 - η) * ((∫ ω in (closedAnnulus ρ Kb : Set (EuclideanSpace ℝ (Fin d))),
          Bridge.P1CovData.sv DrE n C.η0 v ω ^ 2) -
        ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
        η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o with hBr
  set S := ∑ i, ∑ l, M i l ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  set κn := kappaU 0 εU (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹
  have hκS : κn * Br ≤ S := by linarith
  have hs := Bridge.P1CovData.quad_info_eq_hs (C := C.sub k e) (C.sub_inj hx he) (C.sub_pos hpos) (DrE := DrE)
    hdrm hdri Wh' n v
  have hm := Bridge.P1CovData.quad_info_sub_le hx hpos hdri he n v
  have hSI : S ≤ 2 * (v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v)) := by
    have : (1 / 2) * S ≤ v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v) := (le_of_eq hs.symm).trans hm
    linarith
  have hk : κ ≤ κn :=
    mul_le_mul_of_nonneg_right (kappaU_anti le_rfl le_rfl hεU0 hUn (by linarith)) (by positivity)
  rcases le_or_gt 0 Br with hB0 | hB0
  · exact ((mul_le_mul_of_nonneg_right hk hB0).trans hκS).trans hSI
  · have : κ * Br ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hB0.le
    linarith

end MLEJets.Part1Lower
