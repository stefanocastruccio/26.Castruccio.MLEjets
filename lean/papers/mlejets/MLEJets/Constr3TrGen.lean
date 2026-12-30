import MLEJets.Constr3LowerGen
import MLEJets.Bridge.P1QuidentB
import MLEJets.Constr3Mixed

/-!
# Construction 3 without noise: the trace lower bound `tr((ΠGΠ)²)` for any symbol and any envelope system

Paper: `supp/part1.tex`, proof of `prop:quident` (the verification of (ID1) with Construction 3 at `K = ε/h`) and
proof of `prop:qumle`, *(K) on `Uₙ`* ("The non-constant part `g_p^≤` of `r^≤` has an envelope system on `𝒦` (power
systems […] plus a logarithmic one with `B = C|β − β₀|`) […] The verification of (ID1) in the proof of
`prop:quident` applies to `r^≤`").

`constr3_pb_lower_gen` (Constr3LowerGen) bounds the Fisher information `2vᵀIₙv` (the symbol `s_v`) and
`constr3G_tr_lower` (P1QuidentB) the trace for power envelope systems only. Here:

* **`constr3_tr_lower_gen`**: for **any** measurable symbol `G = c + g'` (`Gf₀ ∈ L¹`) with **any** envelope system
  `(g', m, o)` and Rayleigh error `d_k ≤ ε'm(k)` on the sub-design,
  `κ{(1−η)(∫_{ρ≤|ω|≤K}G² − E_lat(c,m,o)) − η⁻¹E_diag(ε',m,o)} ≤ tr((ΠGΠ)²)` on the full design (`hs_sub_le`).
  With the mixed (power + logarithmic) Rayleigh clause of `constr3_mixed_concrete` this is the Construction-3 step
  of (ID1) for the truncated symbol `r^≤` of `prop:qumle`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression MLEJets.Bridge MLEJets.QuCloseC MLEJets.QuClose
open scoped Classical

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Construction 3 without noise, trace lower bound for any symbol and any envelope system** (`lem:tv-sum`(d)
for `ΠGΠ`, `prop:kl-ID`(c)): for a symbol `G = c + g'` with an envelope system `(g', m, o)` and a Rayleigh error
`d_k ≤ ε'm(k)` on the sub-design, `κ{(1−η)(∫_{ρ≤|ω|≤K}G² − E_lat) − η⁻¹E_diag} ≤ tr((ΠGΠ)²)` on the **full** design
(any whitening), `κ > 0` fixed. -/
theorem constr3_tr_lower_gen (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (c0 : Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
      (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening) (Wh : C.Whitening) (n : ℕ) (ρ Kb R : ℝ),
      0 ≤ R →
      max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ →
      ∀ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Fin (k n) → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → (Fin (k n) ⊕ Fin M') → ℂ) (εU : ℝ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) →
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εU → εU ≤ 1 →
      ∀ (G : EuclideanSpace ℝ (Fin d) → ℝ) (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable G → Integrable (fun ω => G ω * C.f0 ω) → Measurable g' → Measurable m →
      Measurable o → EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k' ∈ latK d (2 * Real.pi / L) ρ Kb, dk k' ≤ ε' * m k') →
      (∀ ω, c + g' ω = G ω) →
      (∀ i, |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => G p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          G (lcPt d (2 * Real.pi / L) i.1)| ≤
        ekC C.f0 χ (G) (lcPt d (2 * Real.pi / L) i.1) +
          dk (lcPt d (2 * Real.pi / L) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      κ * ((1 - η) * ((∫ ω in (closedAnnulus ρ Kb : Set (EuclideanSpace ℝ (Fin d))),
              G ω ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => G p.1) *
          l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => G p.1)).trace := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := lem_tv_sum_d_paper_unif_pair hf hχ hne ha Cs L hL
  obtain ⟨ρ₁, hρ₁⟩ := hGt_pair_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB 1 one_pos
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set κ : ℝ := kappaU 0 1 (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹ with hκdef
  have hκ : 0 < κ := mul_pos (kappaU_pos' le_rfl zero_le_one (by linarith)) (by positivity)
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun k e he Wh' Wh n ρ Kb R hR hρn M' u ut εU hu1 hgram hclose hεU0 hUn
    G c ε' g' m o dk hGm hGi hgm hmm hom henv hdk hcg hray η hη0 hη1 => ?_⟩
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
    (fun p => G p.1) with hMdef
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
  have hsv : G = fun ω => c + g' ω := funext fun ω => (hcg ω).symm
  have h := hT (α := (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M')) (β := Fin 0) ρ Kb R hR
    ((le_max_right _ _).trans h1) ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) 1 (by simp)
    (by simp) (realify (cBlock M)) (realify_cBlock_transpose M hMt) (fun _ => 1) U Ut (fun _ => 0) 0 εU
    (γ₀ + 1) (fun _ => one_pos) (fun _ => le_rfl) hUu (fun p => by rw [testVec_blockOne]; exact hUu p)
    (fun p => by simp) (fun c => by simp) le_rfl hεU0 (by linarith) hGt hclR c ε' g' m o dk hgm hmm hom henv hdk
    (fun p => by
      simp only [U]
      rw [rayleigh_realify_blockOne]
      have hr := hray p.1
      rw [hcg, show (fun ω => c + g' ω) = G from hsv.symm]
      exact hr) η hη0 hη1
  rw [trace_realify_blockOne_sq, trace_mul_self_eq_sum_sq M hMt] at h
  have hint : (∫ ω in (closedAnnulus ρ Kb : Set (EuclideanSpace ℝ (Fin d))), (c + g' ω) ^ 2) =
      ∫ ω in (closedAnnulus ρ Kb : Set (EuclideanSpace ℝ (Fin d))), G ω ^ 2 := by
    rw [hsv]
  rw [hint] at h
  set Br := (1 - η) * ((∫ ω in (closedAnnulus ρ Kb : Set (EuclideanSpace ℝ (Fin d))),
          G ω ^ 2) -
        ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
        η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o with hBr
  set S := ∑ i, ∑ l, M i l ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  set κn := kappaU 0 εU (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹
  have hκS : κn * Br ≤ S := by linarith
  have hsub := hs_sub_le (fun ω => C.f0_pos ω) C.f0_meas C.f0_int (C.x n) (hx n) (e n) (he n) (Wh.W n)
    (Wh.eq_f0 n) (Wh.unit n) (Wh'.W n) (Wh'.eq_f0 n) (Wh'.unit n) hGm.aestronglyMeasurable hGi
  have hSI : S ≤ (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => G p.1) *
      l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => G p.1)).trace := by
    rw [show S = (M * M).trace from (trace_mul_self_eq_sum_sq M hMt).symm]; exact hsub
  have hk : κ ≤ κn :=
    mul_le_mul_of_nonneg_right (kappaU_anti le_rfl le_rfl hεU0 hUn (by linarith)) (by positivity)
  rcases le_or_gt 0 Br with hB0 | hB0
  · exact ((mul_le_mul_of_nonneg_right hk hB0).trans hκS).trans hSI
  · have : κ * Br ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hB0.le
    linarith

set_option maxHeartbeats 1000000 in
/-- **Construction 3 at `K = ε/h` for a mixed nonlinear symbol, trace lower bound** (the Construction-3 step of the
verification of (ID1) in the proofs of `prop:quident` and `prop:qumle`): on designs with fill distance `h → 0` on
`K₂`, for `ε` small, eventually in `n`, for every symbol `G = g₁ + g₂` with `|g₁| ≤ Σ_bB_bw_{γ_b}`, logarithmic
oscillation `|g₂(ω) − g₂(k)| ≤ 2B W_k(ω)^{1/2}` (`lem:quclose`(c)), an envelope system `(G − c, m, o)` on `𝒦` with
`m ≥ C₀'(Σ_bB_bw_{γ_b} + B)`:
`κ{(1−η)(∫_{ρ≤|ω|≤ε/h}G² − E_lat) − η⁻¹E_diag(ε', m, o)} ≤ tr((ΠGΠ)²)`, `ε' = (C_p(Aε^{2β})^{1/2} + C₂ϵ_L)/C₀'`. -/
theorem constr3_tr_lower_mixed {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hWi : ∀ k : EuclideanSpace ℝ (Fin d), Integrable fun ω => logW k ω * C.f0 ω) (hii : SlowVar C.f0)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : tsupport χ ⊆ interior K₂) (mdeg : ℕ)
    (hβm : 2 * β + d < 2 * (mdeg : ℝ) + 2)
    {ι : Type} [Fintype ι] (γ : ι → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d)
    (hx : ∀ n, Function.Injective (C.x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n) (ρ : ℕ → ℝ) {aτ : ℝ}
    (ha : 2 * β + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ κ Cb Cc ρ₁ A C₁ Cp C₂ γG : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ 0 ≤ A ∧ 0 ≤ C₁ ∧ 0 ≤ Cp ∧ 0 ≤ C₂ ∧ 0 ≤ γG ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → A * ε ^ (2 * β) ≤ 1 / 16 → C₁ * ε ^ β * (1 + Real.log (1 / ε)) ≤ 1 / 4 →
      2 * (1 + Real.sqrt γG) * Real.sqrt (A * ε ^ (2 * β)) ≤ 1 →
      ∀ R : ℝ, 0 ≤ R → (∀ᶠ n in atTop, max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ n) →
      ∀ᶠ n in atTop, ∀ (Wh : C.Whitening) (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (Bw : ι → ℝ) (B c C0' : ℝ)
        (m o : EuclideanSpace ℝ (Fin d) → ℝ), 0 < C0' → Measurable g₁ → Measurable g₂ →
        (∀ ω, g₁ (-ω) = g₁ ω) → (∀ ω, g₂ (-ω) = g₂ ω) → (∀ b, 0 ≤ Bw b) →
        (∀ ω, |g₁ ω| ≤ ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b)) → 0 ≤ B →
        (∀ k ω, |g₂ ω - g₂ k| ≤ 2 * B * Real.sqrt (logW k ω)) →
        Integrable (fun ω => (g₁ ω + g₂ ω) * C.f0 ω) → Measurable m → Measurable o →
        EnvSys (latK d (2 * Real.pi / L) (ρ n) (ε / h n)) (fun ω => g₁ ω + g₂ ω - c) m o Cs →
        (∀ k ∈ latK d (2 * Real.pi / L) (ρ n) (ε / h n),
          C0' * (∑ b, Bw b * (1 + ‖k‖) ^ (-γ b) + B) ≤ m k) →
        ∀ η : ℝ, 0 < η → η ≤ 1 →
        κ * ((1 - η) * ((∫ ω in (closedAnnulus (ρ n) (ε / h n) : Set (EuclideanSpace ℝ (Fin d))),
                (g₁ ω + g₂ ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (ε / h n) c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R)
              ((Cp * Real.sqrt (A * ε ^ (2 * β)) + C₂ * (C₁ * ε ^ β * (1 + Real.log (1 / ε)))) / C0')
              (ρ n) (ε / h n) m o) ≤
          (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g₁ p.1 + g₂ p.1) *
            l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g₁ p.1 + g₂ p.1)).trace := by
  have hβ0 : 0 < β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) := densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, Hgen⟩ := constr3_tr_lower_gen C hx hf hii hχ hne a0 hL hsupp h1 ha Cs
  obtain ⟨A, C₁, Cp, C₂, γG, hA0, hC₁, hCp, hC₂, hγG, Hcon⟩ :=
    constr3_mixed_concrete C hd hcf hCf hβ hflo hfup heven hWi hχ hne h1 a0 hL hsupp hK₂ mdeg hβm γ hγ hγd hx h hh
      hh0 hfill ρ
  refine ⟨κ, Cb, Cc, ρ₁, A, C₁, Cp, C₂, γG, hκ, hCb, hCc, hA0, hC₁, hCp, hC₂, hγG,
    fun ε hε hε2 hA hL1 hεU R hR hρ => ?_⟩
  obtain ⟨k, e, he, Wh', Hn⟩ := Hcon ε hε hε2 hA hL1
  filter_upwards [Hn, hρ] with n hn hρn Wh g₁ g₂ Bw B c C0' m o hC0' hg₁ hg₂ hev₁ hev₂ hBw hg₁b hB hg₂o hGi hm ho
    henv hmk η hη0 hη1
  obtain ⟨M', u, ut, hu1, hgram, hclose, hray⟩ := hn
  set ϵL := C₁ * ε ^ β * (1 + Real.log (1 / ε))
  set ϵP := Real.sqrt (A * ε ^ (2 * β))
  have hϵL : 0 ≤ ϵL := by
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    positivity
  have hϵP : 0 ≤ ϵP := Real.sqrt_nonneg _
  set dk : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => Cp * ϵP * ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b) + C₂ * ϵL * B
  refine Hgen k e he Wh' Wh n (ρ n) (ε / h n) R hR hρn M' u ut (2 * (1 + Real.sqrt γG) * ϵP) hu1 hgram hclose
    (by positivity) hεU (fun ω => g₁ ω + g₂ ω) c ((Cp * ϵP + C₂ * ϵL) / C0') (fun ω => g₁ ω + g₂ ω - c) m o dk
    (hg₁.add hg₂) hGi ((hg₁.add hg₂).sub_const c) hm ho henv (fun k' hk' => ?_) (fun ω => by ring)
    (fun i => ?_) η hη0 hη1
  · have hs : 0 ≤ ∑ b, Bw b * (1 + ‖k'‖) ^ (-γ b) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hBw b) (by positivity)
    have hmk' := hmk k' hk'
    calc dk k' = Cp * ϵP * ∑ b, Bw b * (1 + ‖k'‖) ^ (-γ b) + C₂ * ϵL * B := rfl
      _ ≤ (Cp * ϵP + C₂ * ϵL) * (∑ b, Bw b * (1 + ‖k'‖) ^ (-γ b) + B) := by
          have h1 := mul_nonneg hCp hϵP
          have h2 := mul_nonneg hC₂ hϵL
          nlinarith
      _ = (Cp * ϵP + C₂ * ϵL) / C0' * (C0' * (∑ b, Bw b * (1 + ‖k'‖) ^ (-γ b) + B)) := by field_simp
      _ ≤ (Cp * ϵP + C₂ * ϵL) / C0' * m k' := by
          apply mul_le_mul_of_nonneg_left hmk' (by positivity)
  · have := hray i g₁ g₂ Bw B hg₁ hg₂ hev₁ hev₂ hBw hg₁b hB (fun ω => hg₂o _ ω)
    exact this

end MLEJets.Part1Lower
