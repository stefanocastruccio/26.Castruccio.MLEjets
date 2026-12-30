import MLEJets.NlBetaAffTrAsymp
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffRayK
import MLEJets.Constr2NoiseLogPow
import MLEJets.NlBetaLowerAsymp

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the asymptotic field lower bound (trace analogue of `nlbeta_pb_lower_asymp`)

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1) by `prop:kl-ID`(c) with the noisy Construction 2 at `K'_n`.

* `affBk`: the Rayleigh constant `B_k = max(e^S, e^{s(k)})|v₁|C_ac_a` of `link_expm1_logWpow`.
* **`aff_trE_lower_asymp`**: Construction 2 with the weight `Φ^α_k` (`constr2_mixed_concrete_pow`), the Rayleigh clause
  of `aff_subX_rayleigh` (field symbol `e^{s} − 1` plus the noise shift) fed into `affL2RepNat_trE_ge_fixed`. There are
  a taper `χ`, `κ > 0`, `C_b, C_c` and `ε'_n → 0` such that for every `R ≥ 0`, `0 < η ≤ 1`, eventually, for every
  `u` with `v₁ = Δ₁u₁ ≥ −(β₀−β_m)/2`, `2|v₁| ≤ α`, `|v₁| ≤ 1`, and every envelope system `(g', m, o)` of
  `e^{s} − 1 − c` with `m ≥ c_mB_k` and `|σ_ε²(u) − σ₀²| ≤ θₙm` on `|k| ≤ K'_n`:
  `κ{(1−η)(∫_{ρₙ≤|ω|≤K'_n}(c+g')² − E_lat) − η⁻¹E_diag(ε'_n)} ≤ tr(Eₙ(u)²)`, with `ε'_n = ϵ^L_n/c_m + θₙC_NC_K`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
  GaussianLean.L2Compression GaussianLean.L2CosSin MLEJets.QuClose MLEJets.QuCloseC Module Matrix
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Rayleigh constant `B_k = max(e^{v₀+v₁(2L−log a)}, e^{s(k)})|v₁|C_ac_a`. -/
def affBk (a v0 v1 Ln : ℝ) (ω : E) : ℝ :=
  max (Real.exp (v0 + v1 * (2 * Ln - Real.log a))) (Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2)))) *
    |v1| * maternCa a * ratioCa a

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
set_option maxHeartbeats 2000000 in
/-- **The field lower bound of (ID1) for `affModelK`, asymptotic form** (see the module docstring). -/
theorem aff_trE_lower_asymp (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (xd n))
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) {α : ℝ} (hα : 0 ≤ α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (Cs : ℝ) {cm : ℝ} (hcm : 0 < cm) (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 ≤ θ n) :
    let P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
    let C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    let Δ := P.natΔ L K xd σ0sq
    ∃ (χ : E → ℝ) (Lc κ Cb Cc : ℝ) (ε' : ℕ → ℝ), IsTaper χ ∧ 0 < Lc ∧ 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
      Tendsto ε' atTop (𝓝 0) ∧ ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ u : Fin (2 + 1) → ℝ, -(Wq.h) ≤ Δ n 1 * u 1 → 2 * |Δ n 1 * u 1| ≤ α → |Δ n 1 * u 1| ≤ 1 →
      ∀ (c : ℝ) (g' mm o : E → ℝ), Measurable g' → Measurable mm → Measurable o →
      (∀ S, EnvSys S g' mm o Cs) → (∀ ω, c + g' ω = affG (a η0) (Δ n 0 * u 0) (Δ n 1 * u 1) (L n) ω) →
      (∀ ω : E, ‖ω‖ ≤ Kp n → cm * affBk (a η0) (Δ n 0 * u 0) (Δ n 1 * u 1) (L n) ω ≤ mm ω) →
      (∀ ω : E, ‖ω‖ ≤ Kp n → |C.nv n (WithLp.toLp 2 u) - σ0sq| ≤ θ n * mm ω) →
      κ * ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (Kp n) c mm o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * β0 + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n) mm o) ≤
        ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u *
          (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u).trace := by
  intro P C Δ
  classical
  -- the taper
  obtain ⟨c0, hc0⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c0 (r := ε / 4) (by positivity)
  set K₂ : Set E := closedBall c0 (ε / 2)
  have hK₂D : K₂ ⊆ D := (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  have hK₂ : tsupport χ ⊆ interior K₂ :=
    hχs.trans ((ball_subset_ball (by linarith)).trans (interior_maximal ball_subset_closedBall isOpen_ball))
  obtain ⟨a0, Lc, hLc, hcube⟩ :=
    GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 Lc := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c0, by rw [hχc]; exact one_ne_zero⟩
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist ((P.p1Cov K xd).x n i) y ≤ h n := by
    filter_upwards [hfill] with n hn y hy
    exact hn y (hK₂D hy)
  have hC0 : 0 < P.C0 := P.C0_pos
  -- Construction 2 with the weight `Φ^α_k`
  obtain ⟨k, e, he, Wh', ε'p, εU, ϵL, CN, -, hεU0, hεU, hϵL0, hϵL, -, hCN, hC2⟩ :=
    constr2_mixed_concrete_pow (P.p1Cov K xd) hd P.c0_pos hC0 P.dim_lt hα hβα P.lo P.hi P.f0_even
      hχ hne h1 a0 hLc hsupp hK₂ m hmd hβm (ι := Fin 0) (fun b => b.elim0) (fun b => b.elim0)
      (fun b => b.elim0) hx h hh hh0 hfill' ρ Kp hKp hKp0
  -- `eq:pb-lower` for the trace at fixed `R`, `η`
  set CN' : ℝ := Real.sqrt (CN * CK)
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hfix⟩ := affL2RepNat_trE_ge_fixed a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ hχ hne
    a0 hLc hsupp h1 (aτ := 2 * β0 + (d : ℝ) / 2) le_rfl Cs CN'
  set ε' : ℕ → ℝ := fun n => ϵL n / cm + θ n * (CN * CK)
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    have := (hϵL.div_const cm).add (hθ.mul_const (CN * CK))
    simp only [zero_div, zero_mul, add_zero] at this
    exact this
  refine ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', fun R hR η hη0 hη1 => ?_⟩
  filter_upwards [hC2, hεU.eventually (ge_mem_nhds one_pos), hKpN,
    hρT.eventually_ge_atTop (max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1)),
    hKp0] with n ⟨M', v, ut, hv1, hgram, hclose, hray, hnoise⟩ hεUn hKpNn hρn hKp0n
    u hv1lo hv1α hv11 c g' mm o hgm hmm hom henv hcg hmlow hnz
  have hKN : CN * h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CN * CK := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKpNn hCN
  set εN : ℝ := Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * β0))
  have hεN : εN ≤ CN' := Real.sqrt_le_sqrt hKN
  have hεN2 : εN ^ 2 ≤ CN * CK := by
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hCN (pow_nonneg (hh n).le _)) (Real.rpow_nonneg (by linarith) _))]
    exact hKN
  set t : ℝ := C.nv n (WithLp.toLp 2 u) - σ0sq
  set dk : E → ℝ := fun ω => ϵL n * affBk (a η0) (Δ n 0 * u 0) (Δ n 1 * u 1) (L n) ω + |t| * εN ^ 2
  have hWu := Wh'.unit n
  have hWW : Wh'.W n * (Wh'.W n)ᵀ = specCov volume (C.x n ∘ e n) P.f0 := Wh'.eq_f0 n
  have hfun : (fun ω => c + g' ω) = affG (a η0) (Δ n 0 * u 0) (Δ n 1 * u 1) (L n) := funext hcg
  refine hfix n u (k n) (e n) (he n) (Wh'.W n) (Wh'.W n)⁻¹ (Matrix.nonsing_inv_mul _ hWu)
    (Matrix.mul_nonsing_inv _ hWu) hWW M' (ρ n) (Kp n) R hR hρn v ut εN (εU n) hv1 hgram hclose hnoise
    (Real.sqrt_nonneg _) hεN (hεU0 n) hεUn c (ε' n) g' mm o dk hgm hmm hom (henv _) ?_ ?_ η hη0 hη1
  · -- `d_k ≤ ε'_n m(k)` on the lattice
    rintro _ ⟨i, hi, rfl⟩
    have hik : ‖lcPt d (2 * Real.pi / Lc) i‖ ≤ Kp n := ((mem_annIdx (by positivity) i).1 hi).2
    have hm := hmlow _ hik
    have hn := hnz _ hik
    have hϵ := hϵL0 n
    have hm0 : 0 ≤ mm (lcPt d (2 * Real.pi / Lc) i) := (henv univ).m_nonneg _
    have h1' : ϵL n * affBk (a η0) (Δ n 0 * u 0) (Δ n 1 * u 1) (L n) (lcPt d (2 * Real.pi / Lc) i) ≤
        ϵL n / cm * mm (lcPt d (2 * Real.pi / Lc) i) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcm, mul_assoc]
      have := mul_le_mul_of_nonneg_left hm hϵ
      linarith
    have h2' : |t| * εN ^ 2 ≤ θ n * (CN * CK) * mm (lcPt d (2 * Real.pi / Lc) i) := by
      calc |t| * εN ^ 2 ≤ (θ n * mm (lcPt d (2 * Real.pi / Lc) i)) * (CN * CK) :=
            mul_le_mul hn hεN2 (sq_nonneg _) (mul_nonneg (hθ0 n) hm0)
        _ = _ := by ring
    simp only [dk, ε']
    nlinarith
  · -- the Rayleigh clause
    intro i
    rw [hfun, hcg]
    have H := aff_subX_rayleigh a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u (k := k n) (e n) (he n) (Wh'.W n)⁻¹ v
      (fun i => lat Lc i.1) (fun i g => ekC P.f0 χ g (lat Lc i.1)) εN (ϵL n) α hv1lo hv1α hv11
      (fun i g₂ B hm hev hB hosc => by
        have H := hray i (fun _ => 0) g₂ (fun b => b.elim0) B measurable_const hm (fun _ => rfl) hev
          (fun b => b.elim0) (fun ω => by simp) hB hosc
        simp only [zero_add, Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at H
        exact H) hnoise i
    exact H

end MLEJets.NlBetaW
