import MLEJets.Constr2Coords
import MLEJets.Constr2Diag

/-!
# `Constr2HypC` from LPR weights on the sub-design (`gd-lem:lpr`, `gd-lem:close`, `lem:tv-close`)

`constr2HypC_of_lpr`: let `f₀` satisfy `DensityRatio`, be even, `χ` a nonzero taper, the score symbols `s_b`
measurable, even, with `|s_b| ≤ C_e w_{γ_b}` (`γ_b ≥ 0`), and `C₀ > 0`. There are constants `C_q, γ_G ≥ 0`
(depending only on `f₀, χ, L, s, γ`) such that, if eventually in `n` the sub-design `T' = (C.sub k e).x n` carries
(W1)–(W4) weights `u` (`IsLPRWeights`, `χ = 0` off `K₁`) and `ε_n ∈ [0, 1/4]` bounds
* `gd-lem:close`(b) on the annulus index set `S_n` (the shape produced by `close_b_tv`), and
* `gd-lem:close`(a) for every `k ∈ S_n`, unweighted (`‖p_k − q_k‖ ≤ ε‖q_k‖`) and with the weights
  `(1+|ω|)^{-2γ_b}` (the shape produced by `close_ratio_power_tv`),

and the score symbol of `DrE` is `s` (`DrE n 0 η₀ ω e_b = s_b(ω)`), then `Constr2HypC` holds with
`ε'_n = C_q(C_e/C₀)ε_n` and `ε_U,n = 2(1+√γ_G)ε_n`. The test vectors are `p_k/‖p_k‖`, `p_k = 𝓜(χe^{-i⟨k,·⟩})`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper
  GaussianLean.WeightedL2 MLEJets.TvClose
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`Constr2HypC` from LPR weights and the `gd-lem:close` bounds.** -/
theorem constr2HypC_of_lpr (C : Bridge.P1CovData q N d) {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {L : ℝ} (hL : 0 < L)
    (s : Fin q → E → ℝ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hsenv : ∀ b ω, |s b ω| ≤ Ce * wP (γ b) ω) (hsm : ∀ b, Measurable (s b))
    (hseven : ∀ b ω, s b (-ω) = s b ω) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ Cq γG : ℝ, 0 ≤ Cq ∧ 0 ≤ γG ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
      (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (J : Fin q)
      (K ρ ε : ℕ → ℝ),
      (∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) →
      (∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω) →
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
      Constr2HypC C k e Wh' DrE J s γ C₀ χ L K ρ (fun n => Cq * (Ce / C₀) * ε n)
        (fun n => 2 * (1 + Real.sqrt γG) * ε n) := by
  obtain ⟨Cq, hCq, Hq⟩ := quad_pCoef_paper.{0} hf C.f0_int hχ hne (Finset.univ : Finset (Fin q)) γ
    (fun b _ => hγ b)
  obtain ⟨γG, hγG, HG⟩ := TaperGrid.norm_sum_nrmz_qVec_le hf C.f0_int hχ hne hL
  refine ⟨Cq, γG, hCq, hγG, fun k e Wh' DrE J K ρ ε hdri hDs hev => ?_⟩
  refine constr2HypC_of_L2 C k e Wh' DrE J s γ C₀ χ L K ρ _ _ hf hχ heven hdri ?_
  filter_upwards [hev] with n ⟨hε0, hε, u, K₁, h, CW, κ, m, hW, hK₁, hb, hloc⟩
  set S := annIdx d (2 * Real.pi / L) (ρ n) (K n)
  set x' := (C.sub k e).x n
  obtain ⟨h0, h1, h2⟩ := pVec_close_coords hW hf C.f0_int hχ hne hK₁ L S hε0 hε hb hγG (fun c => HG S c)
  refine ⟨fun i => pCoef C.f0 χ x' u (lat L i.1), h1, h2, fun v _ i => ?_⟩
  set g : E → ℝ := fun ω => ∑ b, v b * s b ω
  have hsv : ∀ ω, Bridge.P1CovData.sv DrE n C.η0 v ω = g ω := fun ω => by
    rw [Bridge.P1CovData.sv_eq_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hDs]
  have hge : ∀ ω, (Bridge.P1CovData.sv DrE n C.η0 v ω + Bridge.P1CovData.sv DrE n C.η0 v (-ω)) / 2 = g ω :=
    fun ω => by
      rw [hsv, hsv]
      have : g (-ω) = g ω := Finset.sum_congr rfl fun b _ => by rw [hseven]
      rw [this]; ring
  simp_rw [hge]
  have hlc : lcPt d (2 * Real.pi / L) i.1 = lat L i.1 := rfl
  rw [hlc]
  have hgm : Measurable g := Finset.measurable_sum _ fun b _ => (hsm b).const_mul _
  have hgB : ∀ ω, |g ω| ≤ ∑ b ∈ Finset.univ, (Ce * |v b|) * (1 + ‖ω‖) ^ (-γ b) := fun ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    have := hsenv b ω
    simp only [wP] at this
    nlinarith [abs_nonneg (v b)]
  have hD := Hq x' u (lat L i.1) (fun b => Ce * |v b|) (fun b _ => mul_nonneg hCe (abs_nonneg _)) hε0 hε hgm
    hgB (hloc i).1 (fun b _ => (hloc i).2 b) (h0 i)
  refine hD.trans (le_of_eq ?_)
  congr 1
  simp only [powM, wP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp

/-- The envelope constant of `BoundaryScoreAss.envSys_pow` is positive (`A > 0`, `d > 0`): otherwise (S1) forces
`s_J = 0` on `|ω| ≥ 1`, contradicting `|ω|^d s_J(ω)² → A`. -/
theorem envSys_pow_const_pos (hd : 0 < d) {J : Fin q} {s : Fin q → E → ℝ} {γ : Fin q → ℝ} {A : ℝ}
    (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {C₀ Cs : ℝ} (hC₀ : 0 ≤ C₀)
    (h : ∀ (K : Set E) (v : Fin q → ℝ),
      EnvSys K (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs) :
    0 < C₀ := by
  rcases hC₀.lt_or_eq with h' | h'
  · exact h'
  exfalso
  obtain ⟨R, hR⟩ := hB.limJ (A / 2) (by linarith)
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hd])
  obtain ⟨ω, hω⟩ := exists_norm_eq E (le_max_right R 1 |>.trans' zero_le_one : (0 : ℝ) ≤ max R 1)
  have h1 := (h ∅ (Pi.single J 1)).s1a ω (by rw [hω]; exact le_max_right _ _)
  simp only [powM, ← h', zero_mul] at h1
  have hs : s J ω = 0 := by
    have : ∑ b, (Pi.single J (1 : ℝ) : Fin q → ℝ) b * s b ω = s J ω := by
      rw [Finset.sum_eq_single J (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp
    rw [this] at h1; exact abs_nonpos_iff.1 h1
  have h2 := hR ω (by rw [hω]; exact le_max_left _ _)
  rw [hs] at h2
  simp at h2
  rw [abs_of_pos hA] at h2
  linarith

end MLEJets.Part1Lower
