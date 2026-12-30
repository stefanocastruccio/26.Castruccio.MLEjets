import MLEJets.GridTaper.Companion5bNeg0
/-!
# Companion Theorem 5(b), HS (Gram part), G1: uniform gridded bounds near `β`

(supplement `app:unknownbeta`, Proposition `onestep`, steps (a), (c): "`|k|^{±2|β'-β̃|} ≤ N^{2|δβ|} → 1` uniformly";
crude versions with a fixed power loss `|k|^θ`, which suffice since the pilot rate leaves a margin `h^{-d/2}`.)

Fix `ρ > 0` with `[β-ρ, β+ρ] ⊆ 𝓑`. For `x ∈ [β-ρ, β+ρ]`:
* `AssD.symbol_unif`: `|∂^r_β b_j(ω;x)| ≤ C(1+|ω|)^{-(2(β-ρ)+γ_j-η)}`, `r ≤ 3` (Assumption 4, log absorbed by `η`);
* `gridB_iter_upper`: `|B^h(∂^r_β b_j(·;x))(k)| ≤ C(1+|k|)^{-(2(β-ρ)+γ_j-η)}` (window upper bound);
* `Bh0_lower_unif`: `B^h_0(k;x) ≥ c(1+|k|)^{-2(β+ρ)}` (window lower bound at the exponent `2(β+ρ)`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Uniform symbol bound for `∂^r_β b_j`** near `β` (log factor absorbed into `η`). -/
theorem AssD.symbol_unif (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {ρ η : ℝ}
    (hlo : lo < β - ρ) (hhi : β + ρ < hi) (hη : 0 < η) (hs : η ≤ 2 * (β - ρ)) (j : Fin (J + 1)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (β - ρ) (β + ρ), ∀ r ≤ 3, ∀ ω : Freq d,
      |iteratedDeriv r (fun b => bβ b j ω) x| ≤ C * (1 + ‖ω‖) ^ (-(2 * (β - ρ) + γ j - η)) := by
  have hK : Icc (β - ρ) (β + ρ) ⊆ Ioo lo hi := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨C₀, hC₀⟩ := A.deriv_bdd _ hK isCompact_Icc
  obtain ⟨C₁, hC₁⟩ := A.deriv_symbol _ hK isCompact_Icc
  set s := 2 * (β - ρ) + γ j - η
  have hs0 : 0 ≤ s := by have := hγ j; simp only [s]; linarith
  have hb3 : (1 : ℝ) ≤ 1 + 3 / η := by have : 0 ≤ 3 / η := by positivity
                                       linarith
  set K := (|C₀| + |C₁| * (1 + 3 / η) ^ 3) * 2 ^ s
  refine ⟨K, by positivity, fun x hx r hr ω => ?_⟩
  have hX : 0 ≤ 2 ^ s * (1 + ‖ω‖) ^ (-s) := by positivity
  have hKa : |C₀| ≤ |C₀| + |C₁| * (1 + 3 / η) ^ 3 := le_add_of_nonneg_right (by positivity)
  have hKb : |C₁| * (1 + 3 / η) ^ 3 ≤ |C₀| + |C₁| * (1 + 3 / η) ^ 3 := le_add_of_nonneg_left (abs_nonneg _)
  by_cases h : ‖ω‖ ≤ 1
  · have h1 : (2 : ℝ) ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : (0 : ℝ) < 2 ^ s := by positivity
    have hb : 1 ≤ 2 ^ s * (1 + ‖ω‖) ^ (-s) :=
      calc (1 : ℝ) = 2 ^ s * 2 ^ (-s) := by rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ h2.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2.le
    calc |iteratedDeriv r (fun b => bβ b j ω) x| ≤ |C₀| * (2 ^ s * (1 + ‖ω‖) ^ (-s)) :=
          ((hC₀ x hx r hr j ω).trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) hb)
      _ ≤ (|C₀| + |C₁| * (1 + 3 / η) ^ 3) * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := mul_le_mul_of_nonneg_right hKa hX
      _ = K * (1 + ‖ω‖) ^ (-s) := by simp only [K]; ring
  · have hω : 1 ≤ ‖ω‖ := by linarith
    have hω0 : 0 < ‖ω‖ := by linarith
    have h1 := hC₁ x hx r hr 0 (by norm_num) j ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    simp only [CharP.cast_eq_zero, sub_zero] at h1
    have hlog : (1 + Real.log ‖ω‖) ^ r ≤ (1 + 3 / η) ^ 3 * ‖ω‖ ^ η := by
      refine (one_add_log_pow_le hω hη r).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
      calc (1 + r / η) ^ r ≤ (1 + 3 / η) ^ r := by
            gcongr
        _ ≤ (1 + 3 / η) ^ 3 := pow_le_pow_right₀ hb3 hr
    have hp : ‖ω‖ ^ (-(2 * x + γ j)) * ‖ω‖ ^ η ≤ ‖ω‖ ^ (-s) := by
      rw [← Real.rpow_add hω0]
      exact Real.rpow_le_rpow_of_exponent_le hω (by simp only [s]; linarith [hx.1])
    have hbr := GridModelPaper.rpow_le_two_rpow_bracket hω hs0
    have h0 : 0 ≤ 1 + Real.log ‖ω‖ := by have := Real.log_nonneg hω; linarith
    calc |iteratedDeriv r (fun b => bβ b j ω) x|
        ≤ |C₁| * ‖ω‖ ^ (-(2 * x + γ j)) * ((1 + 3 / η) ^ 3 * ‖ω‖ ^ η) := by
          refine h1.trans ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hlog
            (pow_nonneg h0 _) (by positivity)
      _ = |C₁| * (1 + 3 / η) ^ 3 * (‖ω‖ ^ (-(2 * x + γ j)) * ‖ω‖ ^ η) := by ring
      _ ≤ |C₁| * (1 + 3 / η) ^ 3 * (2 ^ s * (1 + ‖ω‖) ^ (-s)) :=
          mul_le_mul_of_nonneg_left (hp.trans hbr) (by positivity)
      _ ≤ (|C₀| + |C₁| * (1 + 3 / η) ^ 3) * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := mul_le_mul_of_nonneg_right hKb hX
      _ = K * (1 + ‖ω‖) ^ (-s) := by simp only [K]; ring

/-- **Uniform upper bound for the gridded `∂^r_β b_j(·;x)`** near `β` (window upper bound). -/
theorem gridB_iter_upper (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ η : ℝ} (hlo : lo < β - ρ) (hhi : β + ρ < hi) (hη : 0 < η)
    (hd : (d : ℝ) < 2 * (β - ρ) - η) (j : Fin (J + 1)) :
    ∃ C, 0 ≤ C ∧ ∀ N, D.h N ≤ min 1 ((2 - D.c) * π) → ∀ x ∈ Icc (β - ρ) (β + ρ), ∀ r ≤ 3, ∀ k ∈ D.K N,
      |gridB (fun ω => iteratedDeriv r (fun b => bβ b j ω) x) D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤
        C * (1 + ‖freqPt D.L k‖) ^ (-(2 * (β - ρ) + γ j - η)) := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hs : η ≤ 2 * (β - ρ) := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  obtain ⟨C₀, hC₀0, hC₀⟩ := A.symbol_unif hγ hlo hhi hη hs j
  have hsd : (d : ℝ) < 2 * (β - ρ) + γ j - η := by have := hγ j; linarith
  obtain ⟨C, hC0, hC⟩ := Mo.gridB_upper hsd
  refine ⟨C₀ * C, mul_nonneg hC₀0 hC0, fun N hN x hx r hr k hk => ?_⟩
  have hxI : x ∈ Ioo lo hi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb := hC₀ x hx r hr
  have hint : Integrable fun ω => iteratedDeriv r (fun b => bβ b j ω) x :=
    ((integrable_bracket hsd).const_mul C₀).mono'
      (A.iterDeriv_measurable j r hr x hxI).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have := hC N hN _ C₀ hint hb (freqPt D.L k) (Mo.norm_freq_le hk)
  exact this.trans_eq (by ring)

/-- **Uniform lower bound for `B^h_0(k;x)`** near `β`: `B^h_0(k;x) ≥ c(1+|k|)^{-2(β+ρ)}` for small `h`. -/
theorem Bh0_lower_unif (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ : ℝ} (hρ : 0 ≤ ρ) (hlo : lo < β - ρ) (hhi : β + ρ < hi)
    (hdρ : (d : ℝ) < 2 * (β - ρ)) :
    ∃ c > 0, ∃ h₀ > 0, ∀ N, D.h N ≤ h₀ → ∀ x ∈ Icc (β - ρ) (β + ρ), ∀ k : Fin d → ℤ,
      c * (1 + ‖freqPt D.L k‖) ^ (-(2 * (β + ρ))) ≤ Bh D bβ N x 0 k := by
  have hK : Icc (β - ρ) (β + ρ) ⊆ Ioo lo hi := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨M, c₁, c₂, C, hc₁, hU⟩ := A.assC_unif _ hK isCompact_Icc
  have hd2 : (d : ℝ) < 2 * (β + ρ) := by linarith [Mo.two_beta]
  obtain ⟨cw, hcw, h₀, hh₀, hW⟩ := window_lower Mo.design.chi_smooth Mo.design.chi_compact Mo.chi_ne hd2
  refine ⟨c₁ * cw, mul_pos hc₁ hcw, h₀, hh₀, fun N hN x hx k => ?_⟩
  have hxI : x ∈ Ioo lo hi := hK hx
  have hd2x : (d : ℝ) < 2 * x := by linarith [hx.1]
  have hlow : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * (β + ρ))) ≤ bβ x 0 ω := fun ω => by
    refine le_trans ?_ ((hU x hx).2.1 ω).1
    refine mul_le_mul_of_nonneg_left ?_ hc₁.le
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith [hx.2])
  have hint : Integrable (bβ x 0) := by
    obtain ⟨ε, hε, -, bound, hbi, hb⟩ := A.iterDeriv_dom Mo.gamma_nonneg hxI hd2x 0 (by norm_num) 0
    exact hbi.mono' ((A.assC x hxI).meas 0).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hb ω x (mem_ball_self hε))
  have e : Bh D bβ N x 0 k = ∫ ω, bβ x 0 ω *
      wQ (modW (GridModelPaper.tw (withBasis D (bβ β)) N) (D.t N) (freqPt D.L k)) (D.t N) ω :=
    Mo.gridB_eq N hint (freqPt D.L k)
  rw [e]
  exact hW _ (D.t N) (D.h N) (Mo.design.h_pos N) hN (Mo.trigSum_eq N) (bβ x 0) c₁ hc₁.le hint hlow _

/-- Quotient-rule bound: `|(ab - ce)/b²| ≤ U/L + UV/L²` for `b ≥ L > 0`, `|a|, |c| ≤ U`, `|e| ≤ V`. -/
lemma quot_deriv_le {a b c e U V L : ℝ} (hL : 0 < L) (hb : L ≤ b) (ha : |a| ≤ U) (hc : |c| ≤ U)
    (he : |e| ≤ V) : |(a * b - c * e) / b ^ 2| ≤ U / L + U * V / L ^ 2 := by
  have hb0 : 0 < b := lt_of_lt_of_le hL hb
  have hU : 0 ≤ U := (abs_nonneg a).trans ha
  have hV : 0 ≤ V := (abs_nonneg e).trans he
  have e1 : (a * b - c * e) / b ^ 2 = a / b - c * e / b ^ 2 := by field_simp
  rw [e1]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hb0]
    exact div_le_div₀ hU ha hL hb
  · rw [abs_div, abs_mul, abs_of_pos (pow_pos hb0 2)]
    exact div_le_div₀ (mul_nonneg hU hV) (mul_le_mul hc he (abs_nonneg _) hU) (pow_pos hL 2)
      (pow_le_pow_left₀ hL.le hb 2)

/-- Exponent bookkeeping: `C X^{-s}·(cX^{-a})⁻¹ = (C/c) X^{a-s}`. -/
lemma rpow_div_lower {X C c s a : ℝ} (hX : 0 < X) (hc : 0 < c) :
    C * X ^ (-s) / (c * X ^ (-a)) = C / c * X ^ (a - s) := by
  rw [Real.rpow_neg hX.le, Real.rpow_neg hX.le, sub_eq_add_neg, Real.rpow_add hX, Real.rpow_neg hX.le]
  field_simp

/-- **G1, pointwise**: uniformly for `x ∈ [β-ρ, β+ρ]` and small `h`,
`|gradmDeriv N k l x| ≤ C(1+|k|)^{-γ'_l + 8ρ + 2η}` (`γ'_l = γ_i` for `l = i ≤ J`, `0` for `l = β`). -/
theorem gradmDeriv_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ η : ℝ} (hρ : 0 ≤ ρ) (hlo : lo < β - ρ) (hhi : β + ρ < hi)
    (hη : 0 < η) (hd : (d : ℝ) < 2 * (β - ρ) - η) :
    ∃ Cg, 0 ≤ Cg ∧ ∃ h₁ > 0, ∀ N, D.h N ≤ h₁ → ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ) (β + ρ), ∀ l,
      |gradmDeriv D bβ μ N k l x| ≤
        Cg * (1 + ‖freqPt D.L k‖) ^ (-(snoc γ 0 l) + (8 * ρ + 2 * η)) := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hdρ : (d : ℝ) < 2 * (β - ρ) := by linarith
  choose Cj hCj0 hCj using fun j => gridB_iter_upper Mo A hlo hhi hη hd j
  obtain ⟨c, hc, h₀, hh₀, hlow⟩ := Bh0_lower_unif Mo A hρ hlo hhi hdρ
  set Cm := ∑ j, Cj j
  have hCm : ∀ j, Cj j ≤ Cm := fun j =>
    Finset.single_le_sum (fun i _ => hCj0 i) (Finset.mem_univ j)
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun i _ => hCj0 i
  set C1 := Cm / c + Cm * Cm / c ^ 2
  have hC10 : 0 ≤ C1 := by positivity
  set Cμ := ∑ j, |μ j|
  have hCμ0 : 0 ≤ Cμ := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨C1 * (1 + Cμ), by positivity, min h₀ (min 1 ((2 - D.c) * π)), ?_, ?_⟩
  · have hc1 : D.c < 1 := Mo.design.c_lt_one
    have : 0 < (2 - D.c) * π := mul_pos (by linarith) Real.pi_pos
    exact lt_min hh₀ (lt_min one_pos this)
  intro N hN k hk x hx l
  have hNa : D.h N ≤ h₀ := hN.trans (min_le_left _ _)
  have hNb : D.h N ≤ min 1 ((2 - D.c) * π) := hN.trans (min_le_right _ _)
  have hxI : x ∈ Ioo lo hi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd2x : (d : ℝ) < 2 * x := by linarith [hx.1]
  set X := 1 + ‖freqPt D.L k‖
  have hX1 : 1 ≤ X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
  have hX0 : 0 < X := by linarith
  set θ := 8 * ρ + 2 * η
  set Lw := c * X ^ (-(2 * (β + ρ)))
  have hLw : 0 < Lw := by positivity
  have hB0 : Lw ≤ Bh D bβ N x 0 k := hlow N hNa x hx k
  set s : Fin (J + 1) → ℝ := fun j => 2 * (β - ρ) + γ j - η
  -- the three gridded quantities as `gridB` of `∂^r_β b_j`
  have hint : ∀ j, Integrable (bβ x j) := fun j => by
    obtain ⟨ε, hε, -, bound, hbi, hb⟩ := A.iterDeriv_dom hγ hxI hd2x 0 (by norm_num) j
    exact hbi.mono' ((A.assC x hxI).meas j).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hb ω x (mem_ball_self hε))
  have hU : ∀ r ≤ 3, ∀ j, |gridB (fun ω => iteratedDeriv r (fun b => bβ b j ω) x) D.χ (D.h N) (D.t N)
      (freqPt D.L k)| ≤ Cm * X ^ (-s j) := fun r hr j =>
    (hCj j N hNb x hx r hr k hk).trans (mul_le_mul_of_nonneg_right (hCm j) (by positivity))
  have hB : ∀ j, |Bh D bβ N x j k| ≤ Cm * X ^ (-s j) := fun j => by
    have := hU 0 (by norm_num) j
    simpa [iteratedDeriv_zero, Bh] using this
  have hdB : ∀ j, |dBh D bβ N x j k| ≤ Cm * X ^ (-s j) := fun j => by
    rw [A.dBh_eq hγ hxI hd2x j (hint j) D N k]
    have := hU 1 (by norm_num) j
    simpa [iteratedDeriv_one] using this
  -- the generic quotient bound
  have hq : ∀ j (a c' : ℝ), |a| ≤ Cm * X ^ (-s j) → |c'| ≤ Cm * X ^ (-s j) →
      |(a * Bh D bβ N x 0 k - c' * dBh D bβ N x 0 k) / Bh D bβ N x 0 k ^ 2| ≤ C1 * X ^ (-(γ j) + θ) := by
    intro j a c' ha hc'
    refine (quot_deriv_le hLw hB0 ha hc' (hdB 0)).trans ?_
    have e1 : Cm * X ^ (-s j) / Lw = Cm / c * X ^ (2 * (β + ρ) - s j) := rpow_div_lower hX0 hc
    have e2 : Cm * X ^ (-s j) * (Cm * X ^ (-s 0)) / Lw ^ 2 =
        Cm * Cm / c ^ 2 * X ^ (4 * (β + ρ) - s j - s 0) := by
      have h4 : Lw ^ 2 = c ^ 2 * X ^ (-(4 * (β + ρ))) := by
        simp only [Lw]; rw [mul_pow, ← Real.rpow_mul_natCast hX0.le]; congr 2; push_cast; ring
      rw [h4, show Cm * X ^ (-s j) * (Cm * X ^ (-s 0)) = Cm * Cm * X ^ (-(s j + s 0)) by
        rw [neg_add, Real.rpow_add hX0]; ring, rpow_div_lower hX0 (by positivity)]
      congr 2; ring
    rw [e1, e2]
    have hp1 : X ^ (2 * (β + ρ) - s j) ≤ X ^ (-(γ j) + θ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [s, θ]; linarith)
    have hp2 : X ^ (4 * (β + ρ) - s j - s 0) ≤ X ^ (-(γ j) + θ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [s, θ]; linarith [hγ 0])
    calc Cm / c * X ^ (2 * (β + ρ) - s j) + Cm * Cm / c ^ 2 * X ^ (4 * (β + ρ) - s j - s 0)
        ≤ Cm / c * X ^ (-(γ j) + θ) + Cm * Cm / c ^ 2 * X ^ (-(γ j) + θ) := by gcongr
      _ = C1 * X ^ (-(γ j) + θ) := by simp only [C1]; ring
  have hXθ : ∀ j, X ^ (-(γ j) + θ) ≤ X ^ θ := fun j =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hγ j])
  induction l using Fin.lastCases with
  | last =>
    simp only [gradmDeriv, Fin.lastCases_last, snoc_last, neg_zero, zero_add]
    have hz : cTrue D μ N * ((dBh D bβ N x 0 k * Bh D bβ N x 0 k - Bh D bβ N x 0 k * dBh D bβ N x 0 k) /
        Bh D bβ N x 0 k ^ 2) = 0 := by ring
    rw [hz, add_zero]
    have h2 : ∀ j, |gridB (fun ω => iteratedDeriv 2 (fun b => bβ b j ω) x) D.χ (D.h N) (D.t N)
        (freqPt D.L k)| ≤ Cm * X ^ (-s j) := fun j => hU 2 (by norm_num) j
    calc |∑ j, μ j * ((gridB (fun ω => iteratedDeriv 2 (fun b => bβ b j ω) x) D.χ (D.h N) (D.t N)
            (freqPt D.L k) * Bh D bβ N x 0 k - dBh D bβ N x j k * dBh D bβ N x 0 k) / Bh D bβ N x 0 k ^ 2)|
        ≤ ∑ j, |μ j| * (C1 * X ^ θ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (((hq j _ _ (h2 j) (hdB j))).trans
            (mul_le_mul_of_nonneg_left (hXθ j) hC10)) (abs_nonneg _)
      _ = Cμ * (C1 * X ^ θ) := by rw [← Finset.sum_mul]
      _ ≤ C1 * (1 + Cμ) * X ^ θ := by
          have : 0 ≤ C1 * X ^ θ := by positivity
          nlinarith
  | cast i =>
    simp only [gradmDeriv, Fin.lastCases_castSucc, snoc_castSucc]
    refine (hq i _ _ (hdB i) (hB i)).trans ?_
    have : 0 ≤ X ^ (-(γ i) + θ) := by positivity
    have h1 : C1 ≤ C1 * (1 + Cμ) := le_mul_of_one_le_right hC10 (by linarith)
    exact mul_le_mul_of_nonneg_right h1 this

/-- `r_N²(1 + cπ/h)^a → 0` for `0 ≤ a < d/2` (`r_N = h^{d/4}log(1/h)^{-3/2}`). -/
lemma pilotRateH_sq_mul_tendsto (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a < (d : ℝ) / 2) :
    Tendsto (fun N => pilotRateH D N ^ 2 * (1 + D.c * π / D.h N) ^ a) atTop (𝓝 0) := by
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hc0 : 0 < D.c := Mo.design.c_pos
  have hc : 0 < D.c * π := mul_pos hc0 Real.pi_pos
  have h0 : Tendsto D.h atTop (𝓝 0) := Mo.design.h_tendsto
  have hlim : Tendsto (fun N => D.h N ^ ((d : ℝ) / 2 - a) * (D.h N + D.c * π) ^ a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => D.h N ^ ((d : ℝ) / 2 - a)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 ((d : ℝ) / 2 - a) (Or.inr (by linarith))).tendsto).comp h0
      rwa [Real.zero_rpow (by linarith)] at this
    have h2 : Tendsto (fun N => (D.h N + D.c * π) ^ a) atTop (𝓝 ((0 + D.c * π) ^ a)) :=
      ((Real.continuousAt_rpow_const _ a (Or.inl (by linarith))).tendsto).comp (h0.add_const _)
    simpa using h1.mul h2
  have hlog : ∀ᶠ N in atTop, 1 ≤ Real.log (1 / D.h N) := by
    have : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
      have hh' : Tendsto D.h atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hh⟩
      exact (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh')).congr fun N => by simp [one_div]
    exact this.eventually_ge_atTop 1
  refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (by have := hh N; positivity) _)) ?_ hlim
  filter_upwards [hlog] with N hN
  have hhN := hh N
  have hL : Real.log (1 / D.h N) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hL0 : 0 ≤ Real.log (1 / D.h N) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hr2 : pilotRateH D N ^ 2 ≤ D.h N ^ ((d : ℝ) / 2) := by
    unfold pilotRateH
    rw [mul_pow]
    have e : (D.h N ^ ((d : ℝ) / 4)) ^ 2 = D.h N ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast hhN.le]; congr 1; push_cast; ring
    rw [e]
    have : (Real.log (1 / D.h N) ^ (-(3 / 2 : ℝ))) ^ 2 ≤ 1 := pow_le_one₀ hL0 hL
    have hp : 0 ≤ D.h N ^ ((d : ℝ) / 2) := by positivity
    nlinarith
  have e2 : D.h N ^ ((d : ℝ) / 2) * (1 + D.c * π / D.h N) ^ a =
      D.h N ^ ((d : ℝ) / 2 - a) * (D.h N + D.c * π) ^ a := by
    have : 1 + D.c * π / D.h N = (D.h N + D.c * π) / D.h N := by field_simp
    rw [this, Real.div_rpow (by linarith) hhN.le, Real.rpow_sub hhN]
    field_simp
  calc pilotRateH D N ^ 2 * (1 + D.c * π / D.h N) ^ a
      ≤ D.h N ^ ((d : ℝ) / 2) * (1 + D.c * π / D.h N) ^ a :=
        mul_le_mul_of_nonneg_right hr2 (by positivity)
    _ = _ := e2

end Microergodic.C5b
