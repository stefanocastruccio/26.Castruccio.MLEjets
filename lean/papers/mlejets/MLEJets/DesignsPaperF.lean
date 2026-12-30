import MLEJets.DesignsAssWrap

/-!
# Main-text `thm:designs` from the paper's assumptions (`ass:ellip`, `ass:score`, `ass:regjet`, `ass:design`)

* `AssUnifCurve`: the uniformity clause of `ass:regjet` ("for the minimax bound of Theorem `thm:designs`, the gradient
  bound and the bounds of (a) hold with the same constants at every parameter value in a neighbourhood of the truth"),
  on the submodel `θ₀ + xe_J`, `|x| ≤ δ₀`, which is all the proof of (iii) uses: `f_x` differentiable in `ω` with
  `|∂_{ω_k} log f_x| ≤ C/(1+|ω|)`; `|∂_J log f_x| ≤ Cw_J` (`w_J = w_{d/2}`); `|∂_J∂_J log f_x| ≤ Cw_J` (implied by
  the paper's `≤ Cw_Jw_J`, since `w_J ≤ 1`; this is all the proof of (iii) uses, and it also holds in the
  reparametrisation `a = αe^{x/α}` of the Lean Matérn model, where `Cw_Jw_J` fails);
  `f_x` even (`ass:ellip`: the spectral densities are even).
* `submodel_of_paper`: these and `ass:ellip` at the truth give every hypothesis of `gd-cor:minimax` on the submodel
  that `designs_iii_paper` asks for (`hUf`, `hUslow`, `hUbdd`, `hUA`), following the proof of `M-thm:designs`(iii):
  `|s_{x,J} - s_{0,J}| ≤ C|x|(1+|ω|)^{-d/2}` and `s_{x,J}² ≤ (A+η)|ω|^{-d}` for `|ω| ≥ ρ(η)`, `|x| ≤ δ(η)`.
* `designs_paper_F`: thm:designs (i)–(iii) from `ass:ellip`, `ass:score`(a), `ass:regjet` (with its uniformity clause
  for (iii)), the proviso of (ii) (lower order, not asymptotically confused: the normalised Gram condition) and
  `ass:design`; (iii) is stated for the full model ("whether or not the other terms are known"): the risk sup over
  all `u` with `‖u‖ ≤ M(log n)^{-1/2}` exceeds `c/log n`.

Kept as hypotheses (not consequences of the assumptions as the paper states them): the regularity of the curve
`x ↦ f_x(ω)` used by van Trees (`hFd`: derivative `Fd`, `hFdm`, `hFdc`, `hdom`, `hlip`; the paper: "the densities are
smooth in `x`"), which `designs_iii_paper` asks for at every `x ∈ ℝ`, and the identification of the two encodings of
the score at the truth (`hDs`: `DrE = s`, `hFds`: `Fd/f₀ = s_J`), both `∂_{θ} log f` at `θ₀`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 GaussianLean.Taper Metric

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Uniformity clause of `ass:regjet` on the submodel `θ₀ + xe_J`, `|x| ≤ δ₀`** (with `s_x = Fd/f_x = ∂_J log f_x`
and `S2 = ∂_x s_x = ∂_J∂_J log f_x`; `score2` is the paper's `|∂_J∂_J log f| ≤ Cw_Jw_J` weakened to `≤ Cw_J`). -/
structure AssUnifCurve (C : Bridge.P1CovData q N d) (J : Fin q) (Fd S2 : ℕ → ℝ → E → ℝ) (δ₀ : ℝ) : Prop where
  ωdiff : ∀ n x, |x| ≤ δ₀ → Differentiable ℝ (fCurve C J n x)
  logGrad : ∃ Cg, ∀ n x, |x| ≤ δ₀ → ∀ ω (k : Fin d),
    |fderiv ℝ (fun ξ => Real.log (fCurve C J n x ξ)) ω (EuclideanSpace.single k 1)| ≤ Cg / (1 + ‖ω‖)
  score : ∃ Cs, ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ Cs * wP ((d : ℝ) / 2) ω
  hasDeriv2 : ∀ n x, |x| ≤ δ₀ → ∀ ω, HasDerivAt (fun t => Fd n t ω / fCurve C J n t ω) (S2 n x ω) x
  score2 : ∃ C2, ∀ n x, |x| ≤ δ₀ → ∀ ω, |S2 n x ω| ≤ C2 * wP ((d : ℝ) / 2) ω
  even : ∀ n x, |x| ≤ δ₀ → ∀ ω, fCurve C J n x (-ω) = fCurve C J n x ω

lemma fCurve_zero (C : Bridge.P1CovData q N d) (J : Fin q) (n : ℕ) : fCurve C J n 0 = C.f0 := by
  show C.F n ((0 : ℝ) • Pi.single J 1) C.η0 = C.f0
  rw [zero_smul, C.F_zero]

lemma wP_le_rpow_neg {γ : ℝ} (hγ : 0 ≤ γ) {ω : E} (hω : 0 < ‖ω‖) : wP γ ω ≤ ‖ω‖ ^ (-γ) :=
  Real.rpow_le_rpow_of_nonpos hω (by linarith) (by linarith)

/-- **The hypotheses of `gd-cor:minimax` on the submodel from the paper's assumptions** (proof of `M-thm:designs`(iii)). -/
theorem submodel_of_paper (C : Bridge.P1CovData q N d) (J : Fin q) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {β : ℝ} (hE : AssEllipP d C.f0 β) {Fd S2 : ℕ → ℝ → E → ℝ}
    (hFd : ∀ n x ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hU : AssUnifCurve C J Fd S2 δ₀) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ n (ω : E), R ≤ ‖ω‖ → ‖ω‖ ^ d * (Fd n 0 ω / C.f0 ω) ^ 2 ≤ A + η) :
    (∃ Cf Mf : ℝ, ∀ n x, |x| ≤ δ₀ → DensityRatio (fCurve C J n x) Cf Mf) ∧
    (∀ R : ℝ, ∀ η > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω ζ : E, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      fCurve C J n x ω ≤ (1 + η) * fCurve C J n x (ω + ζ)) ∧
    (∃ B : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ B) ∧
    (∀ η > 0, ∃ δ > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ → ∀ ω : E, ρ ≤ ‖ω‖ →
      (Fd n x ω / fCurve C J n x ω) ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(d : ℝ))) := by
  obtain ⟨Cs, hCs⟩ := hU.score
  set Cs' := max Cs 0
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hsb : ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ Cs' := fun n x hx ω => by
    refine (hCs n x hx ω).trans ?_
    calc Cs * wP ((d : ℝ) / 2) ω ≤ Cs' * wP ((d : ℝ) / 2) ω :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
      _ ≤ Cs' * 1 := mul_le_mul_of_nonneg_left (wP_le_one hd2 ω) (le_max_right _ _)
      _ = Cs' := mul_one _
  have hmem : ∀ x, |x| ≤ δ₀ → x ∈ Icc (-δ₀) δ₀ := fun x hx => abs_le.1 hx
  have hIcc : ∀ x ∈ Icc (-δ₀) δ₀, |x| ≤ δ₀ := fun x hx => abs_le.2 hx
  refine ⟨?_, ?_, ⟨Cs', hsb⟩, ?_⟩
  · -- `f_x ≍ f₀` uniformly, then Peetre
    obtain ⟨c, Cu, hc, hb⟩ := hE.bounds
    set K := Cs' * δ₀
    have hlog : ∀ n x, |x| ≤ δ₀ → ∀ ω,
        |Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)| ≤ K := fun n x hx ω => by
      have hmv := (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => Real.log (fCurve C J n t ω)) (f' := fun t => Fd n t ω / fCurve C J n t ω)
        (fun t _ => ((hFd n t ω).log (hpos _ _ _ _).ne').hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact hsb n t (hIcc t ht) ω)
        (hmem 0 (by simp [hδ₀.le])) (hmem x hx)
      simp only [fCurve_zero, Real.norm_eq_abs, sub_zero] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hx (le_max_right _ _))
    have hrep : ∀ n x ω, fCurve C J n x ω =
        C.f0 ω * Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)) := fun n x ω => by
      rw [Real.exp_sub, Real.exp_log (hpos _ _ _ _), Real.exp_log (hE.pos ω), mul_div_cancel₀ _ (hE.pos ω).ne']
    have hβ : 0 ≤ 2 * β := by have := hE.beta; have : (0 : ℝ) ≤ d := by positivity
                              linarith
    refine ⟨Cu * Real.exp K / (c * Real.exp (-K)), 2 * β, fun n x hx => ⟨fun ω => hpos _ _ _ _,
      C.F_meas _ _ _, hβ, fun ω η => ?_⟩⟩
    refine peetre_upper (by positivity) hβ (fun ω => ?_) (fun ω => ?_) ω η
    · rw [hrep n x ω]
      have h1 := (abs_le.1 (hlog n x hx ω)).1
      have h2 : Real.exp (-K) ≤ Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)) :=
        Real.exp_le_exp.2 h1
      calc c * Real.exp (-K) * (1 + ‖ω‖) ^ (-(2 * β)) = c * (1 + ‖ω‖) ^ (-(2 * β)) * Real.exp (-K) := by ring
        _ ≤ C.f0 ω * Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)) :=
            mul_le_mul (hb ω).1 h2 (by positivity) (hE.pos ω).le
    · rw [hrep n x ω]
      have h1 := (abs_le.1 (hlog n x hx ω)).2
      have h2 : Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω)) ≤ Real.exp K :=
        Real.exp_le_exp.2 h1
      calc C.f0 ω * Real.exp (Real.log (fCurve C J n x ω) - Real.log (C.f0 ω))
          ≤ Cu * (1 + ‖ω‖) ^ (-(2 * β)) * Real.exp K := mul_le_mul (hb ω).2 h2 (by positivity)
            ((hE.pos ω).le.trans (hb ω).2)
        _ = Cu * Real.exp K * (1 + ‖ω‖) ^ (-(2 * β)) := by ring
  · intro R η hη
    obtain ⟨Cg, hCg⟩ := hU.logGrad
    obtain ⟨ρ, hρ⟩ := slow_of_logGrad_unif (d := d) Cg (R := max R 1) (by positivity) hη
    exact ⟨ρ, fun n x hx ω ζ hω hζ => hρ (fCurve C J n x) (hpos _ _ _) (hU.ωdiff n x hx) (hCg n x hx) ω ζ hω
      (hζ.trans (le_max_left _ _))⟩
  · intro η hη
    obtain ⟨C2, hC2⟩ := hU.score2
    set C2' := max C2 0 + 1
    have hC2' : 0 < C2' := by positivity
    obtain ⟨R₁, hR₁⟩ := hlim (η / 2) (by positivity)
    set a := Real.sqrt (A + η / 2)
    set b := Real.sqrt (A + η)
    have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    refine ⟨min δ₀ ((b - a) / C2'), lt_min hδ₀ (div_pos (by linarith) hC2'), max R₁ 1,
      fun n x hx ω hω => ?_⟩
    have hxδ₀ : |x| ≤ δ₀ := hx.trans (min_le_left _ _)
    have hxg : C2' * |x| ≤ b - a := by
      have := hx.trans (min_le_right _ _)
      rw [le_div_iff₀ hC2'] at this; linarith
    set r := ‖ω‖
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hω
    have hr0 : 0 < r := by linarith
    set t := r ^ ((d : ℝ) / 2)
    have ht0 : 0 < t := Real.rpow_pos_of_pos hr0 _
    have ht2 : t ^ 2 = r ^ d := by
      rw [← Real.rpow_natCast t, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r]; congr 1; push_cast; ring
    -- Lipschitz in `x` of the score
    set w := wP ((d : ℝ) / 2) ω
    have hw0 : 0 ≤ w := by unfold w wP; positivity
    have hw1 : w ≤ 1 := wP_le_one hd2 ω
    have hwt : w * t ≤ 1 := by
      have h := wP_le_rpow_neg hd2 hr0 (ω := ω)
      have : r ^ (-((d : ℝ) / 2)) * t = 1 := by
        rw [← Real.rpow_add hr0]; simp
      nlinarith
    have hlip : |Fd n x ω / fCurve C J n x ω - Fd n 0 ω / C.f0 ω| ≤ C2' * w * |x| := by
      have hmv := (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => Fd n t ω / fCurve C J n t ω) (f' := fun t => S2 n t ω) (C := C2' * w)
        (fun t ht => (hU.hasDeriv2 n t (hIcc t ht) ω).hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs]
          refine (hC2 n t (hIcc t ht) ω).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith [le_max_left C2 0]) hw0)
        (hmem 0 (by simp [hδ₀.le])) (hmem x hxδ₀)
      simp only [fCurve_zero, Real.norm_eq_abs, sub_zero] at hmv
      exact hmv
    set s0 := Fd n 0 ω / C.f0 ω
    set sx := Fd n x ω / fCurve C J n x ω
    have h0 : (t * s0) ^ 2 ≤ a ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, ht2]
      exact hR₁ n ω ((le_max_left _ _).trans hω)
    have h0' : |t * s0| ≤ a := abs_le_of_sq_le_sq' h0 (Real.sqrt_nonneg _) |>.elim
      (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)
    have hdiff : |t * sx - t * s0| ≤ b - a := by
      rw [← mul_sub, abs_mul, abs_of_pos ht0]
      calc t * |sx - s0| ≤ t * (C2' * w * |x|) := mul_le_mul_of_nonneg_left hlip ht0.le
        _ = C2' * |x| * (w * t) := by ring
        _ ≤ C2' * |x| * 1 := mul_le_mul_of_nonneg_left hwt (by positivity)
        _ ≤ b - a := by linarith
    have hbx : |t * sx| ≤ b := by
      have := abs_sub_abs_le_abs_sub (t * sx) (t * s0)
      linarith
    have hsq : (t * sx) ^ 2 ≤ A + η := by
      have := sq_le_sq' (abs_le.1 hbx).1 (abs_le.1 hbx).2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast, ← ht2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc sx ^ 2 * t ^ 2 = (t * sx) ^ 2 := by ring
      _ ≤ A + η := hsq

/-- `‖x e_J‖ = |x|` in `ℝ^q` (sup norm). -/
lemma norm_smul_single (J : Fin q) (x : ℝ) : ‖x • (Pi.single J 1 : Fin q → ℝ)‖ = |x| := by
  rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]

set_option maxHeartbeats 1000000 in
/-- **Main-text `thm:designs` (i)–(iii) from the paper's assumptions, on the concrete Part 1 model.**
Model assumptions: `ass:ellip` (`hE`), `ass:score`(a) and `ass:regjet` at the truth (`hS`), the proviso of (ii) at
the boundary order (`hlow`: the other terms are of lower order; `hgram`: they cannot be confused with `θ_J`
asymptotically), and for (iii) the uniformity clause of `ass:regjet` on the submodel (`hU`); the design clauses use
`ass:design`. (iii) is stated for the full model: sup over every `u ∈ ℝ^q` with `‖u‖ ≤ M(log n)^{-1/2}`. -/
theorem designs_paper_F (hd : 0 < d) (J : Fin q) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hγJ : γ J = (d : ℝ) / 2) (hlow : ∀ a, a ≠ J → γ a < (d : ℝ) / 2)
    (hgram : ∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin q // i ≠ J} → ℝ,
      cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set E), (∑ i, x i * (s i ω / bPaper s i K)) ^ 2)
    (hseven : ∀ b ω, s b (-ω) = s b ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (τ : Fin q) (hτ : ∀ ω, s τ ω = 1)
    -- (iii)
    {Fd S2 : ℕ → ℝ → E → ℝ}
    (hFd : ∀ n x ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hFdm : ∀ n x, Measurable (Fd n x)) (hFdc : ∀ n ω, Continuous fun x => Fd n x ω)
    (hdom : ∀ n x₀, ∃ ε > 0, ∃ B : E → ℝ, Integrable B ∧ ∀ x ∈ Metric.ball x₀ ε, ∀ ω, |Fd n x ω| ≤ B ω)
    (hlip : ∀ n x, ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |C.F n ((x + t) • Pi.single J 1) C.η0 ω - C.F n (x • Pi.single J 1) C.η0 ω| ≤ b ω * |t|)
    (hFds : ∀ n ω, Fd n 0 ω / C.f0 ω = s J ω)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hU : AssUnifCurve C J Fd S2 δ₀) :
    -- (i)
    (∀ n, (C.toCovData hx hpos DrE).info n C.η0 τ τ = (n : ℝ) / 2) ∧
    -- (ii), below the boundary order: every design
    (∀ b, b ≠ J → ∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n →
      (C.toCovData hx hpos DrE).info n C.η0 b b ≤ Cu * (n : ℝ) ^ (1 - 2 * γ b / d)) ∧
    -- (ii), below the boundary order: designs without large gaps
    (AssDesign D C.x → ∀ b, b ≠ J →
      Tendsto (fun n : ℕ => Real.log ((C.toCovData hx hpos DrE).info n C.η0 b b) / Real.log n) atTop
        (𝓝 (1 - 2 * γ b / d))) ∧
    -- (ii), boundary order
    (AssDesign D C.x →
      Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 J J / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d)) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J /
        Real.log n) atTop (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d))) ∧
    -- (iii), on the submodel `θ₀ + xe_J`
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 1 / ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n (x • Pi.single J 1) C.η0))) ∧
    -- (iii), the full model ("whether or not the other terms are known")
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 1 / ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ u : Fin q → ℝ, ‖u‖ ≤ M / √(Real.log n) ∧
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - (θ0 + u J)) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n u C.η0))) := by
  have hB := boundaryScoreAss_of_paper hd J hS hγJ hlow hgram
  obtain ⟨Cg, hCg⟩ := hS.logGrad
  have hDen := boundaryDensityAss_of_paper hE hS.f_diff hCg
  have hA := hS.A_pos J
  have hlim : ∀ η > 0, ∃ R : ℝ, ∀ n (ω : E), R ≤ ‖ω‖ → ‖ω‖ ^ d * (Fd n 0 ω / C.f0 ω) ^ 2 ≤ Acoef J + η :=
    fun η hη => by
      obtain ⟨R, hR⟩ := hB.limJ η hη
      exact ⟨R, fun n ω hω => by rw [hFds]; linarith [(abs_le.1 (hR ω hω)).2]⟩
  obtain ⟨⟨Cf, Mf, hUf⟩, hUslow, hUbdd, hUA⟩ := submodel_of_paper C J hpos hE hFd hδ₀ hU hA hlim
  have h := designs_paper hd J hB hA hseven C hDen hE.even hx hpos hdrm hdri hDs hD hfr hvol hKn hxD τ hτ
    hFd hFdm hFdc hdom hlip hδ₀ hUf hU.even hUslow hUbdd hUA
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun θhat hT θ0 c hc => ?_⟩
  filter_upwards [h.2.2.2.2 θhat hT θ0 c hc] with M hM
  filter_upwards [hM] with n hn
  obtain ⟨x, hxI, hlt⟩ := hn
  refine ⟨x • Pi.single J 1, by rw [norm_smul_single]; exact abs_le.2 hxI, ?_⟩
  have hJ : (x • (Pi.single J 1 : Fin q → ℝ)) J = x := by simp
  simp_rw [hJ, ← sub_sub]
  exact hlt

end MLEJets.Part1Lower
