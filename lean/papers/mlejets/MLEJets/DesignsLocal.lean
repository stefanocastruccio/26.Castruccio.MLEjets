import MLEJets.DesignsPaperF

/-!
# `thm:designs`(iii) with the van Trees regularity only near the truth

`designs_iii_paper` asks for the regularity of the curve `x ↦ f_{θ₀+xe_J}` used by van Trees (derivative `Fd`,
measurability, continuity in `x`, domination, local Lipschitz bound) at every `x ∈ ℝ`. `ass:score`(a) gives
`log f` twice continuously differentiable only on a neighbourhood `U` of `θ₀`. Here the curve is reparametrised by a
`C^∞` map `φ` with values in `(-δ₀, δ₀)` and `φ = id` on `[-δ₀/2, δ₀/2]`; `designs_iii_paper` applies to the
reparametrised data, and the conclusion transfers since the minimax window `|x| ≤ M(log n)^{-1/2}` eventually lies
where `φ = id`.

* `LocalReparam`, `exists_localReparam` (general);
* `reparamData`: the Part 1 data with `F_u` replaced by `F_{u + (φ(u_J) - u_J)e_J}`;
* **`designs_iii_local`**: `designs_iii_paper` with `hFd` only for `|x| ≤ δ₀`, `Fd x` measurable for `|x| ≤ δ₀`,
  continuous in `x` on `[-δ₀, δ₀]`, dominated there by one integrable function; no Lipschitz hypothesis (it follows).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 GaussianLean.Taper Metric

/-- A `C¹` map `φ : ℝ → [-δ, δ]` equal to the identity on `[-δ/2, δ/2]`, with bounded derivative. -/
structure LocalReparam (δ : ℝ) where
  φ : ℝ → ℝ
  diff : ContDiff ℝ 1 φ
  id_near : ∀ x, |x| ≤ δ / 2 → φ x = x
  bdd : ∀ x, |φ x| ≤ δ
  dbdd : ∃ L, 0 ≤ L ∧ ∀ x, |deriv φ x| ≤ L

namespace LocalReparam

variable {δ : ℝ} (R : LocalReparam δ)

lemma differentiable : Differentiable ℝ R.φ := R.diff.differentiable one_ne_zero

lemma hasDerivAt (x : ℝ) : HasDerivAt R.φ (deriv R.φ x) x := (R.differentiable x).hasDerivAt

lemma continuous_deriv : Continuous (deriv R.φ) := R.diff.continuous_deriv le_rfl

lemma mem_Icc (x : ℝ) : R.φ x ∈ Icc (-δ) δ := abs_le.1 (R.bdd x)

lemma zero : R.φ 0 = 0 := R.id_near 0 (by
  have := (abs_nonneg (R.φ 1)).trans (R.bdd 1); rw [abs_zero]; linarith)

lemma deriv_near {x : ℝ} (hx : |x| < δ / 2) : deriv R.φ x = 1 := by
  have hU : {y : ℝ | |y| < δ / 2} ∈ 𝓝 x := (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  have h : R.φ =ᶠ[𝓝 x] id := Filter.eventually_of_mem hU fun y hy => R.id_near y (le_of_lt hy)
  rw [h.deriv_eq, deriv_id]

lemma lip : ∃ L, 0 ≤ L ∧ ∀ x y, |R.φ x - R.φ y| ≤ L * |x - y| := by
  obtain ⟨L, hL, hb⟩ := R.dbdd
  refine ⟨L, hL, fun x y => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (f := R.φ)
    (fun z _ => R.differentiable z) (fun z _ => by rw [Real.norm_eq_abs]; exact hb z) convex_univ
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

end LocalReparam

/-- `φ(x) = x·χ(x)`, `χ` a smooth bump equal to `1` on `[-δ/2, δ/2]` and supported in `(-δ, δ)`. -/
theorem exists_localReparam {δ : ℝ} (hδ : 0 < δ) : Nonempty (LocalReparam δ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hcd : ContDiff ℝ 1 (fun x : ℝ => x * b x) := contDiff_id.mul b.contDiff
  have hcs : HasCompactSupport (fun x : ℝ => x * b x) :=
    HasCompactSupport.mul_left (f := fun x : ℝ => x) b.hasCompactSupport
  obtain ⟨L, hL⟩ := (hcd.continuous_deriv le_rfl).bounded_above_of_compact_support hcs.deriv
  refine ⟨⟨fun x => x * b x, hcd, fun x hx => ?_, fun x => ?_, ⟨max L 0, le_max_right _ _, fun x => ?_⟩⟩⟩
  · show x * b x = x
    rw [b.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hx), mul_one]
  · show |x * b x| ≤ δ
    by_cases h0 : b x = 0
    · rw [h0, mul_zero, abs_zero]; exact hδ.le
    · have hx : x ∈ Function.support b := h0
      rw [b.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
      rw [abs_mul, abs_of_nonneg b.nonneg]
      calc |x| * b x ≤ |x| * 1 := mul_le_mul_of_nonneg_left b.le_one (abs_nonneg _)
        _ ≤ δ := by rw [mul_one]; exact hx.le
  · rw [← Real.norm_eq_abs]; exact (hL x).trans (le_max_left _ _)

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma smul_single_reparam (J : Fin q) (φ : ℝ → ℝ) (t : ℝ) :
    t • (Pi.single J 1 : Fin q → ℝ) + (φ ((t • (Pi.single J 1 : Fin q → ℝ)) J) -
      (t • (Pi.single J 1 : Fin q → ℝ)) J) • (Pi.single J 1 : Fin q → ℝ) = φ t • Pi.single J 1 := by
  have : (t • (Pi.single J 1 : Fin q → ℝ)) J = t := by simp
  rw [this, ← add_smul, add_sub_cancel]

/-- The Part 1 data with the `J`-th coordinate reparametrised by `φ` (`φ 0 = 0`):
`F'_u = F_{u + (φ(u_J) - u_J)e_J}`, so that `F'_{te_J} = F_{φ(t)e_J}`. -/
def reparamData (C : Bridge.P1CovData q N d) (J : Fin q) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    Bridge.P1CovData q N d where
  K := C.K
  x := C.x
  η0 := C.η0
  F n u η := C.F n (u + (φ (u J) - u J) • Pi.single J 1) η
  f0 := C.f0
  F_zero n := by
    show C.F n (0 + (φ ((0 : Fin q → ℝ) J) - (0 : Fin q → ℝ) J) • Pi.single J 1) C.η0 = C.f0
    simp only [Pi.zero_apply, hφ, sub_self, zero_smul, add_zero]
    exact C.F_zero n
  f0_pos := C.f0_pos
  f0_meas := C.f0_meas
  F_int n _ η := C.F_int n _ η
  F_meas n _ η := C.F_meas n _ η

lemma reparam_curve (C : Bridge.P1CovData q N d) (J : Fin q) (φ : ℝ → ℝ) (hφ : φ 0 = 0) (n : ℕ) (t : ℝ) :
    (reparamData C J φ hφ).F n (t • Pi.single J 1) C.η0 = C.F n (φ t • Pi.single J 1) C.η0 := by
  show C.F n (_ + _) C.η0 = _
  rw [smul_single_reparam]

lemma reparam_Sig (C : Bridge.P1CovData q N d) (J : Fin q) (φ : ℝ → ℝ) (hφ : φ 0 = 0) (n : ℕ) (t : ℝ) :
    (reparamData C J φ hφ).Sig n (t • Pi.single J 1) (reparamData C J φ hφ).η0 =
      C.Sig n (φ t • Pi.single J 1) C.η0 := by
  show specCov volume (C.x n) ((reparamData C J φ hφ).F n (t • Pi.single J 1) C.η0) = _
  rw [reparam_curve]; rfl

set_option maxHeartbeats 1000000 in
/-- **`thm:designs`(iii) with the van Trees regularity of the curve only on `|x| ≤ δ₀`**: `designs_iii_paper` with
`hFd` (the derivative `Fd`), measurability of `Fd x` and domination `|Fd x| ≤ B` for `|x| ≤ δ₀`, continuity of
`x ↦ Fd x ω` on `[-δ₀, δ₀]`; the Lipschitz bound is derived (mean value theorem). -/
theorem designs_iii_local (hd : 0 < d) (J : Fin q) {A : ℝ} (hA : 0 < A)
    (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    {Fd : ℕ → ℝ → E → ℝ} {δ₀ Cf Mf : ℝ} (hδ₀ : 0 < δ₀)
    (hFd : ∀ n x, |x| ≤ δ₀ → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x)
    (hFdm : ∀ n x, |x| ≤ δ₀ → Measurable (Fd n x))
    (hFdc : ∀ n ω, ContinuousOn (fun x => Fd n x ω) (Icc (-δ₀) δ₀))
    (hdom : ∀ n, ∃ B : E → ℝ, Integrable B ∧ ∀ x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω| ≤ B ω)
    (hUf : ∀ n x, |x| ≤ δ₀ → DensityRatio (fCurve C J n x) Cf Mf)
    (hUeven : ∀ n x, |x| ≤ δ₀ → ∀ ω, fCurve C J n x (-ω) = fCurve C J n x ω)
    (hUslow : ∀ R : ℝ, ∀ η > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω ζ : E, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      fCurve C J n x ω ≤ (1 + η) * fCurve C J n x (ω + ζ))
    (hUbdd : ∃ B : ℝ, ∀ n x, |x| ≤ δ₀ → ∀ ω, |Fd n x ω / fCurve C J n x ω| ≤ B)
    (hUA : ∀ η > 0, ∃ δ > 0, ∃ ρ : ℝ, ∀ n x, |x| ≤ δ → ∀ ω : E, ρ ≤ ‖ω‖ →
      (Fd n x ω / fCurve C J n x ω) ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(d : ℝ)))
    {θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ} (hT : ∀ n, Measurable (θhat n)) (θ0 : ℝ)
    {c : ℝ} (hc : c < 1 / ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d))) :
    ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
        ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
          ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
            (C.Sig n (x • Pi.single J 1) C.η0)) := by
  obtain ⟨R⟩ := exists_localReparam hδ₀
  set C' := reparamData C J R.φ R.zero with hC'
  set Fd' : ℕ → ℝ → E → ℝ := fun n x ω => Fd n (R.φ x) ω * deriv R.φ x with hFd'
  have hcurve : ∀ n t, fCurve C' J n t = fCurve C J n (R.φ t) := fun n t =>
    reparam_curve C J R.φ R.zero n t
  have h4 : ∀ x : ℝ, |x| ≤ δ₀ / 4 → |x| ≤ δ₀ := fun x hx => by linarith
  have hnear : ∀ n x, |x| ≤ δ₀ / 4 → fCurve C' J n x = fCurve C J n x := fun n x hx => by
    rw [hcurve, R.id_near x (by linarith)]
  have hFdnear : ∀ n x, |x| ≤ δ₀ / 4 → Fd' n x = Fd n x := fun n x hx => by
    funext ω
    simp only [hFd', R.id_near x (by linarith), R.deriv_near (show |x| < δ₀ / 2 by linarith), mul_one]
  obtain ⟨L, hL, hLb⟩ := R.dbdd
  obtain ⟨Ll, hLl, hLll⟩ := R.lip
  have hFd'd : ∀ n x ω, HasDerivAt (fun t => C'.F n (t • Pi.single J 1) C'.η0 ω) (Fd' n x ω) x := by
    intro n x ω
    have e : (fun t => C'.F n (t • Pi.single J 1) C'.η0 ω) =
        (fun t => C.F n (t • Pi.single J 1) C.η0 ω) ∘ R.φ := funext fun t =>
      congrFun (reparam_curve C J R.φ R.zero n t) ω
    rw [e]
    exact (hFd n (R.φ x) (R.bdd x) ω).comp x (R.hasDerivAt x)
  have h := designs_iii_paper hd J hA C' hx (fun n u η ω => hpos n _ η ω) hD hvol hKn hxD hFd'd
    (fun n x => (hFdm n _ (R.bdd x)).mul_const _)
    (fun n ω => ((hFdc n ω).comp_continuous R.differentiable.continuous R.mem_Icc).mul R.continuous_deriv)
    (fun n x₀ => by
      obtain ⟨B, hB, hBb⟩ := hdom n
      refine ⟨1, one_pos, fun ω => B ω * L, hB.mul_const L, fun x _ ω => ?_⟩
      rw [abs_mul]
      exact mul_le_mul (hBb _ (R.bdd x) ω) (hLb x) (abs_nonneg _)
        ((abs_nonneg _).trans (hBb _ (R.bdd x) ω)))
    (fun n x => by
      obtain ⟨B, hB, hBb⟩ := hdom n
      refine ⟨1, one_pos, fun ω => B ω * Ll, hB.mul_const Ll, fun ω t _ => ?_⟩
      have e1 : C'.F n ((x + t) • Pi.single J 1) C'.η0 ω = C.F n (R.φ (x + t) • Pi.single J 1) C.η0 ω :=
        congrFun (reparam_curve C J R.φ R.zero n (x + t)) ω
      have e2 : C'.F n (x • Pi.single J 1) C'.η0 ω = C.F n (R.φ x • Pi.single J 1) C.η0 ω :=
        congrFun (reparam_curve C J R.φ R.zero n x) ω
      rw [e1, e2]
      have hB0 : 0 ≤ B ω := (abs_nonneg _).trans (hBb 0 (by rw [abs_zero]; exact hδ₀.le) ω)
      have hmv := (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun y => C.F n (y • Pi.single J 1) C.η0 ω) (f' := fun y => Fd n y ω) (C := B ω)
        (fun y hy => (hFd n y (abs_le.2 hy) ω).hasDerivWithinAt)
        (fun y hy => by rw [Real.norm_eq_abs]; exact hBb y (abs_le.2 hy) ω) (R.mem_Icc x) (R.mem_Icc (x + t))
      simp only [Real.norm_eq_abs] at hmv
      calc _ ≤ B ω * |R.φ (x + t) - R.φ x| := hmv
        _ ≤ B ω * (Ll * |x + t - x|) := mul_le_mul_of_nonneg_left (hLll _ _) hB0
        _ = B ω * Ll * |t| := by rw [add_sub_cancel_left]; ring)
    (show (0 : ℝ) < δ₀ / 4 by positivity)
    (fun n x hx => by rw [hnear n x hx]; exact hUf n x (h4 x hx))
    (fun n x hx ω => by rw [hnear n x hx]; exact hUeven n x (h4 x hx) ω)
    (fun R' η hη => by
      obtain ⟨ρ, hρ⟩ := hUslow R' η hη
      exact ⟨ρ, fun n x hx ω ζ h1 h2 => by rw [hnear n x hx]; exact hρ n x (h4 x hx) ω ζ h1 h2⟩)
    (by
      obtain ⟨B, hB⟩ := hUbdd
      exact ⟨B, fun n x hx ω => by rw [hnear n x hx, hFdnear n x hx]; exact hB n x (h4 x hx) ω⟩)
    (fun η hη => by
      obtain ⟨δ, hδ, ρ, hρ⟩ := hUA η hη
      refine ⟨min δ (δ₀ / 4), lt_min hδ (by positivity), ρ, fun n x hx ω hω => ?_⟩
      have hx4 : |x| ≤ δ₀ / 4 := hx.trans (min_le_right _ _)
      rw [hnear n x hx4, hFdnear n x hx4]
      exact hρ n x (hx.trans (min_le_left _ _)) ω hω)
    hT θ0 hc
  have hrate : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_ge_atTop 0] with M hM hM0
  filter_upwards [hM, hrate.eventually_ge_atTop ((4 * M / δ₀) ^ 2)] with n hn hlog
  obtain ⟨x, hxI, hlt⟩ := hn
  refine ⟨x, hxI, ?_⟩
  have hs : 4 * M / δ₀ ≤ √(Real.log n) := Real.le_sqrt_of_sq_le hlog
  have hMs : M / √(Real.log n) ≤ δ₀ / 4 := by
    rcases (Real.sqrt_nonneg (Real.log n)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; positivity
    · rw [div_le_iff₀ h0]
      rw [div_le_iff₀ hδ₀] at hs
      linarith
  have hx4 : |x| ≤ δ₀ / 4 := (abs_le.2 ⟨by linarith [hxI.1], hxI.2⟩).trans hMs
  have e : C'.Sig n (x • Pi.single J 1) C'.η0 = C.Sig n (x • Pi.single J 1) C.η0 := by
    rw [reparam_Sig, R.id_near x (by linarith)]
  rw [e] at hlt
  exact hlt

end MLEJets.Part1Lower
