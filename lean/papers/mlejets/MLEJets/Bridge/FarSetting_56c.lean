import MLEJets.FarBracketsGrid
import MLEJets.QuFarFR1
import MLEJets.NlBracketsCube
import GaussianLean.Densities.LoewnerBrackets

/-!
# The setting of `sec:far-brackets` (supp/tool_far.tex) and the folding of a bracket weight

* `FarSetting`: the standing assumptions of `sec:far-brackets` ("Throughout, on `𝒫'` ...") for a parametric family of
  spectral densities on `ℝ^d` with Euclidean norm; `noise = some a` means that the coordinate `a` of the parameter is the
  noise variance (on which `f_p` does not depend), `noise = none` that there is no noise.
* `br f p_Q a`: `f_{p_Q} exp{a(1+log(1+|ω|))}`, so `f^±_Q = br f p_Q (±C₄ρ)`, `C₄ = qC/2` (`C4`);
  `SigP`: `Σ_p = Σ[f_p, σ²]`; `SigBr`: `Σ[f^±_Q, s²_±]`.
* `foldEu`: the folding `g_h(ω) = ∑_{q ∈ ℤ^d} g(ω + 2πq/h)` in Euclidean coordinates.
* `foldEu_weight_le`: `(g e^{bX})_h ≤ e^{K b log(1/h)} g_h`, `X = 1 + log(1+|ω|)`, uniformly in `g` and in its exponent.
* `specCov_grid_le`: folded order gives the matrix order on grids, for `specCov`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean

namespace MLEJets.Far56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The standing assumptions of `sec:far-brackets`** on `𝒫' ⊆ ℝ^q` (open, convex); `iβ` is the smoothness
coordinate, `noise` the noise-variance coordinate, if any. -/
structure FarSetting {q : ℕ} (iβ : Fin q) (noise : Option (Fin q)) (P' : Set (Fin q → ℝ))
    (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (βlo βhi c C : ℝ) : Prop where
  isOpen : IsOpen P'
  convex : Convex ℝ P'
  βlo_gt : (d : ℝ) / 2 < βlo
  range : ∀ p ∈ P', βlo ≤ p iβ ∧ p iβ ≤ βhi
  even : ∀ p ∈ P', ∀ ω, f p (-ω) = f p ω
  cont : ∀ p ∈ P', Continuous (f p)
  lower : ∀ p ∈ P', ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * p iβ)) ≤ f p ω
  upper : ∀ p ∈ P', ∀ ω, f p ω ≤ C * (1 + ‖ω‖) ^ (-(2 * p iβ))
  c1 : ∀ p ∈ P', ∀ ω, ω ≠ 0 → ContDiffAt ℝ 1 (f p) ω
  grad : ∀ p ∈ P', ∀ ω, ω ≠ 0 → ‖fderiv ℝ (fun x => Real.log (f p x)) ω‖ ≤ C * (1 + ‖ω‖)⁻¹
  diff : ∀ ω, ∀ p ∈ P', DifferentiableAt ℝ (fun p => Real.log (f p ω)) p
  score : ∀ ω, ∀ p ∈ P', ∀ a, noise ≠ some a →
    |fderiv ℝ (fun p => Real.log (f p ω)) p (Pi.single a 1)| ≤ C * (1 + Real.log (1 + ‖ω‖))
  noise_ne : noise ≠ some iβ
  noise_indep : ∀ ω, ∀ p ∈ P', ∀ a, noise = some a → fderiv ℝ (fun p => Real.log (f p ω)) p (Pi.single a 1) = 0

/-- `C₄`: the constant of the log-score bounds times `q/2`. -/
def C4 (q : ℕ) (C : ℝ) : ℝ := q * C / 2

/-- `f_{p_Q} exp{a(1+log(1+|ω|))}`. -/
def br {q : ℕ} (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (pQ : Fin q → ℝ) (a : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ := fun ω => f pQ ω * Real.exp (a * (1 + Real.log (1 + ‖ω‖)))

/-- The noise variance at `p` (`0` without noise). -/
def nvar {q : ℕ} (noise : Option (Fin q)) (p : Fin q → ℝ) : ℝ := noise.elim 0 p

/-- `s²_± = σ²_Q ± ρ` with noise (`r = ±ρ`), `0` without. -/
def sBr {q : ℕ} (noise : Option (Fin q)) (pQ : Fin q → ℝ) (r : ℝ) : ℝ := noise.elim 0 fun a => pQ a + r

/-- `Σ_p = Σ[f_p, σ²]` on the design `t`. -/
def SigP {q n : ℕ} (noise : Option (Fin q)) (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (p : Fin q → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  specCov volume t (f p) + nvar noise p • 1

/-- `Σ^±_Q = Σ[f^±_Q, s²_±]`, `a = ±C₄ρ`, `r = ±ρ`. -/
def SigBr {q n : ℕ} (noise : Option (Fin q)) (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (pQ : Fin q → ℝ) (a r : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  specCov volume t (br f pQ a) + sBr noise pQ r • 1

/-- The folding `g_h(ω) = ∑_{q ∈ ℤ^d} g(ω + 2πq/h)`. -/
def foldEu (h : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' q : Fin d → ℤ, g (ω + WithLp.toLp 2 ((2 * π / h) • intVec q))

/-! ### Elementary facts on the brackets -/

lemma brW_nonneg' (ω : E) : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
  have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith

lemma continuous_weight (a : ℝ) : Continuous fun ω : E => Real.exp (a * (1 + Real.log (1 + ‖ω‖))) := by
  refine (continuous_const.mul (continuous_const.add (Continuous.log (continuous_const.add continuous_norm)
    fun ω => ?_))).rexp
  exact ne_of_gt (by have := norm_nonneg ω; show 0 < 1 + ‖ω‖; linarith)

/-- `e^{a(1+log(1+|ω|))} = e^a (1+|ω|)^a`. -/
lemma weight_eq (a : ℝ) (ω : E) : Real.exp (a * (1 + Real.log (1 + ‖ω‖))) = Real.exp a * (1 + ‖ω‖) ^ a :=
  exp_mul_one_add_log a ‖ω‖ (norm_nonneg ω)

section Fam
variable {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P' : Set (Fin q → ℝ)}
  {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ}

lemma FarSetting.pos (S : FarSetting iβ noise P' f βlo βhi c C) (hc : 0 < c) {p : Fin q → ℝ} (hp : p ∈ P') (ω : E) :
    0 < f p ω := lt_of_lt_of_le (by positivity) (S.lower p hp ω)

lemma C4_pos (iβ : Fin q) (hC : 0 < C) : 0 < C4 q C := by
  have : (0 : ℝ) < q := by exact_mod_cast (Fin.pos iβ)
  unfold C4; positivity

/-- The two-sided bound of a bracket: smoothness `β_Q - a/2`. -/
lemma FarSetting.br_twoSided (S : FarSetting iβ noise P' f βlo βhi c C) (hc : 0 < c) (hC : 0 < C) {p : Fin q → ℝ}
    (hp : p ∈ P') {a : ℝ} (ha : |a| ≤ 1) (ω : E) :
    c * exp (-1) * (1 + ‖ω‖) ^ (-(2 * (p iβ - a / 2))) ≤ br f p a ω ∧
      br f p a ω ≤ C * exp 1 * (1 + ‖ω‖) ^ (-(2 * (p iβ - a / 2))) := by
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have e : (1 + ‖ω‖) ^ (-(2 * (p iβ - a / 2))) = (1 + ‖ω‖) ^ (-(2 * p iβ)) * (1 + ‖ω‖) ^ a := by
    rw [← rpow_add h1]; ring_nf
  have hpa : 0 < (1 + ‖ω‖) ^ a := by positivity
  have hpb : 0 < (1 + ‖ω‖) ^ (-(2 * p iβ)) := by positivity
  rw [br, weight_eq, e]
  constructor
  · calc _ = (c * (1 + ‖ω‖) ^ (-(2 * p iβ))) * (exp (-1) * (1 + ‖ω‖) ^ a) := by ring
      _ ≤ _ := by
        have := S.lower p hp ω
        have := S.pos hc hp ω
        gcongr
  · calc _ ≤ (C * (1 + ‖ω‖) ^ (-(2 * p iβ))) * (exp 1 * (1 + ‖ω‖) ^ a) := by
          have := S.upper p hp ω
          gcongr
      _ = _ := by ring

lemma FarSetting.br_pos (S : FarSetting iβ noise P' f βlo βhi c C) (hc : 0 < c) {p : Fin q → ℝ} (hp : p ∈ P') (a : ℝ)
    (ω : E) : 0 < br f p a ω := mul_pos (S.pos hc hp ω) (exp_pos _)

lemma FarSetting.br_cont (S : FarSetting iβ noise P' f βlo βhi c C) {p : Fin q → ℝ} (hp : p ∈ P') (a : ℝ) :
    Continuous (br f p a) := (S.cont p hp).mul (continuous_weight a)

/-- Integrability from the power bound. -/
lemma integrable_of_power {g : EuclideanSpace ℝ (Fin d) → ℝ} {K r : ℝ} (hg : Continuous g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgK : ∀ ω, g ω ≤ K * (1 + ‖ω‖) ^ (-r)) (hr : (d : ℝ) < r) : Integrable g := by
  refine Integrable.mono' ((integrable_one_add_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (by simpa using hr)).const_mul K) hg.aestronglyMeasurable (Filter.Eventually.of_forall fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 η)]; exact hgK η

lemma FarSetting.br_integrable (S : FarSetting iβ noise P' f βlo βhi c C) (hc : 0 < c) (hC : 0 < C) {p : Fin q → ℝ}
    (hp : p ∈ P') {a : ℝ} (ha : |a| ≤ 1) (hag : a < 2 * βlo - d) : Integrable (br f p a) :=
  integrable_of_power (S.br_cont hp a) (fun ω => (S.br_pos hc hp a ω).le)
    (fun ω => (S.br_twoSided hc hC hp ha ω).2) (by have := (S.range p hp).1; linarith)

lemma br_zero (p : Fin q → ℝ) : br f p 0 = f p := by funext ω; simp [br]

lemma FarSetting.integrable (S : FarSetting iβ noise P' f βlo βhi c C) (hc : 0 < c) (hC : 0 < C) {p : Fin q → ℝ}
    (hp : p ∈ P') : Integrable (f p) := by
  rw [← br_zero (f := f) p]
  exact S.br_integrable hc hC hp (by simp) (by have := S.βlo_gt; linarith)

/-- **Pointwise brackets** on the cube (`lem:far-brackets`(i)). -/
lemma FarSetting.br_le (S : FarSetting iβ noise P' f βlo βhi c C) (hc : 0 < c) (hC : 0 < C) {pQ p : Fin q → ℝ}
    {ρ : ℝ} (hpQ : pQ ∈ P') (hp : p ∈ P') (hρ : ‖p - pQ‖ ≤ ρ / 2) (ω : E) :
    br f pQ (-(C4 q C * ρ)) ω ≤ f p ω ∧ f p ω ≤ br f pQ (C4 q C * ρ) ω := by
  -- the partial derivatives are bounded for every coordinate, the noise one being zero
  have hX := brW_nonneg' ω
  have hsc : ∀ x ∈ P', ∀ a, |fderiv ℝ (fun p => Real.log (f p ω)) x (Pi.single a 1)| ≤
      C * (1 + Real.log (1 + ‖ω‖)) := by
    intro x hx a
    by_cases h : noise = some a
    · rw [S.noise_indep ω x hx a h, abs_zero]; positivity
    · exact S.score ω x hx a h
  have h := abs_sub_le_of_partial_bound S.convex
    (F := fun p => Real.log (f p ω)) (F' := fun x => fderiv ℝ (fun p => Real.log (f p ω)) x)
    (fun x hx => (S.diff ω x hx).hasFDerivAt.hasFDerivWithinAt) (mul_nonneg hC.le hX) hsc hp hpQ hρ
  have e : q * (C * (1 + Real.log (1 + ‖ω‖))) / 2 * ρ = C4 q C * ρ * (1 + Real.log (1 + ‖ω‖)) := by
    unfold C4; ring
  rw [e] at h
  have := bracket_of_abs_log_sub_le (S.pos hc hp ω) (S.pos hc hpQ ω) h
  simpa only [br, neg_mul] using this

end Fam

/-! ### Folding -/

lemma foldEu_eq (h : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (ω : E) :
    foldEu h g ω = foldSum h (fun η => g (WithLp.toLp 2 η)) (WithLp.ofLp ω) := rfl

/-- `|η|_∞ ≤ |η|₂` and `1 + |η|₂ ≤ (1+√d)(1+|η|_∞)`. -/
lemma norm_compare (η : Fin d → ℝ) :
    ‖η‖ ≤ ‖WithLp.toLp 2 η‖ ∧ 1 + ‖WithLp.toLp 2 η‖ ≤ (1 + √(d : ℝ)) * (1 + ‖η‖) := by
  have h1 : ‖η‖ ≤ ‖WithLp.toLp 2 η‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    exact PiLp.norm_apply_le (WithLp.toLp 2 η) i
  have h2 : ‖WithLp.toLp 2 η‖ ≤ √(d : ℝ) * ‖η‖ := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i, ‖(WithLp.toLp 2 η) i‖ ^ 2 ≤ ∑ _i : Fin d, ‖η‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm η i) 2
      _ = _ := by simp
  refine ⟨h1, ?_⟩
  have := Real.sqrt_nonneg (d : ℝ)
  nlinarith [norm_nonneg η]

/-- A bound of `foldBrD`, uniform for `s ∈ [slo, shi]`. -/
def foldBrDu (c C slo shi η₀ ε₀ : ℝ) (d : ℕ) : ℝ :=
  C * (1 + π) ^ shi * (3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 *
    ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(slo - η₀ - 2 * ε₀))) / c

lemma foldBrD_le {c C s slo shi η₀ ε₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (h1 : slo ≤ s) (h2 : s ≤ shi) (hs0 : 0 ≤ s)
    (hε : 0 < ε₀) (hd : (d : ℝ) < slo - η₀ - 2 * ε₀) : foldBrD c C s η₀ ε₀ d ≤ foldBrDu c C slo shi η₀ ε₀ d := by
  unfold foldBrD foldBrDu
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have a1 : π ^ (-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hπ (by linarith)
  have a2 : (1 + π) ^ s ≤ (1 + π) ^ shi := rpow_le_rpow_of_exponent_le (by linarith) h2
  have hS1 := summable_norm_intVec_rpow (d := d) hd
  have hd' : (d : ℝ) < s - η₀ - 2 * ε₀ := by linarith
  have hS2 := summable_norm_intVec_rpow (d := d) hd'
  have a3 : ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - η₀ - 2 * ε₀)) ≤
      ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(slo - η₀ - 2 * ε₀)) := by
    refine hS2.tsum_le_tsum (fun q => ?_) hS1
    rcases eq_or_ne q 0 with rfl | hq
    · rw [intVec_zero, norm_zero, zero_rpow (by linarith), zero_rpow (by linarith)]
    · exact rpow_le_rpow_of_exponent_le (one_le_norm_intVec hq) (by linarith)
  have a4 := tsum_intVec_rpow_nonneg (d := d) (-(s - η₀ - 2 * ε₀))
  have hπ0 := pi_pos
  calc _ ≤ C * 1 * (1 + π) ^ shi * (3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 *
        ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(slo - η₀ - 2 * ε₀))) / c := by gcongr
    _ = _ := by ring

/-- **Folding a bracket weight, Euclidean norm, uniform in the exponent.** -/
theorem foldEu_weight_le {c C slo shi : ℝ} (hc : 0 < c) (hC : 0 < C) (hslo : (d : ℝ) < slo) :
    ∃ K > (0 : ℝ), ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ), slo ≤ s → s ≤ shi →
      (∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) → (∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s)) →
      ∀ b, 0 ≤ b → b ≤ (slo - d) / 4 → ∀ h : ℝ, 0 < h → 1 ≤ Real.log (1 / h) → ∀ ω,
        foldEu h g ω ≤ foldEu h (fun ω => g ω * Real.exp (b * (1 + Real.log (1 + ‖ω‖)))) ω ∧
        foldEu h (fun ω => g ω * Real.exp (b * (1 + Real.log (1 + ‖ω‖)))) ω ≤
          Real.exp (K * b * Real.log (1 / h)) * foldEu h g ω := by
  set r := 1 + √(d : ℝ)
  have hr : 1 ≤ r := by have := Real.sqrt_nonneg (d : ℝ); simp only [r]; linarith
  have hr0 : 0 < r := by linarith
  set η₀ := (slo - d) / 4
  set ε₀ := (slo - d) / 8
  have hε : 0 < ε₀ := by simp only [ε₀]; linarith
  have hη : 0 < η₀ := by simp only [η₀]; linarith
  have hgap : (d : ℝ) < slo - η₀ - 2 * ε₀ := by simp only [η₀, ε₀]; linarith
  set c' := c * r ^ (-shi)
  have hc' : 0 < c' := by positivity
  set D := foldBrDu c' C slo shi η₀ ε₀ d
  have hD0 : 0 ≤ D := by
    have := tsum_intVec_rpow_nonneg (d := d) (-(slo - η₀ - 2 * ε₀))
    have := pi_pos
    simp only [D]; unfold foldBrDu; positivity
  set K := Real.log r + (1 + Real.log (1 + 2 * π) + D) + 1
  have hlr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hl2 : 0 ≤ Real.log (1 + 2 * π) := Real.log_nonneg (by linarith [pi_pos])
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨K, by simp only [K]; linarith, fun g s hs1 hs2 hlo hhi b hb hbη h hh hL ω => ?_⟩
  have hh1 : h ≤ 1 := by
    by_contra hcon; push Not at hcon
    have : Real.log (1 / h) < 0 := Real.log_neg (by positivity) (by rw [div_lt_one hh]; exact hcon)
    linarith
  have hs0 : 0 ≤ s := by linarith
  set G : (Fin d → ℝ) → ℝ := fun η => g (WithLp.toLp 2 η)
  have hGlo : ∀ η, c' * (1 + ‖η‖) ^ (-s) ≤ G η := fun η => by
    refine le_trans ?_ (hlo (WithLp.toLp 2 η))
    have h1 := (norm_compare η).2
    have hn : 0 < 1 + ‖η‖ := by positivity
    calc c' * (1 + ‖η‖) ^ (-s) ≤ c * r ^ (-s) * (1 + ‖η‖) ^ (-s) := by
          have : r ^ (-shi) ≤ r ^ (-s) := rpow_le_rpow_of_exponent_le hr (by linarith)
          simp only [c']; gcongr
      _ = c * (r * (1 + ‖η‖)) ^ (-s) := by rw [mul_rpow hr0.le hn.le]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          exact rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  have hGhi : ∀ η, G η ≤ C * (1 + ‖η‖) ^ (-s) := fun η => by
    refine (hhi (WithLp.toLp 2 η)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [(norm_compare η).1]) (by linarith)
  have hG0 : ∀ η, 0 ≤ G η := fun η => le_trans (by positivity) (hGlo η)
  have hsd : (d : ℝ) < s := by linarith
  have hsum1 := summable_fold_of_le hh hsd hG0 hGhi (WithLp.ofLp ω)
  -- the Euclidean weight against the sup-norm one
  have hw : ∀ η : Fin d → ℝ, Real.exp (b * (1 + Real.log (1 + ‖WithLp.toLp 2 η‖))) ≤
      Real.exp (b * Real.log r) * Real.exp (b * brX η) := by
    intro η
    rw [← exp_add, exp_le_exp, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hb
    have hn : 0 < 1 + ‖η‖ := by positivity
    have := Real.log_le_log (by positivity) (norm_compare η).2
    rw [Real.log_mul hr0.ne' hn.ne'] at this
    unfold brX; linarith
  -- summability of the weighted series
  have hsum2 : Summable fun q : Fin d → ℤ => G (WithLp.ofLp ω + (2 * π / h) • intVec q) *
      Real.exp (b * brX (WithLp.ofLp ω + (2 * π / h) • intVec q)) := by
    refine summable_fold_of_le (g := fun η => G η * Real.exp (b * brX η)) (C := C * exp b) (s := s - b) hh
      (by simp only [η₀] at hbη; linarith) (fun η => mul_nonneg (hG0 η) (exp_pos _).le) (fun η => ?_) (WithLp.ofLp ω)
    have hX := exp_mul_one_add_log b ‖η‖ (norm_nonneg η)
    have h1 : (1 + ‖η‖) ^ (-(s - b)) = (1 + ‖η‖) ^ (-s) * (1 + ‖η‖) ^ b := by
      rw [← rpow_add (by positivity)]; ring_nf
    simp only [brX]
    rw [hX, h1]
    calc G η * (exp b * (1 + ‖η‖) ^ b) ≤ C * (1 + ‖η‖) ^ (-s) * (exp b * (1 + ‖η‖) ^ b) :=
          mul_le_mul_of_nonneg_right (hGhi η) (by positivity)
      _ = _ := by ring
  have hterm : ∀ q : Fin d → ℤ, G (WithLp.ofLp ω + (2 * π / h) • intVec q) *
      Real.exp (b * (1 + Real.log (1 + ‖WithLp.toLp 2 (WithLp.ofLp ω + (2 * π / h) • intVec q)‖))) ≤
      Real.exp (b * Real.log r) * (G (WithLp.ofLp ω + (2 * π / h) • intVec q) *
        Real.exp (b * brX (WithLp.ofLp ω + (2 * π / h) • intVec q))) := fun q => by
    calc _ ≤ G (WithLp.ofLp ω + (2 * π / h) • intVec q) * (Real.exp (b * Real.log r) *
          Real.exp (b * brX (WithLp.ofLp ω + (2 * π / h) • intVec q))) :=
          mul_le_mul_of_nonneg_left (hw _) (hG0 _)
      _ = _ := by ring
  have hsum3 := Summable.of_nonneg_of_le (fun q => mul_nonneg (hG0 _) (exp_pos _).le) hterm
    (hsum2.mul_left (Real.exp (b * Real.log r)))
  constructor
  · refine hsum1.tsum_le_tsum (fun q => ?_) hsum3
    refine le_mul_of_one_le_right (hG0 _) (one_le_exp (mul_nonneg hb (brW_nonneg' _)))
  · have hfold := fold_weight_le (g := G) (c := c') (C := C) (s := s) (η₀ := η₀) (ε₀ := ε₀) (b := b) (h := h) hc' hGlo hGhi
      hb hbη hε (by linarith) hh hh1 (WithLp.ofLp ω)
    have hD := foldBrD_le (d := d) hc' hC.le hs1 hs2 hs0 hε hgap
    have hF0 : 0 ≤ foldSum h G (WithLp.ofLp ω) := tsum_nonneg fun q => hG0 _
    calc foldEu h (fun ω => g ω * Real.exp (b * (1 + Real.log (1 + ‖ω‖)))) ω
        ≤ ∑' q : Fin d → ℤ, Real.exp (b * Real.log r) * (G (WithLp.ofLp ω + (2 * π / h) • intVec q) *
            Real.exp (b * brX (WithLp.ofLp ω + (2 * π / h) • intVec q))) :=
          hsum3.tsum_le_tsum hterm (hsum2.mul_left _)
      _ = Real.exp (b * Real.log r) * foldSum h (fun η => G η * Real.exp (b * brX η)) (WithLp.ofLp ω) := tsum_mul_left
      _ ≤ Real.exp (b * Real.log r) * (Real.exp (b * (1 + Real.log (1 + 2 * π) + foldBrD c' C s η₀ ε₀ d +
            Real.log (1 / h))) * foldSum h G (WithLp.ofLp ω)) := mul_le_mul_of_nonneg_left hfold (exp_pos _).le
      _ = Real.exp (b * (Real.log r + (1 + Real.log (1 + 2 * π) + foldBrD c' C s η₀ ε₀ d) + Real.log (1 / h))) *
            foldSum h G (WithLp.ofLp ω) := by rw [← mul_assoc, ← exp_add]; ring_nf
      _ ≤ Real.exp (K * b * Real.log (1 / h)) * foldSum h G (WithLp.ofLp ω) := by
          refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hF0
          rw [mul_comm K b, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hb
          have h0 : 0 ≤ Real.log r + (1 + Real.log (1 + 2 * π) + D) := by linarith
          have h1 : Real.log r + (1 + Real.log (1 + 2 * π) + foldBrD c' C s η₀ ε₀ d) ≤
            Real.log r + (1 + Real.log (1 + 2 * π) + D) := by linarith
          simp only [K]
          nlinarith [mul_le_mul_of_nonneg_left hL h0]
      _ = _ := rfl

/-! ### The matrix order on grids -/

/-- The dot product as a bilinear map. -/
def dotB (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap.toLinearMap).comp (LinearMap.mk₂ ℝ (fun x y : Fin d → ℝ => x ⬝ᵥ y)
      add_dotProduct smul_dotProduct dotProduct_add (fun c x y => dotProduct_smul c x y)))

lemma dotB_apply (x y : Fin d → ℝ) : dotB d x y = ∑ j, x j * y j := rfl

lemma specCov_eq_covMat_dot {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    specCov volume t g = covMat volume (dotB d) (fun i => WithLp.ofLp (t i)) fun η => g (WithLp.toLp 2 η) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  ext i j
  show ∫ ω, Real.cos (inner ℝ ω (t i - t j)) * g ω = ∫ η : Fin d → ℝ, g (WithLp.toLp 2 η) * _
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  show Real.cos (inner ℝ (WithLp.toLp 2 η) (t i - t j)) * g (WithLp.toLp 2 η) = _
  rw [mul_comm]
  congr 2
  rw [dotB_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- **Folded order gives the matrix order on grids** (`eq:form`), for a design with points in `hℤ^d`. -/
theorem specCov_grid_le {h κ : ℝ} (hh : 0 < h) (hκ : 0 ≤ κ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (ht : ∀ i, ∃ m : Fin d → ℤ, t i = WithLp.toLp 2 (h • intVec m)) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂) (h₁0 : ∀ ω, 0 ≤ g₁ ω) (h₂0 : ∀ ω, 0 ≤ g₂ ω) {K₁ K₂ r₁ r₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hr₁ : (d : ℝ) < r₁) (hr₂ : (d : ℝ) < r₂) (hu₁ : ∀ ω, g₁ ω ≤ K₁ * (1 + ‖ω‖) ^ (-r₁))
    (hu₂ : ∀ ω, g₂ ω ≤ K₂ * (1 + ‖ω‖) ^ (-r₂)) (hf : ∀ ω, foldEu h g₁ ω ≤ κ * foldEu h g₂ ω) :
    (κ • specCov volume t g₂ - specCov volume t g₁).PosSemidef := by
  choose m hm using ht
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hcl : Continuous (fun η : Fin d → ℝ => (WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))) :=
    PiLp.continuous_toLp 2 _
  have hint : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {K r : ℝ}, Continuous g → (∀ ω, 0 ≤ g ω) →
      (∀ ω, g ω ≤ K * (1 + ‖ω‖) ^ (-r)) → (d : ℝ) < r → Integrable fun η : Fin d → ℝ => g (WithLp.toLp 2 η) :=
    fun hg h0 hK hr => (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).2
      (integrable_of_power hg h0 hK hr)
  have hsum : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {K r : ℝ}, 0 ≤ K → (∀ ω, 0 ≤ g ω) →
      (∀ ω, g ω ≤ K * (1 + ‖ω‖) ^ (-r)) → (d : ℝ) < r → ∀ ω : Fin d → ℝ,
      Summable fun q : Fin d → ℤ => g (WithLp.toLp 2 (ω + (2 * π / h) • intVec q)) := by
    intro g K r hK0 h0 hK hr ω
    refine summable_fold_of_le (g := fun η => g (WithLp.toLp 2 η)) (C := K) (s := r) hh hr (fun η => h0 _)
      (fun η => (hK _).trans (mul_le_mul_of_nonneg_left ?_ hK0)) ω
    exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [(norm_compare η).1]) (by linarith)
  rw [specCov_eq_covMat_dot, specCov_eq_covMat_dot]
  refine covMat_posSemidef_of_foldSum_le (dotB d) _ hh hκ
    (grid_pairing_mem (dotB d) _ hh (fun ω x => dotB_apply ω x) m fun i => by rw [hm i])
    (hint hc₁ h₁0 hu₁ hr₁) (hint hc₂ h₂0 hu₂ hr₂) (hc₁.comp hcl).measurable (hc₂.comp hcl).measurable
    (fun _ => h₁0 _) (fun _ => h₂0 _) (hsum hK₁ h₁0 hu₁ hr₁) (hsum hK₂ h₂0 hu₂ hr₂) fun ω => hf (WithLp.toLp 2 ω)

end MLEJets.Far56c
