import MLEJets.NlBetaAffNearF1
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffPartC
import MLEJets.Bridge.L2SpecSplit

/-!
# `prop:nlbeta`(c), near region: (F1) for the affine-link family with noise, at one `(n,u)`

Paper: `supp/part2.tex`, proof of (b) and of the near region in (c), "Spectral ratio" and (F1) by `thm:lk-verify`,
truncated case. The ratio `f_u/f₀ = exp gₙ(u)`, `gₙ(u) = Δ₀u₀ + Δ₁u₁(2Lₙ − λ)`, is bounded on `{|ω| ≤ A}` and only
positive beyond; the Christoffel weight is at most `Kₙf₀/σ₀²` (`chrW_noisyBasisN_inl_le_noise`), so the tail is
`≲ Kₙ A^{d−s*}`, `s* = β₀ + d/2`.

* `affR_inl`, `affR_inr`: `1 + r = exp gₙ(u)` (field), `exp(Δₑuₑ/σ₀²)` (noise) for `affL2RepNat` at `η₀`;
* `tail_pt`, `tail_int`: the pointwise and integrated tail bounds on `ℝ^d`;
* **`affF1_at`**: `specLo`, `specHi`, `sigR` of `affModelNat` at `(n,u,η₀)` bounded by explicit constants from
  `|Δ₀u₀| ≤ T₀`, `|2LₙΔ₁u₁| ≤ c₄`, `|Δ₁u₁| ≤ δ`, `|Δₑuₑ/σ₀²| ≤ T₂`, `A ≥ 1` and a tail inequality
  (`P2Atoms.l2Spec_split`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.L2Noisy

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The field part of the symbol of `affL2RepNat` at `η₀`: `1 + r = exp gₙ(u)` on `Δ₁u₁ ≥ −h`. -/
lemma affR_inl (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (n : ℕ) (u : P2Vec (2 + 1)) (p : EuclideanSpace ℝ (Fin d) × Fin 2)
    (hu : -(Wq.h) ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) :
    1 + (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inl p) =
      Real.exp (linG ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0)
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 *
          (2 * L n - lamA a η0 p.1)) (fun i => u i)) := by
  simp only [lamA]
  rw [← affNlBeta_ratio a ha hdm hmβ Wq τ0 η0 L _ n u p.1 hu]
  show 1 + (_ / _ - 1) = _
  rw [add_sub_cancel]
  rfl

/-- The noise part: `1 + r = exp(Δₙₑuₑ/σ₀²)`. -/
lemma affR_inr (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (n : ℕ) (u : P2Vec (2 + 1)) (j : ℕ) :
    1 + (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inr j) =
      Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq) := by
  show 1 + (σ0sq * Real.exp (_ * _ / σ0sq) / σ0sq - 1) = _
  rw [mul_div_cancel_left₀ _ hσ.ne', add_sub_cancel]
  rfl

/-! ### The tail of the spectral ratio -/

/-- **Pointwise tail bound** (real form): for `x ≥ 1`, `y = a₀ + x²`, `0 ≤ δ ≤ β₀` and `g ≤ T + δ log y`,
`(2 + e^g)·e^τ y^{−β₀} ≤ e^τ(2 + e^T)·x^{−2(β₀−δ)}`. -/
lemma tail_pt {a0 τ β0' δ T g x : ℝ} (ha0 : 0 < a0) (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hδβ : δ ≤ β0')
    (hg : g ≤ T + δ * Real.log (a0 + x ^ 2)) :
    (2 + Real.exp g) * (Real.exp τ * (a0 + x ^ 2) ^ (-β0')) ≤
      Real.exp τ * (2 + Real.exp T) * x ^ (-(2 * (β0' - δ))) := by
  set y := a0 + x ^ 2 with hy
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hxy : x ^ 2 ≤ y := by linarith
  have he : Real.exp g ≤ Real.exp T * y ^ δ := by
    rw [Real.rpow_def_of_pos hy0, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [mul_comm δ (Real.log y)])
  have h1 : y ^ (-β0') ≤ y ^ (δ - β0') := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have h2 : y ^ δ * y ^ (-β0') = y ^ (δ - β0') := by
    rw [← Real.rpow_add hy0]; ring_nf
  have h3 : y ^ (δ - β0') ≤ x ^ (-(2 * (β0' - δ))) := by
    have : x ^ (-(2 * (β0' - δ))) = (x ^ 2) ^ (δ - β0') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; push_cast; ring_nf
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith)
  have hp : 0 ≤ y ^ (-β0') := (Real.rpow_pos_of_pos hy0 _).le
  have hτ := Real.exp_pos τ
  calc (2 + Real.exp g) * (Real.exp τ * y ^ (-β0'))
      ≤ (2 + Real.exp T * y ^ δ) * (Real.exp τ * y ^ (-β0')) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp τ * (2 * y ^ (-β0') + Real.exp T * (y ^ δ * y ^ (-β0'))) := by ring
    _ ≤ Real.exp τ * (2 * y ^ (δ - β0') + Real.exp T * y ^ (δ - β0')) := by
        rw [h2]; nlinarith [Real.exp_pos T]
    _ = Real.exp τ * (2 + Real.exp T) * y ^ (δ - β0') := by ring
    _ ≤ Real.exp τ * (2 + Real.exp T) * x ^ (-(2 * (β0' - δ))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Tail integral** on `ℝ^d` (`integral_norm_rpow_tail`): a nonnegative measurable `h`, zero on `{|ω| ≤ A}` and
`≤ C|ω|^{−s}` beyond, `s > d`, is integrable with `∫h ≤ C·d|B₁|A^{d−s}/(s−d)`. -/
lemma tail_int (hd : 1 ≤ d) {s A Cst : ℝ} (hs : (d : ℝ) < s) (hA : 0 < A) (hC : 0 ≤ Cst)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : AEStronglyMeasurable h volume) (hh0 : ∀ ω, 0 ≤ h ω)
    (hz : ∀ ω, ‖ω‖ ≤ A → h ω = 0) (hb : ∀ ω, A < ‖ω‖ → h ω ≤ Cst * ‖ω‖ ^ (-s)) :
    Integrable h ∧ ∫ ω, h ω ≤ Cst * (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
      (A ^ ((d : ℝ) - s) / (s - d))) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  obtain ⟨hI, hE⟩ := integral_norm_rpow_tail (volume : Measure (EuclideanSpace ℝ (Fin d))) (s := s)
    (by rw [hfr]; exact hs) hA
  rw [hfr] at hE
  have hle : ∀ ω, h ω ≤ Cst * ((fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A |>.indicator
      fun ω => ‖ω‖ ^ (-s)) ω := fun ω => by
    by_cases hω : A < ‖ω‖
    · rw [Set.indicator_of_mem (show ω ∈ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A from hω)]
      exact hb ω hω
    · rw [hz ω (not_lt.1 hω), Set.indicator_of_notMem
        (show ω ∉ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A from hω), mul_zero]
  have hint : Integrable h := (hI.const_mul Cst).mono' hm (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 ω)]; exact hle ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, h ω ≤ ∫ ω, Cst * ((fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A |>.indicator
        fun ω => ‖ω‖ ^ (-s)) ω := integral_mono hint (hI.const_mul Cst) hle
    _ = _ := by rw [integral_const_mul, hE]

set_option maxHeartbeats 800000 in
/-- **(F1) at one `(n,u)`, split at `|ω| = A`** for `affL2RepNat`: with `|Δ₀u₀| ≤ T₀`, `|2LₙΔ₁u₁| ≤ c₄`,
`|Δ₁u₁| ≤ δ ≤ min(h,(2β₀−d)/4)`, `|Δₑuₑ/σ₀²| ≤ T₂`, `A ≥ 1`, the log-ratio bound `T₀ + c₄ + δ(|log a₀| +
|log(a₀+A²)|) ≤ G` on `{|ω| ≤ A}`, and the tail `2(Kₙ/σ₀²)e^{τ₀}(2+e^{T₀+c₄})·d|B₁|A^{d−s*}/(s*−d) ≤ ε`
(`s* = β₀ + d/2`): `specLo ≥ e^{−G'}(1−ε)`, `specHi ≤ e^{G'} + ε`, `sigR ≤ max(e^{G'}−1, 1−e^{−G'}) + ε`,
`G' = max(G,T₂)`. -/
theorem affF1_at (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (hKn : 0 < K n)
    (u : P2Vec (2 + 1)) {A T0 T2 c4 δ G ε : ℝ} (hA : 1 ≤ A)
    (hu0 : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0)
    (hu1 : |2 * L n * ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1)| ≤ c4)
    (hu1' : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| ≤ δ)
    (hδh : δ ≤ Wq.h) (hδβ : δ ≤ (2 * β0 - d) / 4)
    (hu2 : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq| ≤ T2)
    (hG : T0 + c4 + δ * (|Real.log (a η0)| + |Real.log (a η0 + A ^ 2)|) ≤ G)
    (hε : 2 * ((K n : ℝ) / σ0sq) * (Real.exp τ0 * (2 + Real.exp (T0 + c4)) *
      (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        (A ^ ((d : ℝ) - (β0 + d / 2)) / ((β0 + d / 2) - d)))) ≤ ε) :
    let M := affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn
    Real.exp (-max G T2) * (1 - ε) ≤ M.specLo n u η0 ∧ M.specHi n u η0 ≤ Real.exp (max G T2) + ε ∧
      M.sigR n u η0 ≤ max (Real.exp (max G T2) - 1) (1 - Real.exp (-max G T2)) + ε := by
  intro M
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set G' := max G T2
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hu1'
  have hT0 : 0 ≤ T0 := (abs_nonneg _).trans hu0
  have hc4 : 0 ≤ c4 := (abs_nonneg _).trans hu1
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := P.dim_lt; simpa [P, linkNlBeta] using this
  have ha0 := ha η0
  have hA0 : 0 < A := by linarith
  have hu1h : -(Wq.h) ≤ Δ n 1 * u 1 := by linarith [(abs_le.1 hu1').1]
  -- the field ratio
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => linG (Δ n 0) (Δ n 1 * (2 * L n - lamA a η0 ω)) (fun i => u i)
  have hr_inl : ∀ p : EuclideanSpace ℝ (Fin d) × Fin 2, 1 + (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inl p) = Real.exp (g p.1) :=
    fun p => by
      have h := affR_inl a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u p hu1h
      exact h
  have hr_inr : ∀ j : ℕ, 1 + (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inr j) = Real.exp (Δ n 2 * u 2 / σ0sq) :=
    fun j => by
      have h := affR_inr a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u j
      exact h
  have hg_eq : ∀ ω, g ω = Δ n 0 * u 0 + 2 * L n * (Δ n 1 * u 1) - Δ n 1 * u 1 * lamA a η0 ω := fun ω => by
    simp only [g, linG]; ring
  -- the set `S = {ρ ≤ A}`
  set S : Set ((EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ) :=
    {z | Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => ‖p.1‖) (fun _ : ℕ => (0 : ℝ)) z ≤ A}
  have hS : MeasurableSet S := measurableSet_le (measurable_radius 0) measurable_const
  have hGG : G ≤ G' := le_max_left _ _
  have hTG : T2 ≤ G' := le_max_right _ _
  have hin : ∀ z ∈ S, Real.exp (-G') ≤ 1 + (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 z ∧ 1 + (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 z ≤ Real.exp G' := by
    intro z hz
    cases z with
    | inl p =>
      have hp : ‖p.1‖ ≤ A := hz
      rw [hr_inl p]
      have hl := abs_lamA_le a η0 ha0 hp
      have hgb : |g p.1| ≤ G := by
        rw [hg_eq]
        have e1 : |Δ n 1 * u 1 * lamA a η0 p.1| ≤ δ * (|Real.log (a η0)| + |Real.log (a η0 + A ^ 2)|) := by
          rw [abs_mul]; exact mul_le_mul hu1' hl (abs_nonneg _) hδ0
        calc |Δ n 0 * u 0 + 2 * L n * (Δ n 1 * u 1) - Δ n 1 * u 1 * lamA a η0 p.1|
            ≤ |Δ n 0 * u 0| + |2 * L n * (Δ n 1 * u 1)| + |Δ n 1 * u 1 * lamA a η0 p.1| := by
              refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ G := by linarith
      have := abs_le.1 (hgb.trans hGG)
      exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
    | inr j =>
      rw [hr_inr j]
      have := abs_le.1 (hu2.trans hTG)
      exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hout : ∀ z ∉ S, 0 ≤ 1 + (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 z := by
    intro z hz
    cases z with
    | inl p => rw [hr_inl p]; exact (Real.exp_pos _).le
    | inr j => rw [hr_inr j]; exact (Real.exp_pos _).le
  -- measurability of the ratio
  have hgm : Measurable g := by simp only [g, linG, lamA]; fun_prop
  have hr_eq : (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 = Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => Real.exp (g p.1) - 1)
      (fun _ : ℕ => Real.exp (Δ n 2 * u 2 / σ0sq) - 1) := by
    funext z
    cases z with
    | inl p => have := hr_inl p; simp only [Sum.elim_inl]; linarith
    | inr j => have := hr_inr j; simp only [Sum.elim_inr]; linarith
  have hrm : AEStronglyMeasurable ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0) ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).ν n) := by
    rw [hr_eq]
    exact (Measurable.sumElim ((hgm.comp measurable_fst).exp.sub_const 1) measurable_const).aestronglyMeasurable
  -- Christoffel bounds
  set f0 := (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).f0
  set Pf : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (K n : ℝ) * f0 ω / σ0sq
  have hf0 : ∀ ω, 0 < f0 ω := (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).f0_pos
  have hPf : ∀ p, chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) (Sum.inl p) ≤ Pf p.1 := fun p =>
    chrW_noisyBasisN_inl_le_noise (fun ω => (hf0 ω).le) (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).f0_int (xd n) ((affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).W n) hσ ((affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).eq' n) p
  have hPn : ∀ j, chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) (Sum.inr j) ≤ 1 := fun j =>
    chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).f0_int (xd n) ((affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).W n) hσ ((affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).eq' n) j
  -- the tail function
  set sS : ℝ := β0 + d / 2
  have hsd : (d : ℝ) < sS := by simp only [sS]; linarith
  set Cst : ℝ := Real.exp τ0 * (2 + Real.exp (T0 + c4))
  have hCst : 0 ≤ Cst := by positivity
  set h1 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ω => ((fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A).indicator (fun ω => 2 + Real.exp (g ω)) ω
  have hh1m : Measurable h1 :=
    (measurable_const.add hgm.exp).indicator (measurableSet_lt measurable_const measurable_norm)
  have hh10 : ∀ ω, 0 ≤ h1 ω := fun ω => by
    simp only [h1, Set.indicator]; split_ifs
    · positivity
    · exact le_rfl
  have hf0eq : ∀ ω, f0 ω = Real.exp τ0 * (a η0 + ‖ω‖ ^ 2) ^ (-β0) := fun ω => by
    have := linkNlBeta_f0 a Wq.data ha hdm hmβ τ0 η0 ω
    simp only [Part1Lower.maternDens] at this
    exact this
  have htail := tail_int hd hsd hA0 hCst (h := fun ω => h1 ω * f0 ω)
    ((hh1m.mul (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).f0_meas).aestronglyMeasurable) (fun ω => mul_nonneg (hh10 ω) (hf0 ω).le)
    (fun ω hω => by
      simp only [h1, Set.indicator_of_notMem (show ω ∉ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A
        from not_lt.2 hω), zero_mul])
    (fun ω hω => by
      have hmem : ω ∈ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A := hω
      simp only [h1, Set.indicator_of_mem hmem]
      have hx1 : 1 ≤ ‖ω‖ := hA.trans hω.le
      have hlam : 0 ≤ lamA a η0 ω := Real.log_nonneg (by nlinarith)
      have hgle : g ω ≤ (T0 + c4) + δ * Real.log (a η0 + ‖ω‖ ^ 2) := by
        rw [hg_eq]
        have e1 := (le_abs_self (Δ n 0 * u 0)).trans hu0
        have e2 := (le_abs_self (2 * L n * (Δ n 1 * u 1))).trans hu1
        have e3 : -(Δ n 1 * u 1 * lamA a η0 ω) ≤ δ * lamA a η0 ω := by
          have := mul_le_mul_of_nonneg_right ((neg_le_abs (Δ n 1 * u 1)).trans hu1') hlam
          linarith
        simp only [lamA] at e3 ⊢
        linarith
      rw [hf0eq]
      refine (tail_pt ha0 hx1 hδ0 (by linarith) hgle).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by simp only [sS]; linarith)) hCst)
  obtain ⟨hint1, hI1⟩ := htail
  have hintP : Integrable (fun ω => h1 ω * Pf ω) := by
    refine (hint1.const_mul ((K n : ℝ) / σ0sq)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pf]; ring
  have hIP : ∫ ω, h1 ω * Pf ω = (K n : ℝ) / σ0sq * ∫ ω, h1 ω * f0 ω := by
    rw [← integral_const_mul]; congr 1; ext ω; simp only [Pf]; ring
  -- the dominating function on `(ℝ^d × Fin 2) ⊕ ℕ` and its integral
  set J : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ := fun z =>
    Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h1 p.1) (fun _ : ℕ => (0 : ℝ)) z * chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) z
  have hJi : Integrable J ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).ν n) := by
    have hG : Integrable (Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h1 p.1 * Pf p.1)
        (fun _ : ℕ => (0 : ℝ))) (noisyMeasN volume (K n)) :=
      integrable_sumMeas (L2CosSin.integrable_csMeas hintP hintP) (integrable_natMeas _)
    refine hG.mono' (((Measurable.sumElim (hh1m.comp measurable_fst) measurable_const).aestronglyMeasurable).mul
      (integrable_chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).ortho n)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    simp only [J]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chrW_nonneg _ _)]
    cases z with
    | inl p =>
      simp only [Sum.elim_inl, abs_of_nonneg (hh10 p.1)]
      exact mul_le_mul_of_nonneg_left (hPf p) (hh10 p.1)
    | inr j => simp
  have hJle : ∫ z, J z ∂(affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).ν n ≤ ε := by
    have h2 := integral_elim_mul_chrW_noisyMeasN_le (μ := volume) (N := K n) ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) hh10 le_rfl hPf hPn hintP
    have h3 : 2 * (∫ ω, h1 ω * Pf ω) + 0 * (K n : ℝ) ≤ ε := by
      rw [hIP, zero_mul, add_zero]
      refine le_trans ?_ hε
      have hK0 : 0 ≤ (K n : ℝ) / σ0sq := by positivity
      have := mul_le_mul_of_nonneg_left hI1 hK0
      nlinarith
    exact h2.trans h3
  -- the three set integrals over `Sᶜ`
  have hcomp : ∀ F : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ, (∀ z ∉ S, 0 ≤ F z) →
      (∀ p : EuclideanSpace ℝ (Fin d) × Fin 2, A < ‖p.1‖ → F (Sum.inl p) ≤ (2 + Real.exp (g p.1)) *
        chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) (Sum.inl p)) → ∫ z in Sᶜ, F z ∂(affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).ν n ≤ ε := by
    intro F hF0 hFle
    rw [← integral_indicator hS.compl]
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun z => ?_) hJi (ae_of_all _ fun z => ?_)) hJle
    · by_cases hz : z ∈ Sᶜ
      · rw [Set.indicator_of_mem hz]; exact hF0 z hz
      · simp [Set.indicator_of_notMem hz]
    · by_cases hz : z ∈ Sᶜ
      · rw [Set.indicator_of_mem hz]
        cases z with
        | inl p =>
          have hp : A < ‖p.1‖ := lt_of_not_ge hz
          have hmem : p.1 ∈ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A := hp
          simp only [J, Sum.elim_inl, h1, Set.indicator_of_mem hmem]
          exact hFle p hp
        | inr j => exact absurd (show Sum.inr j ∈ S from hA0.le) hz
      · rw [Set.indicator_of_notMem hz]
        simp only [J]
        exact mul_nonneg (by cases z <;> simp [hh10]) (chrW_nonneg _ _)
  have hchr0 : ∀ z, 0 ≤ chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) z := fun z => chrW_nonneg _ _
  have hε1 := hcomp (fun z => chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) z) (fun z _ => hchr0 z) fun p _ =>
    le_mul_of_one_le_left (hchr0 _) (by linarith [Real.exp_pos (g p.1)])
  have hε2 := hcomp (fun z => (1 + (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 z) * chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) z)
    (fun z hz => mul_nonneg (hout z hz) (hchr0 z)) fun p _ => by
      rw [hr_inl p]; exact mul_le_mul_of_nonneg_right (by linarith) (hchr0 _)
  have hε3 := hcomp (fun z => |(affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 z| * chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) z)
    (fun z _ => mul_nonneg (abs_nonneg _) (hchr0 z)) fun p _ => by
      have hr : (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inl p) = Real.exp (g p.1) - 1 := by have := hr_inl p; linarith
      rw [hr]
      have : |Real.exp (g p.1) - 1| ≤ 2 + Real.exp (g p.1) := by
        rw [abs_le]; constructor <;> linarith [Real.exp_pos (g p.1)]
      exact mul_le_mul_of_nonneg_right this (hchr0 _)
  -- integrability of `|r|Π`
  have hgi : Integrable (fun z => |(affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 z| * chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) z) ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).ν n) := by
    have hb : Integrable (fun ω => ((1 + Real.exp G') * f0 ω + h1 ω * f0 ω) * ((K n : ℝ) / σ0sq)) :=
      ((((affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).f0_int.const_mul _)).add hint1).mul_const _
    have hG : Integrable (Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
        ((1 + Real.exp G') * f0 p.1 + h1 p.1 * f0 p.1) * ((K n : ℝ) / σ0sq))
        (fun _ : ℕ => |Real.exp (Δ n 2 * u 2 / σ0sq) - 1|)) (noisyMeasN volume (K n)) :=
      integrable_sumMeas (L2CosSin.integrable_csMeas hb hb) (integrable_natMeas _)
    refine hG.mono' (hrm.norm.mul (integrable_chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).ortho n)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hchr0 z)]
    cases z with
    | inl p =>
      show |(affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inl p)| * chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) (Sum.inl p) ≤
        ((1 + Real.exp G') * f0 p.1 + h1 p.1 * f0 p.1) * ((K n : ℝ) / σ0sq)
      have hr : (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inl p) = Real.exp (g p.1) - 1 := by have := hr_inl p; linarith
      rw [hr]
      have hP := hPf p
      have hrb : |Real.exp (g p.1) - 1| ≤ (1 + Real.exp G') + h1 p.1 := by
        by_cases hp : A < ‖p.1‖
        · have hmem : p.1 ∈ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A := hp
          simp only [h1, Set.indicator_of_mem hmem]
          rw [abs_le]; constructor <;> linarith [Real.exp_pos (g p.1), Real.exp_pos G']
        · have hin' := hin (Sum.inl p) (not_lt.1 hp)
          rw [hr_inl p] at hin'
          have := hh10 p.1
          rw [abs_le]; constructor <;> linarith [Real.exp_pos (g p.1), Real.exp_pos G', hin'.2]
      calc |Real.exp (g p.1) - 1| * chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) (Sum.inl p)
          ≤ ((1 + Real.exp G') + h1 p.1) * Pf p.1 :=
            mul_le_mul hrb hP (hchr0 _) (by have := hh10 p.1; positivity)
        _ = ((1 + Real.exp G') * f0 p.1 + h1 p.1 * f0 p.1) * ((K n : ℝ) / σ0sq) := by simp only [Pf]; ring
    | inr j =>
      show |(affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inr j)| * chrW ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n) (Sum.inr j) ≤ |Real.exp (Δ n 2 * u 2 / σ0sq) - 1|
      have hr : (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u.ofLp η0 (Sum.inr j) = Real.exp (Δ n 2 * u 2 / σ0sq) - 1 := by
        have := hr_inr j; linarith
      rw [hr]
      exact (mul_le_mul_of_nonneg_left (hPn j) (abs_nonneg _)).trans (le_of_eq (mul_one _))
  have hc : 0 ≤ Real.exp (-G') := (Real.exp_pos _).le
  have hcC : Real.exp (-G') ≤ Real.exp G' := Real.exp_le_exp.2 (by
    have : 0 ≤ G' := le_trans (abs_nonneg _) (hu2.trans hTG); linarith)
  exact P2Atoms.l2Spec_split A0 (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ) hKn hrm hgi hS hc hcC hin hout hε1 hε2 hε3

end MLEJets.NlBetaW
