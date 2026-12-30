import MLEJets.NlBetaAffSymb
import MLEJets.NlBetaAffLinkWide
import MLEJets.NlBetaMaternAff
import MLEJets.NlBetaMaternSymb

/-!
# `prop:nlbeta`(b): (V2) for the affine-link Matérn family, with the sharp envelope

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b), (V2) for the smoothness score.
For the link family `linkNlBeta` (`NlBetaMaternAff`), in centred coordinates `ϑ(n,u) = ϑ₀ + uncentre_{Lₙ}(Δₙu)`,

  `f_u/f₀ = exp(Δ₀u₀ + 2LₙΔ₁u₁ − (b(β₀+Δ₁u₁) − β₀)λ)`,  `λ = log(a(η₀)+|ω|²)` (`linkNlBeta_ratio`).

With the affine-near-`β₀` link (`affLinkData`, `b = id` on `[β₀−h,∞)`) this is `exp gₙ(u)` with `gₙ` *linear* in `u`,
`gₙ(u) = Δ₀u₀ + Δ₁(2Lₙ − λ)u₁`, as soon as `Δ₁u₁ > −h`. So `∂²r = e^g Dg⊗Dg` and the envelope is the sharp one:
`m₀ = E`, `m₁ = E·|2Lₙ − λ|`, `E = e²e^{εₙ|λ|}`, on `𝒰ₙ = {|Δ₀u₀| ≤ 1, |2LΔ₁u₁| ≤ 1, |Δ₁u₁| ≤ εₙ, |Δₑuₑ/σ₀²| ≤ 1}`
(`εₙ < h`), with `C_b = 1`.

* `linG`, `linGD`, `linDr`, `linD2r` (general): `g(u) = Au₀ + Bu₁`, `∂(e^g − 1) = e^g Dg`, `∂∂ₐ(e^g − 1) = e^g(Dg eₐ)Dg`;
* **`linkNlBeta_ratio`**: the ratio for any link; **`affNlBeta_ratio`**: `= exp gₙ(u)` on `Δ₁u₁ ≥ −h`;
* `affDrE`, `affD2rE`: the concrete symbol derivatives; `affU`, `affEnv`;
* **`affRep_V2`**: the full pointwise (V2) on `affU` (all four clauses, `C_b = 1`), in the form of the `hV2` input of
  `L2Rep.localM_of_logBounds`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

/-! ### The linear scalar symbol -/

section Lin

variable (A Bc : ℝ)

/-- `g(u) = Au₀ + Bu₁` on `Fin 3 → ℝ`. -/
def linG (u : Fin 3 → ℝ) : ℝ := A * u 0 + Bc * u 1

/-- `Dg = A·proj₀ + B·proj₁`. -/
def linGD : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  A • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
    Bc • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1

lemma linGD_apply (v : Fin 3 → ℝ) : linGD A Bc v = A * v 0 + Bc * v 1 := by simp [linGD]

lemma hasFDerivAt_linG (u : Fin 3 → ℝ) : HasFDerivAt (linG A Bc) (linGD A Bc) u := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt (x := u)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x := u)
  refine ((h0.const_mul A).add (h1.const_mul Bc)).congr_fderiv ?_
  ext v; simp [linGD]

/-- `∂_u(e^g − 1) = e^g Dg`. -/
def linDr (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ := Real.exp (linG A Bc u) • linGD A Bc

/-- `∂_u∂_{u_b}(e^g − 1) = e^g (Dg e_b) Dg`. -/
def linD2r (b : Fin 3) (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  Real.exp (linG A Bc u) • (linGD A Bc (Pi.single b 1) • linGD A Bc)

lemma hasFDerivAt_linR (u : Fin 3 → ℝ) :
    HasFDerivAt (fun v => Real.exp (linG A Bc v) - 1) (linDr A Bc u) u :=
  ((hasFDerivAt_linG A Bc u).exp.sub_const 1)

lemma hasFDerivAt_linDr (b : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun v => linDr A Bc v (Pi.single b 1)) (linD2r A Bc b u) u := by
  have h := ((hasFDerivAt_linG A Bc u).exp).mul_const (linGD A Bc (Pi.single b 1))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  · ext v; simp [linD2r]; ring
  · simp [linDr]

lemma linDr_apply (u v : Fin 3 → ℝ) : linDr A Bc u v = Real.exp (linG A Bc u) * linGD A Bc v := by
  simp [linDr]

lemma linD2r_apply (b : Fin 3) (u v : Fin 3 → ℝ) :
    linD2r A Bc b u v = Real.exp (linG A Bc u) * (linGD A Bc (Pi.single b 1) * linGD A Bc v) := by
  simp [linD2r]

end Lin

/-! ### The ratio in centred coordinates -/

section Family

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The ratio for the link family**: `f_{ϑ(n,u),η₀}/f₀ = exp(Δ₀u₀ + 2LΔ₁u₁ − (b(β₀+Δ₁u₁) − β₀)λ)`. -/
theorem linkNlBeta_ratio (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (u : P2Vec (2 + 1))
    (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp ((linkNlBeta a B ha hdm hmβ τ0 η0).ℓ ((linkNlBeta a B ha hdm hmβ τ0 η0).cpt L Δ n u)
        η0 ω) / (linkNlBeta a B ha hdm hmβ τ0 η0).f0 ω =
      Real.exp (Δ n 0 * u 0 + 2 * L n * Δ n 1 * u 1 - (B.b (β0 + Δ n 1 * u 1) - β0) *
        Real.log (a η0 + ‖ω‖ ^ 2)) := by
  simp only [NlBetaFamily.f0]
  rw [div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]
  simp only [NlBetaFamily.cpt, linkNlBeta, linkEll, cmap, uncentreCLM_apply]
  congr 1
  simp [P1ScoreFamily.jetΔ, B.self]
  ring_nf

/-- **The ratio for the affine link**: on `Δ₁u₁ ≥ −h`, `f_u/f₀ = exp gₙ(u)`, `gₙ(u) = Δ₀u₀ + Δ₁(2Lₙ − λ)u₁`. -/
theorem affNlBeta_ratio (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (u : P2Vec (2 + 1))
    (ω : EuclideanSpace ℝ (Fin d)) (hu : -(Wq.h) ≤ Δ n 1 * u 1) :
    Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).ℓ
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).cpt L Δ n u) η0 ω) /
        (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω =
      Real.exp (linG (Δ n 0) (Δ n 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) (fun i => u i)) := by
  rw [linkNlBeta_ratio]
  have hb : Wq.data.b (β0 + Δ n 1 * u 1) = β0 + Δ n 1 * u 1 :=
    WPar.data_b_of_le Wq (by linarith)
  rw [hb]
  congr 1
  simp only [linG]
  ring

/-! ### The concrete symbol derivatives and (V2) -/

/-- `λ(ω) = log(a(η₀) + |ω|²)`. -/
def lamA (ω : EuclideanSpace ℝ (Fin d)) : ℝ := Real.log (a η0 + ‖ω‖ ^ 2)

/-- **The concrete symbol derivative** of the affine-link representation: `e^{gₙ}Dgₙ` on the field part, the noise
part as `maternDrE`. -/
def affDrE (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r) :
    (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ) :=
  Sum.elim (fun p => linDr (Δ n 0) (Δ n 1 * (2 * L n - lamA a η0 p.1)) u)
    fun _ => (Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

/-- **The concrete second symbol derivative** of the affine-link representation. -/
def affD2rE (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (b : Fin (2 + 1)) (u : Fin (2 + 1) → ℝ)
    (η : P2Vec r) : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ) :=
  Sum.elim (fun p => linD2r (Δ n 0) (Δ n 1 * (2 * L n - lamA a η0 p.1)) b u)
    fun _ => if b = 2 then (Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 else 0

/-- **The local set** `𝒰ₙ = {|Δ₀u₀| ≤ 1, |2LΔ₁u₁| ≤ 1, |Δ₁u₁| ≤ εₙ, |Δₑuₑ/σ₀²| ≤ 1}`. -/
def affU (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (εn : ℕ → ℝ) (n : ℕ) : Set (Fin (2 + 1) → ℝ) :=
  {u | |Δ n 0 * u 0| ≤ 1 ∧ |2 * L n * Δ n 1 * u 1| ≤ 1 ∧ |Δ n 1 * u 1| ≤ εn n ∧ |Δ n 2 / σ0sq * u 2| ≤ 1}

/-- The factor `E = e²e^{εₙ|λ|}`. -/
def affE (εn : ℕ → ℝ) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp 2 * Real.exp (εn n * |lamA a η0 ω|)

/-- The field envelopes: `E` for `τ`, `E·|2Lₙ − λ|` for `β`, `0` for the noise coordinate. -/
def affFieldEnv (L : ℕ → ℝ) (εn : ℕ → ℝ) (n : ℕ) (b : Fin (2 + 1)) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if b = 0 then affE a η0 εn n ω else if b = 1 then affE a η0 εn n ω * |2 * L n - lamA a η0 ω| else 0

/-- The noise envelopes: `e/σ₀²` for the noise coordinate, `0` otherwise. -/
def affNoiseEnv (σ0sq : ℝ) (b : Fin (2 + 1)) : ℝ := if b = 2 then Real.exp 1 / σ0sq else 0

/-- **The envelopes** `affFieldEnv ⊕ affNoiseEnv`. -/
def affEnv (L : ℕ → ℝ) (σ0sq : ℝ) (εn : ℕ → ℝ) (n : ℕ) (b : Fin (2 + 1)) :
    (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
  Sum.elim (fun p => affFieldEnv a η0 L εn n b p.1) fun _ => affNoiseEnv σ0sq b

lemma one_le_affE (εn : ℕ → ℝ) (hε : ∀ n, 0 ≤ εn n) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) :
    1 ≤ affE a η0 εn n ω := by
  unfold affE
  have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have h2 : 1 ≤ Real.exp (εn n * |lamA a η0 ω|) := Real.one_le_exp (mul_nonneg (hε n) (abs_nonneg _))
  nlinarith

lemma affFieldEnv_nonneg (L : ℕ → ℝ) (εn : ℕ → ℝ) (hε : ∀ n, 0 ≤ εn n) (n : ℕ) (b : Fin (2 + 1))
    (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ affFieldEnv a η0 L εn n b ω := by
  have := one_le_affE a η0 εn hε n ω
  unfold affFieldEnv
  split_ifs <;> positivity

lemma affEnv_nonneg (L : ℕ → ℝ) (σ0sq : ℝ) (hσ : 0 < σ0sq) (εn : ℕ → ℝ) (hε : ∀ n, 0 ≤ εn n) (n : ℕ)
    (b : Fin (2 + 1)) (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ) : 0 ≤ affEnv a η0 L σ0sq εn n b z := by
  cases z with
  | inl p => exact affFieldEnv_nonneg a η0 L εn hε n b p.1
  | inr j => unfold affEnv affNoiseEnv; split_ifs <;> simp [Sum.elim_inr] <;> positivity

/-- `Δ_b·m_b = E·|Dg e_b|` on the field part. -/
lemma mul_affFieldEnv (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (εn : ℕ → ℝ) (n : ℕ)
    (b : Fin (2 + 1)) (ω : EuclideanSpace ℝ (Fin d)) :
    Δ n b * affFieldEnv a η0 L εn n b ω =
      affE a η0 εn n ω * |linGD (Δ n 0) (Δ n 1 * (2 * L n - lamA a η0 ω)) (Pi.single b 1)| := by
  rw [linGD_apply]
  fin_cases b
  · simp [affFieldEnv, abs_of_pos (hΔ n 0)]; ring
  · simp [affFieldEnv, abs_mul, abs_of_pos (hΔ n 1)]; ring
  · simp [affFieldEnv]

/-- `e^{gₙ(u)} ≤ E` on `𝒰ₙ`. -/
lemma exp_linG_le (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (εn : ℕ → ℝ) (n : ℕ)
    {u : Fin (2 + 1) → ℝ} (hu : u ∈ affU L Δ σ0sq εn n) (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp (linG (Δ n 0) (Δ n 1 * (2 * L n - lamA a η0 ω)) u) ≤ affE a η0 εn n ω := by
  obtain ⟨hu0, hu1, hu2, -⟩ := hu
  unfold affE
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e : linG (Δ n 0) (Δ n 1 * (2 * L n - lamA a η0 ω)) u =
      Δ n 0 * u 0 + 2 * L n * Δ n 1 * u 1 - (Δ n 1 * u 1) * lamA a η0 ω := by
    simp only [linG]; ring
  rw [e]
  have h3 : -((Δ n 1 * u 1) * lamA a η0 ω) ≤ εn n * |lamA a η0 ω| := by
    have := abs_mul (Δ n 1 * u 1) (lamA a η0 ω)
    have h4 : |Δ n 1 * u 1| * |lamA a η0 ω| ≤ εn n * |lamA a η0 ω| :=
      mul_le_mul_of_nonneg_right hu2 (abs_nonneg _)
    linarith [neg_abs_le ((Δ n 1 * u 1) * lamA a η0 ω), neg_le_abs ((Δ n 1 * u 1) * lamA a η0 ω)]
  linarith [le_abs_self (Δ n 0 * u 0), le_abs_self (2 * L n * Δ n 1 * u 1)]

/-- **(V2) for the affine-link representation** on `affU` (`εₙ < h`), with the envelopes `affEnv` and `C_b = 1`:
derivatives and the two bound clauses, at every point. -/
theorem affRep_V2 (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (Me : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (n : ℕ) (hεh : εn n < Wq.h) :
    let R := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq) Me
    ∀ u ∈ affU L Δ σ0sq εn n, ∀ z,
      HasFDerivAt (fun v => R.r n v R.η₀ z) (R.Dr n u R.η₀ z) u ∧
      (∀ b, HasFDerivAt (fun v => R.Dr n v R.η₀ z (Pi.single b 1)) (R.D2r n b u R.η₀ z) u) ∧
      (∀ b, |R.Dr n u R.η₀ z (Pi.single b 1)| ≤ 1 * (Δ n b * affEnv a η0 L σ0sq εn n b z)) ∧
      (∀ b c, |R.D2r n b u R.η₀ z (Pi.single c 1)| ≤
        1 * ((Δ n b * affEnv a η0 L σ0sq εn n b z) * (Δ n c * affEnv a η0 L σ0sq εn n c z))) := by
  intro R u hu z
  have hRnn : ∀ e : Fin (2 + 1), 0 ≤ Δ n e * affEnv a η0 L σ0sq εn n e z := fun e =>
    mul_nonneg (hΔ n e).le (affEnv_nonneg a η0 L σ0sq hσ εn hε0 n e z)
  cases z with
  | inl p =>
    set A := Δ n 0
    set Bc := Δ n 1 * (2 * L n - lamA a η0 p.1)
    -- near `u`, the field symbol is `e^g − 1`
    have hopen : {v : Fin (2 + 1) → ℝ | -(Wq.h) < Δ n 1 * v 1} ∈ 𝓝 u := by
      refine IsOpen.mem_nhds (isOpen_lt continuous_const ((continuous_apply 1).const_mul _)) ?_
      have := (abs_le.1 hu.2.2.1).1
      show -(Wq.h) < Δ n 1 * u 1
      linarith
    have hev : (fun v => R.r n v R.η₀ (Sum.inl p)) =ᶠ[𝓝 u] fun v => Real.exp (linG A Bc v) - 1 := by
      filter_upwards [hopen] with v hv
      have h := affNlBeta_ratio a ha hdm hmβ Wq τ0 η0 L Δ n (WithLp.toLp 2 v) p.1 hv.le
      exact congrArg (· - 1) h
    have hE := exp_linG_le a η0 L Δ σ0sq εn n hu p.1
    have hE1 := one_le_affE a η0 εn hε0 n p.1
    have hDr : ∀ b, |R.Dr n u R.η₀ (Sum.inl p) (Pi.single b 1)| =
        Real.exp (linG A Bc u) * |linGD A Bc (Pi.single b 1)| := fun b => by
      change |linDr A Bc u (Pi.single b 1)| = _
      rw [linDr_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    have henv : ∀ b, Δ n b * affEnv a η0 L σ0sq εn n b (Sum.inl p) =
        affE a η0 εn n p.1 * |linGD A Bc (Pi.single b 1)| := fun b =>
      mul_affFieldEnv a η0 L Δ hΔ εn n b p.1
    refine ⟨(hasFDerivAt_linR A Bc u).congr_of_eventuallyEq hev, fun b => hasFDerivAt_linDr A Bc b u,
      fun b => ?_, fun b c => ?_⟩
    · rw [hDr, henv, one_mul]
      exact mul_le_mul_of_nonneg_right hE (abs_nonneg _)
    · change |linD2r A Bc b u (Pi.single c 1)| ≤ _
      rw [linD2r_apply, henv, henv, one_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have hx := abs_nonneg (linGD A Bc (Pi.single b 1))
      have hy := abs_nonneg (linGD A Bc (Pi.single c 1))
      have hEE : Real.exp (linG A Bc u) ≤ affE a η0 εn n p.1 * affE a η0 εn n p.1 := by nlinarith
      calc Real.exp (linG A Bc u) * (|linGD A Bc (Pi.single b 1)| * |linGD A Bc (Pi.single c 1)|)
          ≤ (affE a η0 εn n p.1 * affE a η0 εn n p.1) *
              (|linGD A Bc (Pi.single b 1)| * |linGD A Bc (Pi.single c 1)|) :=
            mul_le_mul_of_nonneg_right hEE (mul_nonneg hx hy)
        _ = _ := by ring
  | inr j =>
    have hu3 := hu.2.2.2
    have hr : (fun v => R.r n v R.η₀ (Sum.inr j)) = fun v : Fin 3 → ℝ => Real.exp (Δ n 2 / σ0sq * v 2) - 1 := by
      funext v
      show σ0sq * Real.exp (Δ n (Fin.last 2) * v (Fin.last 2) / σ0sq) / σ0sq - 1 = _
      rw [mul_div_cancel_left₀ _ hσ.ne']
      have e : (Fin.last 2 : Fin (2 + 1)) = 2 := rfl
      rw [e]; ring_nf
    have hR0 : ∀ b c, 0 ≤ 1 * ((Δ n b * affEnv a η0 L σ0sq εn n b (Sum.inr j)) *
        (Δ n c * affEnv a η0 L σ0sq εn n c (Sum.inr j))) := fun b c => by
      have := hRnn b; have := hRnn c; positivity
    have hm2 : affEnv (d := d) a η0 L σ0sq εn n 2 (Sum.inr j) = Real.exp 1 / σ0sq := by
      simp [affEnv, affNoiseEnv]
    have hx : Real.exp (Δ n 2 / σ0sq * u 2) ≤ Real.exp 1 := Real.exp_le_exp.2 ((le_abs_self _).trans hu3)
    have hC : 0 < Δ n 2 / σ0sq := div_pos (hΔ n 2) hσ
    refine ⟨?_, fun b => ?_, fun b => ?_, fun b c => ?_⟩
    · rw [hr]; exact hasFDerivAt_noiseR _ u
    · exact hasFDerivAt_noiseDr _ b u
    · change |Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Pi.single b (1 : ℝ) : Fin 3 → ℝ) 2| ≤ _
      by_cases hb : b = 2
      · subst hb
        rw [hm2, Pi.single_eq_same, mul_one, one_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hC]
        have e : Δ n 2 * (Real.exp 1 / σ0sq) = Real.exp 1 * (Δ n 2 / σ0sq) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hx hC.le
      · have h0 : (Pi.single b (1 : ℝ) : Fin 3 → ℝ) 2 = 0 := Pi.single_eq_of_ne (Ne.symm hb) _
        rw [h0, mul_zero, abs_zero, one_mul]
        exact hRnn b
    · by_cases hbc : b = 2 ∧ c = 2
      · obtain ⟨hb, hc⟩ := hbc
        subst hb; subst hc
        change |Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq) *
          (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2| ≤ _
        rw [hm2, Pi.single_eq_same, mul_one, one_mul]
        have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        rw [abs_of_pos (by positivity)]
        have e : Δ n 2 * (Real.exp 1 / σ0sq) * (Δ n 2 * (Real.exp 1 / σ0sq)) =
          Real.exp 1 * Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := by ring
        rw [e]
        have hCC : 0 < (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq) := by positivity
        calc Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)
            = Real.exp (Δ n 2 / σ0sq * u 2) * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := by ring
          _ ≤ Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := mul_le_mul_of_nonneg_right hx hCC.le
          _ ≤ Real.exp 1 * Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := by nlinarith
      · have h0 : R.D2r n b u R.η₀ (Sum.inr j) (Pi.single c 1) = 0 := by
          by_cases hb : b = 2
          · have hc : c ≠ 2 := fun hc => hbc ⟨hb, hc⟩
            subst hb
            change Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq) *
              (Pi.single c (1 : ℝ) : Fin 3 → ℝ) 2 = 0
            rw [Pi.single_eq_of_ne (Ne.symm hc), mul_zero]
          · change (if b = 2 then _ else (0 : (Fin (2 + 1) → ℝ) →L[ℝ] ℝ)) (Pi.single c 1) = 0
            rw [ite_eq_right hb]; rfl
        rw [h0, abs_zero]; exact hR0 b c

end Family

end MLEJets.NlBetaW
