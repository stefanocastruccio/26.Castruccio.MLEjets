import MLEJets.NlBetaAffI24

/-!
# `prop:nlbeta`(b),(c): the affine-link representation with the enlarged envelope `e^s·e^{κₙ|λ|}`

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) and of the near region in (c) (l. 594–602): on the near region
`{|β−β₀| < 2C₀/L}` the ratio is `f_p/f₀ ≤ C(1+|ω|)^{κₙ}` with `κₙ = 4C₀/L`, and the envelopes of `thm:lk-verify` are
`C_*Δ_a m_a e_n`, `e_n = (1+|ω|)^{κₙ}`. For the affine link and `C₀ = 2` this is the envelope
`e^s·Δ_b·affEnv(κ)` with `κₙ = min(max(Δₙ₁^{1/2}, 8/Lₙ), ε̄)` (`= max(affEps, 8/L)` capped at `ε̄ = (2β₀−d)/16`, so
`= 8/L` eventually) and the constant `e^s`, `s ≥ T₀ + 6` (`|Δ₀u₀| ≤ T₀`, `|2LΔ₁u₁| ≤ 8`).

* `affKap`: the exponent; `affUK`: the local set `{|Δ₀u₀| + |2LΔ₁u₁| ≤ s+2, |Δ₁u₁| ≤ κₙ, |Δₑuₑ/σ₀²| ≤ s+1}`;
* **`affRep_V2K`**: the pointwise (V2) on `affUK` with `C_b = e^s`;
* **`affPow_weight_leB`**, **`affFieldEnv_momentsB`** (copies of `affPow_weight_le`, `affFieldEnv_moments` with
  `εₙ log(1+N) ≤ Bε` and `e^{8Bε}` in place of `≤ 1`, `e⁸`): needed since `κₙ log(1+N) → 8`, not `≤ 1`;
* **`affRep_localMK`**: `LocalM` with `M = e^s·Δ·affEnv` (copy of `affRep_localM` with `C_b = C_s = e^s`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
  GaussianLean.L2Compression GaussianLean.L2Noisy

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The exponent** `κₙ = min(max(Δₙ₁^{1/2}, 8/Lₙ), ε̄)`. -/
def affKap (Δ : ℕ → Fin (2 + 1) → ℝ) (L : ℕ → ℝ) (εb : ℝ) (n : ℕ) : ℝ :=
  min (max (Real.sqrt (Δ n 1)) (8 / L n)) εb

lemma affKap_nonneg (Δ : ℕ → Fin (2 + 1) → ℝ) (L : ℕ → ℝ) {εb : ℝ} (hεb : 0 ≤ εb) (n : ℕ) :
    0 ≤ affKap Δ L εb n :=
  le_min ((Real.sqrt_nonneg _).trans (le_max_left _ _)) hεb

lemma affKap_le (Δ : ℕ → Fin (2 + 1) → ℝ) (L : ℕ → ℝ) (εb : ℝ) (n : ℕ) : affKap Δ L εb n ≤ εb := min_le_right _ _

lemma affEps_le_affKap (Δ : ℕ → Fin (2 + 1) → ℝ) (L : ℕ → ℝ) (εb : ℝ) (n : ℕ) : affEps Δ εb n ≤ affKap Δ L εb n :=
  min_le_min_right _ (le_max_left _ _)

/-- **The local set of the enlarged envelope**. -/
def affUK (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (s : ℝ) (εn : ℕ → ℝ) (n : ℕ) : Set (Fin (2 + 1) → ℝ) :=
  {u | |Δ n 0 * u 0| + |2 * L n * Δ n 1 * u 1| ≤ s + 2 ∧ |Δ n 1 * u 1| ≤ εn n ∧ |Δ n 2 / σ0sq * u 2| ≤ s + 1}

/-- `e^{gₙ(u)} ≤ e^s·E` on `affUK`. -/
lemma exp_linG_leK (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq s : ℝ) (εn : ℕ → ℝ) (n : ℕ)
    {u : Fin (2 + 1) → ℝ} (hu : u ∈ affUK L Δ σ0sq s εn n) (ω : EuclideanSpace ℝ (Fin d)) :
    Real.exp (linG (Δ n 0) (Δ n 1 * (2 * L n - lamA a η0 ω)) u) ≤ Real.exp s * affE a η0 εn n ω := by
  obtain ⟨hu0, hu2, -⟩ := hu
  unfold affE
  rw [← Real.exp_add, ← Real.exp_add]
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

/-- **(V2) for the affine-link representation with the enlarged envelope** on `affUK` (`εₙ < h`), `C_b = e^s`. -/
theorem affRep_V2K (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (Me : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (n : ℕ) (hεh : εn n < (β0 - βm) / 2) :
    let R := (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq) Me
    ∀ u ∈ affUK L Δ σ0sq s εn n, ∀ z,
      HasFDerivAt (fun v => R.r n v R.η₀ z) (R.Dr n u R.η₀ z) u ∧
      (∀ b, HasFDerivAt (fun v => R.Dr n v R.η₀ z (Pi.single b 1)) (R.D2r n b u R.η₀ z) u) ∧
      (∀ b, |R.Dr n u R.η₀ z (Pi.single b 1)| ≤ Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z)) ∧
      (∀ b c, |R.D2r n b u R.η₀ z (Pi.single c 1)| ≤
        Real.exp s * ((Δ n b * affEnv a η0 L σ0sq εn n b z) * (Δ n c * affEnv a η0 L σ0sq εn n c z))) := by
  intro R u hu z
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hRnn : ∀ e : Fin (2 + 1), 0 ≤ Δ n e * affEnv a η0 L σ0sq εn n e z := fun e =>
    mul_nonneg (hΔ n e).le (affEnv_nonneg a η0 L σ0sq hσ εn hε0 n e z)
  cases z with
  | inl p =>
    set A := Δ n 0
    set Bc := Δ n 1 * (2 * L n - lamA a η0 p.1)
    have hopen : {v : Fin (2 + 1) → ℝ | -((β0 - βm) / 2) < Δ n 1 * v 1} ∈ 𝓝 u := by
      refine IsOpen.mem_nhds (isOpen_lt continuous_const ((continuous_apply 1).const_mul _)) ?_
      have := (abs_le.1 hu.2.1).1
      show -((β0 - βm) / 2) < Δ n 1 * u 1
      linarith
    have hev : (fun v => R.r n v R.η₀ (Sum.inl p)) =ᶠ[𝓝 u] fun v => Real.exp (linG A Bc v) - 1 := by
      filter_upwards [hopen] with v hv
      have h := affNlBeta_ratio a ha hdm hmβ τ0 η0 L Δ n (WithLp.toLp 2 v) p.1 hv.le
      exact congrArg (· - 1) h
    have hE := exp_linG_leK a η0 L Δ σ0sq s εn n hu p.1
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
    · rw [hDr, henv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hE (abs_nonneg _)
    · change |linD2r A Bc b u (Pi.single c 1)| ≤ _
      rw [linD2r_apply, henv, henv, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have hx := abs_nonneg (linGD A Bc (Pi.single b 1))
      have hy := abs_nonneg (linGD A Bc (Pi.single c 1))
      have hEs : 0 ≤ Real.exp s * affE a η0 εn n p.1 := by positivity
      have hEE : Real.exp (linG A Bc u) ≤ Real.exp s * (affE a η0 εn n p.1 * affE a η0 εn n p.1) := by
        calc Real.exp (linG A Bc u) ≤ Real.exp s * affE a η0 εn n p.1 := hE
          _ = Real.exp s * affE a η0 εn n p.1 * 1 := (mul_one _).symm
          _ ≤ Real.exp s * affE a η0 εn n p.1 * affE a η0 εn n p.1 := mul_le_mul_of_nonneg_left hE1 hEs
          _ = _ := by ring
      calc Real.exp (linG A Bc u) * (|linGD A Bc (Pi.single b 1)| * |linGD A Bc (Pi.single c 1)|)
          ≤ (Real.exp s * (affE a η0 εn n p.1 * affE a η0 εn n p.1)) *
              (|linGD A Bc (Pi.single b 1)| * |linGD A Bc (Pi.single c 1)|) :=
            mul_le_mul_of_nonneg_right hEE (mul_nonneg hx hy)
        _ = _ := by ring
  | inr j =>
    have hu3 := hu.2.2
    have hr : (fun v => R.r n v R.η₀ (Sum.inr j)) = fun v : Fin 3 → ℝ => Real.exp (Δ n 2 / σ0sq * v 2) - 1 := by
      funext v
      show σ0sq * Real.exp (Δ n (Fin.last 2) * v (Fin.last 2) / σ0sq) / σ0sq - 1 = _
      rw [mul_div_cancel_left₀ _ hσ.ne']
      have e : (Fin.last 2 : Fin (2 + 1)) = 2 := rfl
      rw [e]; ring_nf
    have hR0 : ∀ b c, 0 ≤ Real.exp s * ((Δ n b * affEnv a η0 L σ0sq εn n b (Sum.inr j)) *
        (Δ n c * affEnv a η0 L σ0sq εn n c (Sum.inr j))) := fun b c => by
      have := hRnn b; have := hRnn c; positivity
    have hm2 : affEnv (d := d) a η0 L σ0sq εn n 2 (Sum.inr j) = Real.exp 1 / σ0sq := by
      simp [affEnv, affNoiseEnv]
    have hx : Real.exp (Δ n 2 / σ0sq * u 2) ≤ Real.exp s * Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 ((le_abs_self _).trans hu3)
    have hC : 0 < Δ n 2 / σ0sq := div_pos (hΔ n 2) hσ
    refine ⟨?_, fun b => ?_, fun b => ?_, fun b c => ?_⟩
    · rw [hr]; exact hasFDerivAt_noiseR _ u
    · exact hasFDerivAt_noiseDr _ b u
    · change |Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Pi.single b (1 : ℝ) : Fin 3 → ℝ) 2| ≤ _
      by_cases hb : b = 2
      · subst hb
        rw [hm2, Pi.single_eq_same, mul_one, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hC]
        have e : Real.exp s * (Δ n 2 * (Real.exp 1 / σ0sq)) = Real.exp s * Real.exp 1 * (Δ n 2 / σ0sq) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hx hC.le
      · have h0 : (Pi.single b (1 : ℝ) : Fin 3 → ℝ) 2 = 0 := Pi.single_eq_of_ne (Ne.symm hb) _
        rw [h0, mul_zero, abs_zero]
        exact mul_nonneg (Real.exp_pos _).le (hRnn b)
    · by_cases hbc : b = 2 ∧ c = 2
      · obtain ⟨hb, hc⟩ := hbc
        subst hb; subst hc
        change |Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq) *
          (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2| ≤ _
        rw [hm2, Pi.single_eq_same, mul_one]
        have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        rw [abs_of_pos (by positivity)]
        have e : Real.exp s * (Δ n 2 * (Real.exp 1 / σ0sq) * (Δ n 2 * (Real.exp 1 / σ0sq))) =
          Real.exp s * Real.exp 1 * Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := by ring
        rw [e]
        have hCC : 0 < (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq) := by positivity
        have hse : 0 ≤ Real.exp s * Real.exp 1 := by positivity
        calc Real.exp (Δ n 2 / σ0sq * u 2) * (Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)
            = Real.exp (Δ n 2 / σ0sq * u 2) * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := by ring
          _ ≤ Real.exp s * Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := mul_le_mul_of_nonneg_right hx hCC.le
          _ ≤ Real.exp s * Real.exp 1 * Real.exp 1 * ((Δ n 2 / σ0sq) * (Δ n 2 / σ0sq)) := by
              refine mul_le_mul_of_nonneg_right ?_ hCC.le
              calc Real.exp s * Real.exp 1 = Real.exp s * Real.exp 1 * 1 := (mul_one _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 hse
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

/-- **The weight bound**: with `εₙ ≤ (2β₀−d)/16`, `εₙ log(1+N) ≤ Bε`, `K = N^{2β₀}`, `N ≥ 1`, `k ≤ 4`:
`(1+|ω|)^{2kεₙ}min(C₀, Kf₀/σ₀²) ≤ e^{8Bε} min(max(C₀, c), max(C₀2^{s'}, c)N^{s'}(1+|ω|)^{-s'})`, `c = C₀(f)/σ₀²`,
`s' = β₀ + d/2`. -/
theorem affPow_weight_leB (Bε : ℝ) (K : ℕ → ℕ) (σ0sq : ℝ) (hσ : 0 < σ0sq) (εn : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ εn n)
    (hεb : ∀ n, εn n ≤ (2 * β0 - d) / 16) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (n : ℕ) (N : ℝ) (hN : 1 ≤ N)
    (hK : (K n : ℝ) = N ^ (2 * β0)) (hεN : εn n * Real.log (1 + N) ≤ Bε) (k : ℕ) (hk : k ≤ 4)
    (ω : EuclideanSpace ℝ (Fin d)) :
    ((1 + ‖ω‖) ^ (2 * εn n)) ^ k * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)
      ≤ Real.exp (8 * Bε) * min (max C₀ ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).C0 / σ0sq))
        (max (C₀ * 2 ^ (β0 + d / 2)) ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).C0 / σ0sq) *
          N ^ (β0 + d / 2) * (1 + ‖ω‖) ^ (-(β0 + d / 2))) := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set c := P.C0 / σ0sq
  have hc : 0 ≤ c := by have := P.C0_pos; positivity
  set s' := β0 + (d : ℝ) / 2
  set δ := β0 - (d : ℝ) / 2
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hδ : 0 ≤ δ := by simp only [δ]; linarith
  have hs' : 0 ≤ s' := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; simp only [s']; linarith
  have h2β : 2 * β0 = s' + δ := by simp only [s', δ]; ring
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg _
  set t := 1 + x
  have ht1 : 1 ≤ t := by simp only [t]; linarith
  have ht0 : 0 < t := by linarith
  have hN0 : 0 < N := by linarith
  set T := 1 + N
  have hT0 : 0 < T := by simp only [T]; linarith
  set e := 2 * εn n * k
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have he0 : 0 ≤ e := mul_nonneg (mul_nonneg (by norm_num) (hε0 n)) (Nat.cast_nonneg _)
  have heδ : e ≤ δ := by
    have := hεb n; have := hε0 n
    have : 2 * εn n * k ≤ 8 * εn n := by nlinarith
    simp only [e, δ]; linarith
  have hq : ((1 + ‖ω‖) ^ (2 * εn n)) ^ k = t ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
  rw [hq]
  have hTe : T ^ e ≤ Real.exp (8 * Bε) := by
    rw [Real.rpow_def_of_pos hT0]
    refine Real.exp_le_exp.2 ?_
    have hl : 0 ≤ Real.log T := Real.log_nonneg (by simp only [T]; linarith)
    have : Real.log T * e ≤ 8 * (εn n * Real.log T) := by
      have := hε0 n
      have : 2 * εn n * k * Real.log T ≤ 8 * εn n * Real.log T := by
        refine mul_le_mul_of_nonneg_right ?_ hl; nlinarith
      simp only [e]; linarith
    linarith
  have hw0 : 0 ≤ min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) :=
    le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hσ.le)
  have hwC : min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C₀ := min_le_left _ _
  have hwA : min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ c * N ^ (2 * β0) * t ^ (-(2 * β0)) := by
    refine (min_le_right _ _).trans ?_
    have hf : P.f0 ω ≤ P.C0 * t ^ (-(2 * β0)) := P.hi ω
    rw [hK]
    calc N ^ (2 * β0) * P.f0 ω / σ0sq ≤ N ^ (2 * β0) * (P.C0 * t ^ (-(2 * β0))) / σ0sq :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) hσ.le
      _ = c * N ^ (2 * β0) * t ^ (-(2 * β0)) := by simp only [c]; ring
  have hA0 : 0 ≤ max (C₀ * 2 ^ s') c := le_max_of_le_right hc
  rcases le_or_gt x N with hxN | hxN
  · -- low frequencies
    have htT : t ≤ T := by simp only [t, T]; linarith
    have hte : t ^ e ≤ Real.exp (8 * Bε) := (Real.rpow_le_rpow ht0.le htT he0).trans hTe
    have hC1 : C₀ ≤ max C₀ c := le_max_left _ _
    have hC2 : C₀ ≤ max (C₀ * 2 ^ s') c * N ^ s' * t ^ (-s') := by
      have ht2 : t ≤ 2 * N := by simp only [t]; linarith
      have hts : t ^ s' ≤ 2 ^ s' * N ^ s' := by
        rw [← Real.mul_rpow (by norm_num) hN0.le]; exact Real.rpow_le_rpow ht0.le ht2 hs'
      have hinv : t ^ (-s') * t ^ s' = 1 := by
        rw [← Real.rpow_add ht0]; simp
      have htp : 0 < t ^ (-s') := Real.rpow_pos_of_pos ht0 _
      calc C₀ = C₀ * (t ^ (-s') * t ^ s') := by rw [hinv, mul_one]
        _ ≤ C₀ * (t ^ (-s') * (2 ^ s' * N ^ s')) := by gcongr
        _ = (C₀ * 2 ^ s') * N ^ s' * t ^ (-s') := by ring
        _ ≤ max (C₀ * 2 ^ s') c * N ^ s' * t ^ (-s') := by
            gcongr; exact le_max_left _ _
    calc t ^ e * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ Real.exp (8 * Bε) * C₀ :=
          mul_le_mul hte hwC hw0 (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hC1 hC2) (Real.exp_pos _).le
  · -- high frequencies
    have hTt : T ≤ t := by simp only [t, T]; linarith
    have hNT : N ≤ T := by simp only [T]; linarith
    have hsplit : t ^ e * t ^ (-(2 * β0)) = t ^ (-s') * t ^ (e - δ) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, h2β]; congr 1; ring
    have h1 : t ^ (e - δ) ≤ T ^ (e - δ) := Real.rpow_le_rpow_of_nonpos hT0 hTt (by linarith)
    have h2 : T ^ (e - δ) ≤ Real.exp (8 * Bε) * N ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hT0]
      exact mul_le_mul hTe (Real.rpow_le_rpow_of_nonpos hN0 hNT (by linarith)) (by positivity) (by positivity)
    have hNs : N ^ (2 * β0) * N ^ (-δ) = N ^ s' := by
      rw [← Real.rpow_add hN0, h2β]; congr 1; ring
    have hmain : t ^ e * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ Real.exp (8 * Bε) * (c * N ^ s' * t ^ (-s')) := by
      calc t ^ e * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ t ^ e * (c * N ^ (2 * β0) * t ^ (-(2 * β0))) :=
            mul_le_mul_of_nonneg_left hwA (by positivity)
        _ = c * N ^ (2 * β0) * (t ^ (-s') * t ^ (e - δ)) := by rw [← hsplit]; ring
        _ ≤ c * N ^ (2 * β0) * (t ^ (-s') * (Real.exp (8 * Bε) * N ^ (-δ))) := by
            gcongr; exact h1.trans h2
        _ = Real.exp (8 * Bε) * (c * (N ^ (2 * β0) * N ^ (-δ)) * t ^ (-s')) := by ring
        _ = Real.exp (8 * Bε) * (c * N ^ s' * t ^ (-s')) := by rw [hNs]
    refine hmain.trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (Real.exp_pos _).le)
    · have hle : N ^ s' * t ^ (-s') ≤ 1 := by
        have h3 : t ^ (-s') ≤ N ^ (-s') := Real.rpow_le_rpow_of_nonpos hN0 (by linarith) (by linarith)
        calc N ^ s' * t ^ (-s') ≤ N ^ s' * N ^ (-s') := by gcongr
          _ = 1 := by rw [← Real.rpow_add hN0]; simp
      calc c * N ^ s' * t ^ (-s') = c * (N ^ s' * t ^ (-s')) := by ring
        _ ≤ c * 1 := by gcongr
        _ ≤ max C₀ c := by rw [mul_one]; exact le_max_right _ _
    · gcongr; exact le_max_right _ _

/-- **The two moment bounds** for the affine-link field envelopes: `∫m_b²w ≤ CN^d`, `∫m_b⁴w ≤ C(2+log N)²N^d`
whenever `N ≥ 1`, `L = log N`, `K = N^{2β₀}`, `εₙ log(1+N) ≤ Bε`. -/
theorem affFieldEnv_momentsB (Bε : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (σ0sq : ℝ) (hσ : 0 < σ0sq) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (hεb : ∀ n, εn n ≤ (2 * β0 - d) / 16) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (N : ℝ), 1 ≤ N → L n = Real.log N → (K n : ℝ) = N ^ (2 * β0) →
      εn n * Real.log (1 + N) ≤ Bε → ∀ b : Fin (2 + 1),
      ∫ ω, affFieldEnv a η0 L εn n b ω ^ 2 *
        min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C * N ^ d ∧
      ∫ ω, affFieldEnv a η0 L εn n b ω ^ 4 *
        min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤
          C * (2 + Real.log N) ^ 2 * N ^ d := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set c := P.C0 / σ0sq
  have hc : 0 ≤ c := by have := P.C0_pos; positivity
  set s' := β0 + (d : ℝ) / 2
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hs2 : 2 * (s' / 2) = s' := by ring
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  have hβ : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * (s' / 2) := by
    rw [hfin, hs2]; simp only [s']; linarith
  have hd' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa using hd
  obtain ⟨Cm, hCm, hmom⟩ := logEnv_moments_density (volume : Measure (EuclideanSpace ℝ (Fin d))) hd' hβ
    (le_max_of_le_left hC₀ : 0 ≤ max C₀ c) (le_max_of_le_right hc : 0 ≤ max (C₀ * 2 ^ s') c)
  set Cs := affCst a η0 ((2 * β0 - d) / 16)
  have hCs : 0 ≤ Cs := affCst_nonneg a η0 _
  refine ⟨(Cs ^ 2 + Cs ^ 4) * Real.exp (8 * Bε) * Cm, by positivity, fun n N hN hL hK hεN b => ?_⟩
  have hN0 : 0 < N := by linarith
  set W : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => min (max C₀ c) (max (C₀ * 2 ^ s') c * N ^ s' * (1 + ‖ω‖) ^ (-s'))
  have hWm : Measurable W := by
    show Measurable fun ω : EuclideanSpace ℝ (Fin d) =>
      min (max C₀ c) (max (C₀ * 2 ^ s') c * N ^ s' * (1 + ‖ω‖) ^ (-s'))
    fun_prop
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => le_min (le_max_of_le_left hC₀) (by
    have : 0 ≤ max (C₀ * 2 ^ s') c := le_max_of_le_right hc; positivity)
  have hWC : ∀ ω, W ω ≤ max C₀ c := fun ω => min_le_left _ _
  have hWA : ∀ ω, W ω ≤ max (C₀ * 2 ^ s') c * N ^ (2 * (s' / 2)) * (1 + ‖ω‖) ^ (-(2 * (s' / 2))) := fun ω => by
    rw [hs2]; exact min_le_right _ _
  obtain ⟨h2, h4⟩ := hmom N W hN hWm hW0 hWC hWA
  rw [hfin, Real.rpow_natCast] at h2 h4
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω =>
    le_min hC₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hσ.le)
  -- the pointwise bound for `k ≤ 4`
  have hpt : ∀ k : ℕ, k ≤ 4 → ∀ ω, affFieldEnv a η0 L εn n b ω ^ k * w ω ≤
      (Cs ^ k * Real.exp (8 * Bε)) * (lamE N⁻¹ ω ^ k * W ω) := fun k hk ω => by
    have hF0 := affFieldEnv_nonneg a η0 L εn hε0 n b ω
    have hF := affFieldEnv_le_lamE a ha η0 L εn ((2 * β0 - d) / 16) hε0 hεb n N hN0 hL b ω
    have hwt := affPow_weight_leB a ha hdm hmβ τ0 η0 Bε K σ0sq hσ εn hε0 hεb C₀ hC₀ n N hN hK hεN k hk ω
    calc affFieldEnv a η0 L εn n b ω ^ k * w ω
        ≤ (Cs * (1 + ‖ω‖) ^ (2 * εn n) * lamE N⁻¹ ω) ^ k * w ω :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF0 hF k) (hw0 ω)
      _ = Cs ^ k * lamE N⁻¹ ω ^ k * (((1 + ‖ω‖) ^ (2 * εn n)) ^ k * w ω) := by ring
      _ ≤ Cs ^ k * lamE N⁻¹ ω ^ k * (Real.exp (8 * Bε) * W ω) := by
          have := one_le_lamE N⁻¹ ω
          exact mul_le_mul_of_nonneg_left hwt (by positivity)
      _ = (Cs ^ k * Real.exp (8 * Bε)) * (lamE N⁻¹ ω ^ k * W ω) := by ring
  have hmeasF : ∀ k : ℕ, AEStronglyMeasurable (fun ω => affFieldEnv a η0 L εn n b ω ^ k * w ω) volume := fun k =>
    (((measurable_affFieldEnv a η0 L εn n b).pow_const k).mul
      (measurable_const.min ((measurable_const.mul P.f0_meas).div_const _))).aestronglyMeasurable
  -- from the lower integral to the integral
  have hint : ∀ k : ℕ, k ≤ 4 → ∀ B : ℝ, 0 ≤ B →
      ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ k * W ω) ≤ ENNReal.ofReal B →
      ∫ ω, affFieldEnv a η0 L εn n b ω ^ k * w ω ≤ (Cs ^ k * Real.exp (8 * Bε)) * B := fun k hk B hB hle => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω =>
      mul_nonneg (pow_nonneg (affFieldEnv_nonneg a η0 L εn hε0 n b ω) k) (hw0 ω)) (hmeasF k)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ ω, ENNReal.ofReal (affFieldEnv a η0 L εn n b ω ^ k * w ω)
        ≤ ∫⁻ ω, ENNReal.ofReal (Cs ^ k * Real.exp (8 * Bε)) * ENNReal.ofReal (lamE N⁻¹ ω ^ k * W ω) :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt k hk ω)
      _ = ENNReal.ofReal (Cs ^ k * Real.exp (8 * Bε)) * ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ k * W ω) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Cs ^ k * Real.exp (8 * Bε)) * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal ((Cs ^ k * Real.exp (8 * Bε)) * B) := (ENNReal.ofReal_mul (by positivity)).symm
  have hNd : 0 ≤ N ^ d := by positivity
  have hΛ : 0 ≤ (2 + Real.log N) ^ 2 := sq_nonneg _
  have e8 : 0 ≤ Real.exp (8 * Bε) := (Real.exp_pos _).le
  constructor
  · refine (hint 2 (by norm_num) _ (by positivity) h2).trans ?_
    have : Cs ^ 2 ≤ Cs ^ 2 + Cs ^ 4 := by have : 0 ≤ Cs ^ 4 := by positivity
                                          linarith
    calc Cs ^ 2 * Real.exp (8 * Bε) * (Cm * N ^ d) = (Cs ^ 2 * Real.exp (8 * Bε) * Cm) * N ^ d := by ring
      _ ≤ ((Cs ^ 2 + Cs ^ 4) * Real.exp (8 * Bε) * Cm) * N ^ d := by gcongr
  · refine (hint 4 le_rfl _ (by positivity) h4).trans ?_
    have : Cs ^ 4 ≤ Cs ^ 2 + Cs ^ 4 := by have : 0 ≤ Cs ^ 2 := by positivity
                                          linarith
    calc Cs ^ 4 * Real.exp (8 * Bε) * (Cm * (2 + Real.log N) ^ 2 * N ^ d) =
          (Cs ^ 4 * Real.exp (8 * Bε) * Cm) * (2 + Real.log N) ^ 2 * N ^ d := by ring
      _ ≤ ((Cs ^ 2 + Cs ^ 4) * Real.exp (8 * Bε) * Cm) * (2 + Real.log N) ^ 2 * N ^ d := by gcongr

/-- **`LocalM` for the affine-link representation with the enlarged envelope** (any norming `Δ`), `M = e^s·Δ·affEnv`
(`C_b = C_s = e^s`), from scalar integral asymptotics of the field envelope, the noise clause and the local sup. -/
theorem affRep_localMK (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (εn : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ εn n) (hεh : ∀ᶠ n in atTop, εn n < (β0 - βm) / 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ affUK L Δ σ0sq s εn n)
    (hint : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ n (b : Fin (2 + 1)) (k : ℕ), k ≤ 4 → Integrable (fun ω =>
      affFieldEnv a η0 L εn n b ω ^ k * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)))
    (hI2 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ b : Fin (2 + 1), Δ n b ^ 2 * ∫ ω,
      affFieldEnv a η0 L εn n b ω ^ 2 * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C)
    (hI4 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ b : Fin (2 + 1), Tendsto (fun n => Δ n b ^ 4 * ∫ ω,
      affFieldEnv a η0 L εn n b ω ^ 4 * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)) atTop (𝓝 0))
    {Cn : ℝ} (hnz : (∀ᶠ n in atTop, Δ n 2 ^ 2 * (K n : ℝ) ≤ Cn) ∧ Tendsto (fun n => Δ n 2) atTop (𝓝 0))
    (hloc : ∀ b (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ ω : EuclideanSpace ℝ (Fin d), ‖ω‖ ≤ A →
      Δ n b * affFieldEnv a η0 L εn n b ω ≤ ε) :
    ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
      (fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z))).LocalM := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set Me : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ :=
    fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq εn n b z)
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq) Me
  have hnn : ∀ n b (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ), 0 ≤ Δ n b * affEnv a η0 L σ0sq εn n b z :=
    fun n b z =>
    mul_nonneg (hΔ n b).le (affEnv_nonneg a η0 L σ0sq hσ εn hε0 n b z)
  have hcnn : ∀ b : Fin (2 + 1), 0 ≤ affNoiseEnv σ0sq b := fun b => by
    unfold affNoiseEnv; split_ifs <;> positivity
  have hfnn : ∀ n b ω, 0 ≤ affFieldEnv (d := d) a η0 L εn n b ω := fun n b ω =>
    affFieldEnv_nonneg a η0 L εn hε0 n b ω
  -- the envelope in the `h ⊕ c` form
  have hform : ∀ n b (z : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ), Δ n b * affEnv a η0 L σ0sq εn n b z = Δ n b *
      Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => affFieldEnv a η0 L εn n b p.1)
        (fun _ => affNoiseEnv σ0sq b) z := fun n b z => rfl
  obtain ⟨C₁, hC₁, hIp⟩ := P.noisyRepM_integral_pow_le L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq)
    (affD2rE a η0 L Δ σ0sq) Me hD hxD
  obtain ⟨C₂, hC₂, hL4⟩ := P.noisyRepM_hL4 L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq)
    (affD2rE a η0 L Δ σ0sq) Me hD hxD
  obtain ⟨C₃, hC₃, hIi⟩ := P.noisyRepM_integrable_pow L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq)
    (affD2rE a η0 L Δ σ0sq) Me hD hxD
  obtain ⟨C2, hC2⟩ := hI2 C₁ hC₁
  have hnoise4 : ∀ b : Fin (2 + 1), Tendsto (fun n => Δ n b ^ 4 * affNoiseEnv σ0sq b ^ 4 * (K n : ℝ)) atTop
      (𝓝 0) := by
    intro b
    by_cases hb : b = 2
    · subst hb
      have h2 : Tendsto (fun n => Δ n 2 ^ 2 * affNoiseEnv σ0sq 2 ^ 4) atTop (𝓝 0) := by
        simpa using (hnz.2.pow 2).mul_const (affNoiseEnv σ0sq 2 ^ 4)
      have h3 := h2.mul_const (max Cn 0)
      rw [zero_mul] at h3
      refine squeeze_zero' (Eventually.of_forall fun n => by have := hΔ n 2; have := hcnn 2; positivity) ?_ h3
      filter_upwards [hnz.1] with n hn
      have hc4 : 0 ≤ Δ n 2 ^ 2 * affNoiseEnv σ0sq 2 ^ 4 := by have := hcnn 2; positivity
      calc Δ n 2 ^ 4 * affNoiseEnv σ0sq 2 ^ 4 * (K n : ℝ)
          = (Δ n 2 ^ 2 * affNoiseEnv σ0sq 2 ^ 4) * (Δ n 2 ^ 2 * (K n : ℝ)) := by ring
        _ ≤ (Δ n 2 ^ 2 * affNoiseEnv σ0sq 2 ^ 4) * max Cn 0 :=
            mul_le_mul_of_nonneg_left (hn.trans (le_max_left _ _)) hc4
    · simp [affNoiseEnv, hb]
  refine R.localM_of_logBounds (𝒰 := affUK L Δ σ0sq s εn) hball (Δ := Δ)
    (mₑ := fun n b z => affEnv a η0 L σ0sq εn n b z) (Cb := Real.exp s) (Cs := Real.exp s) (Real.exp_pos s).le
    (by rw [max_eq_left (Real.one_le_exp hs)]) (fun n b z => rfl) hnn
    (fun n b => ((measurable_affEnv a η0 L σ0sq εn n b).const_mul _).aestronglyMeasurable)
    (fun n b u => (measurable_affDr a η0 L Δ σ0sq n u R.η₀ b).aestronglyMeasurable)
    ?_ ?_ ?_ ?_ ?_
  · -- (V2)
    filter_upwards [hεh] with n hn u hu z
    exact affRep_V2K a ha hdm hmβ τ0 η0 s hs L K xd Δ hΔ σ0sq hσ Me εn hε0 n hn u hu z
  · -- `(Δm)⁴Π ∈ L¹`
    intro n b
    simp_rw [hform]
    exact hIi n 4 (Δ n b) _ _ (measurable_affFieldEnv a η0 L εn n b) (hfnn n b) (hcnn b) (hint C₃ hC₃ n b 4 le_rfl)
  · -- `L²` bound
    refine ⟨2 * max C2 0 + (Real.exp 1 / σ0sq) ^ 2 * max Cn 0, ?_⟩
    filter_upwards [hC2, hnz.1] with n hn hk b
    simp_rw [hform]
    refine (hIp n 2 (Δ n b) _ _ (hΔ n b).le (hfnn n b) (hcnn b) (hint C₁ hC₁ n b 2 (by norm_num))).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left ((hn b).trans (le_max_left _ _)) zero_le_two) ?_
    by_cases hb : b = 2
    · subst hb
      have e : affNoiseEnv σ0sq 2 = Real.exp 1 / σ0sq := by simp [affNoiseEnv]
      rw [e]
      calc Δ n 2 ^ 2 * (Real.exp 1 / σ0sq) ^ 2 * (K n : ℝ) = (Real.exp 1 / σ0sq) ^ 2 * (Δ n 2 ^ 2 * (K n : ℝ)) := by
            ring
        _ ≤ (Real.exp 1 / σ0sq) ^ 2 * max Cn 0 :=
            mul_le_mul_of_nonneg_left (hk.trans (le_max_left _ _)) (sq_nonneg _)
    · simp only [affNoiseEnv, hb, ite_false]
      have : 0 ≤ (Real.exp 1 / σ0sq) ^ 2 * max Cn 0 := by positivity
      simpa using this
  · -- (V3)
    intro b
    simp_rw [hform]
    exact hL4 (fun n b ω => affFieldEnv a η0 L εn n b ω) (fun n b => affNoiseEnv σ0sq b) 4 hfnn
      (fun n b => hcnn b) (fun n b => hint C₂ hC₂ n b 4 le_rfl) b (hI4 C₂ hC₂ b) (hnoise4 b)
  · -- local sup
    intro b A ε hε
    have hnz0 : ∀ᶠ n in atTop, Δ n 2 * (Real.exp 1 / σ0sq) ≤ ε := by
      have := (hnz.2.mul_const (Real.exp 1 / σ0sq)).eventually (gt_mem_nhds (a := ε) (by simpa using hε))
      exact this.mono fun n hn => hn.le
    filter_upwards [hloc b A ε hε, hnz0] with n hn hn2 z hz
    cases z with
    | inl p => exact hn p.1 hz
    | inr j =>
      show Δ n b * affNoiseEnv σ0sq b ≤ ε
      by_cases hb : b = 2
      · subst hb; simpa [affNoiseEnv] using hn2
      · simp [affNoiseEnv, hb, hε.le]


end MLEJets.NlBeta
