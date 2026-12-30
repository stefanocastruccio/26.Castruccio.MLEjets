import MLEJets.Bridge.P2CFarHFR1_52w
import MLEJets.W.NlBetaAffUpSmooth

/-!
# (FR2)(iii) at the upper brackets of the four-parameter family, UNIFORMLY in the range

Paper: `supp/tool_far.tex`, proof of `cor:far`(c) ((FR2) from `lem:nlsparse`(a)), on `Θ × H`: the constants of
`lem:nlsparse`(a) depend on the spectral density only through the class constants (density ratio, log-gradient,
power bounds), which are uniform over the range `p₃ = a(η) ∈ [a₋, a₊]` (`a₋ > 0`, `H` compact).

* `fHPlus_52w` (`f⁺ = f_p e^{tX}`, `X = 1+log(1+|ω|)`), `fHPlusS_52w` (smoothed, `X̃ = 2 + ½log(1+|ω|²)`);
* `fHPlusS_eq_52w`, `fHPlus_le_fHPlusS_52w`, `fHPlusS_le_exp_52w`, `fHPlusS_integrable_52w`, `fHPlus_measurable_52w`;
* **`fHPlusS_up_52w`**, **`fHPlus_up_52w`**: the analogues of `affFplusS_up`, `affFplus_up` with constants uniform in
  `p₃ ∈ [a₋, a₊]` (copies of those proofs with the class constants taken at the end points).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks

open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

/-- The upper bracket `f⁺_p = f_p e^{tX}`, `X(ω) = 1 + log(1+|ω|)`. -/
def fHPlus_52w (τ0 β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) (t : ℝ) (p : Fin 4 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fH_52w τ0 β0 L n p ω * Real.exp (t * (1 + Real.log (1 + ‖ω‖)))

/-- The smoothed upper bracket `f̃⁺_p = f_p e^{tX̃}`, `X̃(ω) = 2 + ½log(1+|ω|²)`. -/
def fHPlusS_52w (τ0 β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) (t : ℝ) (p : Fin 4 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fH_52w τ0 β0 L n p ω * Real.exp (t * (2 + Real.log (1 + ‖ω‖ ^ 2) / 2))

variable (τ0 β0 : ℝ) (L : ℕ → ℝ) (n : ℕ)

lemma fHPlus_le_fHPlusS_52w {t : ℝ} (ht : 0 ≤ t) {p : Fin 4 → ℝ} (hp : 0 < p 3) (ω : EuclideanSpace ℝ (Fin d)) :
    fHPlus_52w τ0 β0 L n t p ω ≤ fHPlusS_52w τ0 β0 L n t p ω := by
  unfold fHPlus_52w fHPlusS_52w
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (fH_pos_52w τ0 β0 L n hp ω).le
  exact mul_le_mul_of_nonneg_left (X_le_Xs (norm_nonneg ω)) ht

lemma fHPlusS_eq_52w (t : ℝ) {p : Fin 4 → ℝ} (hp : 0 < p 3) (ω : EuclideanSpace ℝ (Fin d)) :
    fHPlusS_52w τ0 β0 L n t p ω = Real.exp (τ0 + p 0 + 2 * L n * p 1 + 2 * t) *
      (Part1Lower.maternDens (p 3) (β0 + p 1) ω * Part1Lower.maternDens 1 (-(t / 2)) ω) := by
  unfold fHPlusS_52w fH_52w
  have hP : 0 < p 3 + ‖ω‖ ^ 2 := by positivity
  have hQ : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  simp only [Part1Lower.maternDens]
  rw [Real.rpow_def_of_pos hP, Real.rpow_def_of_pos hQ]
  have e1 : ∀ x y z : ℝ, Real.exp x * Real.exp y * Real.exp z = Real.exp (x + y + z) := by
    intro x y z; rw [Real.exp_add, Real.exp_add]
  have e2 : ∀ x y z : ℝ, Real.exp x * (Real.exp y * Real.exp z) = Real.exp (x + y + z) := by
    intro x y z; rw [Real.exp_add, Real.exp_add, mul_assoc]
  rw [e1, e2]
  congr 1
  ring

lemma fHPlusS_le_exp_52w {t : ℝ} (ht : 0 ≤ t) {p : Fin 4 → ℝ} (hp : 0 < p 3) (ω : EuclideanSpace ℝ (Fin d)) :
    fHPlusS_52w τ0 β0 L n t p ω ≤ Real.exp t * fHPlus_52w τ0 β0 L n t p ω := by
  unfold fHPlus_52w fHPlusS_52w
  have h0 := (fH_pos_52w τ0 β0 L n hp ω).le
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
  have := mul_le_mul_of_nonneg_left (Xs_le_X_add_one (norm_nonneg ω)) ht
  linarith

lemma fHPlusS_integrable_52w {t : ℝ} (ht : 0 ≤ t) {p : Fin 4 → ℝ} (hp : 0 < p 3)
    (hν : (d : ℝ) < 2 * ((β0 + p 1) - t / 2)) :
    Integrable (fHPlusS_52w τ0 β0 L n t p : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨hDR, -, -, -, hup⟩ := tilt_class (d := d) hp one_pos (ν := β0 + p 1) (γ := t / 2)
    (by linarith) (by linarith)
  have hgi := integrable_of_power_le hDR.meas (fun ω => (hDR.pos ω).le) hν
    (C := 1 * (2 / min (p 3) 1) ^ (β0 + p 1)) (fun ω => (hup ω).trans_eq (by ring_nf))
  have : (fHPlusS_52w τ0 β0 L n t p : EuclideanSpace ℝ (Fin d) → ℝ) = fun ω =>
      Real.exp (τ0 + p 0 + 2 * L n * p 1 + 2 * t) * (1 * Part1Lower.maternDens (p 3) (β0 + p 1) ω *
        Part1Lower.maternDens 1 (-(t / 2)) ω) := by
    funext ω; rw [fHPlusS_eq_52w τ0 β0 L n t hp]; ring
  rw [this]; exact hgi.const_mul _

lemma fHPlus_measurable_52w (t : ℝ) (p : Fin 4 → ℝ) :
    Measurable (fHPlus_52w τ0 β0 L n t p : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have mA : Measurable fun ω : EuclideanSpace ℝ (Fin d) => p 3 + ‖ω‖ ^ 2 :=
    (measurable_norm.pow_const 2).const_add _
  have mX : Measurable fun ω : EuclideanSpace ℝ (Fin d) => t * (1 + Real.log (1 + ‖ω‖)) :=
    measurable_const.mul (measurable_const.add (measurable_norm.const_add 1).log)
  unfold fHPlus_52w fH_52w Part1Lower.maternDens
  exact (measurable_const.mul (mA.pow_const _)).mul (Real.measurable_exp.comp mX)

lemma fHPlus_pos_52w (t : ℝ) {p : Fin 4 → ℝ} (hp : 0 < p 3) (ω : EuclideanSpace ℝ (Fin d)) :
    0 < fHPlus_52w τ0 β0 L n t p ω :=
  mul_pos (fH_pos_52w τ0 β0 L n hp ω) (Real.exp_pos _)

set_option maxHeartbeats 4000000 in
/-- **FR2 (iii) at the smoothed upper bracket, uniformly in the range `p₃ ∈ [a₋, a₊]`** (`affFplusS_up` with the
class constants of `tilt_class` taken at the end points). -/
theorem fHPlusS_up_52w (hd : 1 ≤ d) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (CW : ℝ) (m : ℕ) {ν₁ ν₂ γ₂ D : ℝ} (hγ₂ : 0 ≤ γ₂) (hν₁ : (d : ℝ) < 2 * (ν₁ - γ₂))
    (hν₂ : 2 * ν₂ < 2 * (m : ℝ) + 2 + d) (hD : 0 < D) {κ₂ κ₁ Ch ph : ℝ} (hκ : 0 < κ₂) (hCh : 0 < Ch)
    (hβ0 : 0 < β0) (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0))) {alo ahi : ℝ} (halo : 0 < alo) :
    ∃ C n₀ : ℝ, 0 ≤ C ∧ ∀ (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (L : ℕ → ℝ) (n : ℕ)
      (t : ℝ) (p : Fin 4 → ℝ) {k : ℕ} (e : Fin k → Fin (K n))
      (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h κ : ℝ),
      IsLPRWeights (fun i => xd n (e i)) u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      n₀ ≤ (K n : ℝ) → h ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc β0 (K n) ^ ph →
      ν₁ ≤ β0 + p 1 → β0 + p 1 ≤ ν₂ → alo ≤ p 3 → p 3 ≤ ahi → 0 ≤ t → t ≤ 2 * γ₂ →
      (1 + nlK β0 κ₁ (K n)) ^ t ≤ D →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β0 (K n) ≤ R →
      ∀ (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 *
            fHPlusS_52w τ0 β0 L n t p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (fHPlusS_52w τ0 β0 L n t p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 *
            fHPlusS_52w τ0 β0 L n t p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          C * nlLsc β0 (K n) ^ (-κ₂) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set Cr : ℝ := (2 * max 1 (1 / alo)) ^ ν₂ * (2 * max 1 (1 / 1)) ^ γ₂
  set Mr : ℝ := 2 * ν₂ + 2 * γ₂
  set Cg : ℝ := 2 * ν₂ * (3 / 2 + 1 / (2 * alo)) + 2 * γ₂ * (3 / 2 + 1 / (2 * 1))
  set cf : ℝ := (max ahi 1) ^ (-ν₂)
  set Cf : ℝ := (2 / min alo 1) ^ ν₂
  have hb2 : (1 : ℝ) ≤ 2 * max 1 (1 / 1) := by norm_num
  have hmin0 : 0 < min alo 1 := lt_min halo one_pos
  have hCr : 0 < Cr := by positivity
  have hcf : 0 < cf := by
    have : 0 < max ahi 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  obtain ⟨C, n₀, hC, HN⟩ := nlsparse_rows_band_tilt (d := d) hχ hne hd a0 hLχ h1 hsupp (Cr := Cr) (Mr := Mr)
    (Cg := Cg) (cf := cf) (Cf := Cf) (a := Mr) (N := d + 2 * ν₂) (b₁ := ν₁ - γ₂) (b₂ := ν₂) hCr le_rfl CW m
    hν₁ hν₂ le_rfl hcf hD (bm := ν₁ - γ₂) (by linarith) le_rfl hκ hβ0 hCh hm (κ₁ := κ₁) (ph := ph)
  refine ⟨C, n₀, hC, fun K xd L n t p k e u K₁ h κ hW hχK hn hh hp1 hp2 hp3 hp3' ht0 ht2 hDn R hR hRL H v hH S hS =>
    ?_⟩
  have hA : 0 < p 3 := lt_of_lt_of_le halo hp3
  set A := p 3 with hAdef
  set ν := β0 + p 1 with hν
  set γ := t / 2 with hγ
  have hν0 : 0 ≤ ν := by linarith
  have hγ0 : 0 ≤ γ := by rw [hγ]; linarith
  have hγ2 : γ ≤ γ₂ := by rw [hγ]; linarith
  obtain ⟨hDR, hLG, hev, hlo, hup⟩ := tilt_class (d := d) hA one_pos hν0 hγ0
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => 1 * Part1Lower.maternDens A ν ω *
    Part1Lower.maternDens 1 (-γ) ω with hg
  set c : ℝ := Real.exp (τ0 + p 0 + 2 * L n * p 1 + 2 * t) with hc
  have hfun : fHPlusS_52w τ0 β0 L n t p = fun ω => c * g ω := by
    funext ω; rw [fHPlusS_eq_52w τ0 β0 L n t hA]; simp only [g, c, ν, γ, A]; ring
  rw [rowsOn_extRows_specCov, hfun]
  rw [normalized_const_mul S _ volume _ g (fun k => lcPt d (2 * Real.pi * R / Lχ) k) (tN2 χ / 2) (Real.exp_pos _)]
  have hmaxA : max 1 (1 / A) ≤ max 1 (1 / alo) :=
    max_le_max le_rfl (one_div_le_one_div_of_le halo hp3)
  have hb1 : (1 : ℝ) ≤ 2 * max 1 (1 / A) := by have := le_max_left (1 : ℝ) (1 / A); linarith
  have hDR' : DensityRatio g Cr Mr := by
    refine hDR.mono ?_ (by simp only [Mr]; linarith)
    simp only [Cr]
    have e1 : (2 * max 1 (1 / A)) ^ ν ≤ (2 * max 1 (1 / alo)) ^ ν₂ :=
      (Real.rpow_le_rpow_of_exponent_le hb1 hp2).trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
    have e2 := Real.rpow_le_rpow_of_exponent_le hb2 hγ2
    have : 0 ≤ (2 * max 1 (1 / A)) ^ ν := by positivity
    have : 0 ≤ (2 * max 1 ((1 : ℝ) / 1)) ^ γ := by positivity
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have hLG' : LogGrad g Cg := by
    refine hLG.mono ?_
    simp only [Cg]
    have h2A : 1 / (2 * A) ≤ 1 / (2 * alo) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have : 0 ≤ 3 / 2 + 1 / (2 * A) := by positivity
    nlinarith
  have hlo' : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * ((ν - γ) + γ))) ≤ g ω := by
    intro ω
    rw [show (ν - γ) + γ = ν by ring]
    refine le_trans ?_ (hlo ω)
    have hm1 : (1 : ℝ) ≤ max ahi 1 := le_max_right _ _
    have hAm : max A 1 ≤ max ahi 1 := max_le_max hp3' le_rfl
    have hA1 : 0 < max A 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have : cf ≤ (max A 1) ^ (-ν) := by
      calc cf ≤ (max ahi 1) ^ (-ν) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
        _ ≤ (max A 1) ^ (-ν) := Real.rpow_le_rpow_of_nonpos hA1 hAm (by linarith)
    have : 0 ≤ (1 + ‖ω‖) ^ (-(2 * ν)) := by positivity
    rw [one_mul]; gcongr
  have hup' : ∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * (ν - γ))) := by
    intro ω
    refine (hup ω).trans ?_
    rw [show -(2 * (ν - γ)) = -(2 * ν) + 2 * γ by ring, one_mul]
    have hb4 : (1 : ℝ) ≤ 2 / min A 1 := by
      rw [le_div_iff₀ (lt_min hA one_pos)]; have := min_le_right A 1; linarith
    have hb4' : 2 / min A 1 ≤ 2 / min alo 1 :=
      div_le_div_of_nonneg_left (by norm_num) hmin0 (min_le_min_right _ hp3)
    have : (2 / min A 1) ^ ν ≤ Cf :=
      (Real.rpow_le_rpow_of_exponent_le hb4 hp2).trans (Real.rpow_le_rpow (by linarith) hb4' (by linarith))
    have : 0 ≤ (1 + ‖ω‖) ^ (-(2 * ν) + 2 * γ) := by positivity
    gcongr
  have hd2 : (d : ℝ) < 2 * (ν - γ) := by linarith
  have hgi : Integrable g :=
    integrable_of_power_le hDR'.meas (fun ω => (hDR'.pos ω).le) hd2 hup'
  have hDn' : (1 + nlK β0 κ₁ (K n)) ^ (2 * γ) ≤ D := by
    rw [show 2 * γ = t by rw [hγ]; ring]; exact hDn
  exact HN (ν - γ) γ (by linarith) (by linarith) hγ0 g hDR' hLG' hev hlo' hup' hDR'.meas hgi
    (fun ω => (hDR'.pos ω).le) (fun i => xd n (e i)) u K₁ h κ hW hχK (K n) hn hh hDn' R hR hRL H v hH S hS

set_option maxHeartbeats 4000000 in
/-- **FR2 (iii) at the upper bracket `f⁺_p` itself, uniformly in `p₃ ∈ [a₋, a₊]`** (as `affFplus_up`):
`‖Δ(c_Nf⁺_p(s·)) W_S Σ[f⁺_p] W_Sᵀ Δ(c_Nf⁺_p(s·)) - I‖ ≤ e^t(1 + C𝓛^{-κ₂}) - 1`. -/
theorem fHPlus_up_52w (hd : 1 ≤ d) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (CW : ℝ) (m : ℕ) {ν₁ ν₂ γ₂ D : ℝ} (hγ₂ : 0 ≤ γ₂) (hν₁ : (d : ℝ) < 2 * (ν₁ - γ₂))
    (hν₂ : 2 * ν₂ < 2 * (m : ℝ) + 2 + d) (hD : 0 < D) {κ₂ κ₁ Ch ph : ℝ} (hκ : 0 < κ₂) (hCh : 0 < Ch)
    (hβ0 : 0 < β0) (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0))) {alo ahi : ℝ} (halo : 0 < alo) :
    ∃ C n₀ : ℝ, 0 ≤ C ∧ ∀ (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (L : ℕ → ℝ) (n : ℕ)
      (t : ℝ) (p : Fin 4 → ℝ) {k : ℕ} (e : Fin k → Fin (K n))
      (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h κ : ℝ),
      IsLPRWeights (fun i => xd n (e i)) u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      n₀ ≤ (K n : ℝ) → h ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc β0 (K n) ^ ph →
      ν₁ ≤ β0 + p 1 → β0 + p 1 ≤ ν₂ → alo ≤ p 3 → p 3 ≤ ahi → 0 ≤ t → t ≤ 2 * γ₂ →
      (1 + nlK β0 κ₁ (K n)) ^ t ≤ D → C * nlLsc β0 (K n) ^ (-κ₂) ≤ 1 →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β0 (K n) ≤ R →
      ∀ (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 *
            fHPlus_52w τ0 β0 L n t p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (fHPlus_52w τ0 β0 L n t p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 *
            fHPlus_52w τ0 β0 L n t p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          Real.exp t * (1 + C * nlLsc β0 (K n) ^ (-κ₂)) - 1 := by
  obtain ⟨C, n₀, hC, HN⟩ := fHPlusS_up_52w τ0 β0 hd hχ hne a0 hLχ h1 hsupp CW m hγ₂ hν₁ hν₂ hD hκ hCh hβ0 hm halo
    (κ₁ := κ₁) (ph := ph) (ahi := ahi)
  refine ⟨C, max n₀ 1, hC, fun K xd L n t p k e u K₁ h κ hW hχK hn hh hp1 hp2 hp3 hp3' ht hρ2 hDn hε1 R hR hRL
    H v hH S hS => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA : 0 < p 3 := lt_of_lt_of_le halo hp3
  have hL0 : 0 ≤ nlLsc β0 (K n) := by
    unfold nlLsc
    exact div_nonneg (Real.log_nonneg (le_of_max_le_right hn)) (by positivity)
  have hε0 : 0 ≤ C * nlLsc β0 (K n) ^ (-κ₂) := mul_nonneg hC (Real.rpow_nonneg hL0 _)
  have hS' := HN K xd L n t p e u K₁ h κ hW hχK (le_of_max_le_left hn) hh hp1 hp2 hp3 hp3' ht hρ2 hDn R hR hRL
    H v hH S hS
  set W := rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S
  set fp := fHPlus_52w τ0 β0 L n t p
  set fs := fHPlusS_52w τ0 β0 L n t p
  have hfs : Integrable fs := fHPlusS_integrable_52w τ0 β0 L n ht hA (by linarith)
  have hf0 : ∀ ω, 0 < fp ω := fun ω => fHPlus_pos_52w τ0 β0 L n t hA ω
  have hle : ∀ ω, fp ω ≤ fs ω := fun ω => fHPlus_le_fHPlusS_52w τ0 β0 L n ht hA ω
  have hle' : ∀ ω, fs ω ≤ Real.exp t * fp ω := fun ω => fHPlusS_le_exp_52w τ0 β0 L n ht hA ω
  have hfp : Integrable fp := hfs.mono' (fHPlus_measurable_52w τ0 β0 L n t p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hf0 ω).le]; exact hle ω)
  have htN : 0 < tN2 χ := tN2_pos hχ hne
  have hquad : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (y : S ⊕ S → ℝ),
      y ⬝ᵥ ((W * specCov volume (xd n) g * Wᵀ) *ᵥ y) =
        (Wᵀ *ᵥ y) ⬝ᵥ (specCov volume (xd n) g *ᵥ (Wᵀ *ᵥ y)) := by
    intro g y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine norm_nrm_sub_one_le_of_bracket ?_ ?_ ht hε0 hε1 ?_ ?_ ?_ ?_ hS'
  · show (W * specCov volume (xd n) fp * Wᵀ)ᴴ = W * specCov volume (xd n) fp * Wᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, specCov_symm, Matrix.mul_assoc]
  · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
      exact mul_pos (by positivity) (hf0 _)
  · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
      exact mul_le_mul_of_nonneg_left (hle _) (by positivity)
  · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
      nlinarith [hle' (lcPt d (2 * Real.pi * R / Lχ) (i : Fin d → ℤ)), htN]
  · intro y
    rw [hquad, hquad]
    have := (specCov_bracket_of_ratio (xd n) hfp hfs (c := 0) (C := 1) (fun ω => by simp [(hf0 ω).le])
      (fun ω => by simpa using hle ω) (Wᵀ *ᵥ y)).2
    linarith
  · intro y
    rw [hquad, hquad]
    exact (specCov_bracket_of_ratio (xd n) hfs hfp (c := 0) (fun ω => by
      simpa using (hf0 ω).le.trans (hle ω)) hle' (Wᵀ *ᵥ y)).2

end MLEJets.NlBetaW
