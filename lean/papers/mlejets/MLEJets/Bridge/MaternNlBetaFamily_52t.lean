import MLEJets.Bridge.MaternNlBetaFields_52t
import MLEJets.NlBetaMaternAff

/-!
# A Matérn `NlBetaFamily` with the range as a jet coordinate, `ϑ = (τ, a, β)`

Paper: `supp/part2.tex` l.556–566 (for `d ≥ 4` the range `a = α²` is a jet coordinate), `ass:nlbeta`(i).
`NlBetaFamily` asks for `ℓ` and its derivative at EVERY parameter, with local domination; as `linkNlBeta` does for
`(τ, β)`, the range and the smoothness enter through links that are the identity on the region of interest:

  `ℓ_ϑ(ω) = τ − b_β(β)·log(b_a(a) + |ω|²)`,

`b_a`, `b_β` any `SmLinkData` (increasing, `C¹`, `b_a > a_m > 0`, `b_β > β_m > d/2`).

* **`maternJetNlBeta_52t`**: the `NlBetaFamily 3 r d` (any nuisance space, the nuisance is inert);
* **`maternJetNlBeta_maternOn_52t`**: with the affine-near links `affLinkData` (`b_a(a) = a` for `a ≥ 2a_l/3`,
  `b_β(β) = β` for `β ≥ β_l − h`), it is the Matérn family on the open set
  `Θ'_* = {ϑ : a > 2a_l/3, β > β_l − h}` (`MaternOn_52t`), so all results of `MaternNlBetaFields_52t`
  (`ass:nlbeta`(i)–(iv) in the form of the `NlBetaAss_52m` fields) apply to it.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.MaternNlBetaR52t

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Family

variable {am a0 βm β0 : ℝ} (Ba : SmLinkData am a0) (Bb : SmLinkData βm β0)

/-- The linked Matérn log density. -/
def jEll (θ : Fin 3 → ℝ) (ω : E) : ℝ := θ 0 - Bb.b (θ 2) * Real.log (Ba.b (θ 1) + ‖ω‖ ^ 2)

/-- Its `ϑ`-derivative. -/
def jDEll (θ : Fin 3 → ℝ) (ω : E) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  pr 0 - (Bb.bD (θ 2) * Real.log (Ba.b (θ 1) + ‖ω‖ ^ 2)) • pr 2 -
    (Bb.b (θ 2) * Ba.bD (θ 1) / (Ba.b (θ 1) + ‖ω‖ ^ 2)) • pr 1

lemma jDEll_apply (θ : Fin 3 → ℝ) (ω : E) (v : Fin 3 → ℝ) :
    jDEll (d := d) Ba Bb θ ω v = v 0 - Bb.bD (θ 2) * Real.log (Ba.b (θ 1) + ‖ω‖ ^ 2) * v 2 -
      Bb.b (θ 2) * Ba.bD (θ 1) / (Ba.b (θ 1) + ‖ω‖ ^ 2) * v 1 := by
  simp [jDEll]

lemma jDEll_tau (θ : Fin 3 → ℝ) (ω : E) : jDEll (d := d) Ba Bb θ ω (Pi.single 0 1) = 1 := by
  simp [jDEll_apply]

lemma jDEll_beta (θ : Fin 3 → ℝ) (ω : E) :
    jDEll (d := d) Ba Bb θ ω (Pi.single 2 1) = -(Bb.bD (θ 2) * Real.log (Ba.b (θ 1) + ‖ω‖ ^ 2)) := by
  simp [jDEll_apply]

lemma jDEll_a (θ : Fin 3 → ℝ) (ω : E) :
    jDEll (d := d) Ba Bb θ ω (Pi.single 1 1) = -(Bb.b (θ 2) * Ba.bD (θ 1) / (Ba.b (θ 1) + ‖ω‖ ^ 2)) := by
  simp [jDEll_apply]

variable {Ba Bb}

lemma hasFDerivAt_jEll (ham : 0 ≤ am) (θ : Fin 3 → ℝ) (ω : E) :
    HasFDerivAt (fun t => jEll Ba Bb t ω) (jDEll Ba Bb θ ω) θ := by
  have hX : 0 < Ba.b (θ 1) + ‖ω‖ ^ 2 := add_pos_of_pos_of_nonneg (lt_of_le_of_lt ham (Ba.lt _)) (sq_nonneg _)
  have h0 : HasFDerivAt (fun t : Fin 3 → ℝ => t 0) (pr 0) θ := hasFDerivAt_apply 0 θ
  have hb2 : HasFDerivAt (fun t : Fin 3 → ℝ => Bb.b (t 2)) (Bb.bD (θ 2) • pr 2) θ :=
    (Bb.deriv (θ 2)).comp_hasFDerivAt θ (hasFDerivAt_apply 2 θ)
  have ha1 : HasFDerivAt (fun t : Fin 3 → ℝ => Ba.b (t 1) + ‖ω‖ ^ 2) (Ba.bD (θ 1) • pr 1) θ :=
    ((Ba.deriv (θ 1)).comp_hasFDerivAt θ (hasFDerivAt_apply 1 θ)).add_const _
  have hl := ha1.log hX.ne'
  have hm := hb2.mul hl
  refine (h0.sub hm).congr_fderiv ?_
  ext v
  simp [jDEll_apply]
  field_simp
  ring

lemma continuous_jEll (ham : 0 ≤ am) (θ : Fin 3 → ℝ) : Continuous (jEll (d := d) Ba Bb θ) := by
  have hX : ∀ ω : E, Ba.b (θ 1) + ‖ω‖ ^ 2 ≠ 0 := fun ω =>
    (add_pos_of_pos_of_nonneg (lt_of_le_of_lt ham (Ba.lt _)) (sq_nonneg _)).ne'
  exact continuous_const.sub (continuous_const.mul
    ((continuous_const.add (continuous_norm.pow 2)).log hX))

/-- `|log(A + x²)| ≤ (|log c| + |log max(M,1)| + 2)(1 + log(1+x))` for `A ∈ [m, M]`, `c = min(m,1)/2`. -/
lemma abs_log_sq_le_unif {m M A : ℝ} (hm : 0 < m) (hmA : m ≤ A) (hAM : A ≤ M) (x : ℝ) (hx : 0 ≤ x) :
    |Real.log (A + x ^ 2)| ≤
      (|Real.log (min m 1 / 2)| + |Real.log (max M 1)| + 2) * (1 + Real.log (1 + x)) := by
  have hA : 0 < A := hm.trans_le hmA
  have h := abs_log_sq_le hA x hx
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + x); linarith))
  have e1 : |Real.log (min A 1 / 2)| ≤ |Real.log (min m 1 / 2)| := by
    have hc : 0 < min m 1 / 2 := by have := lt_min hm one_pos; positivity
    have hcA : min m 1 / 2 ≤ min A 1 / 2 := by have := min_le_min_right 1 hmA; linarith
    have hA1 : min A 1 / 2 < 1 := by have := min_le_right A 1; linarith
    rw [abs_of_neg (Real.log_neg (by positivity) hA1),
      abs_of_neg (Real.log_neg hc (by have := min_le_right m 1; linarith))]
    linarith [Real.log_le_log hc hcA]
  have e2 : |Real.log (max A 1)| ≤ |Real.log (max M 1)| := by
    rw [abs_of_nonneg (Real.log_nonneg (le_max_right _ _)), abs_of_nonneg (Real.log_nonneg (le_max_right _ _))]
    exact Real.log_le_log (lt_max_of_lt_right one_pos) (max_le_max hAM le_rfl)
  linarith

variable (Ba Bb)

/-- **The Matérn `NlBetaFamily` with `ϑ = (τ, a, β)`** (links `b_a`, `b_β`; nuisance inert). -/
def maternJetNlBeta_52t {r : ℕ} (ham : 0 < am) (hdm : (d : ℝ) < 2 * βm) (τ0 a0' β0' : ℝ)
    (ha0 : Ba.b a0' = a0') (hb0 : Bb.b β0' = β0') (hbD0 : Bb.bD β0' = 1) (hdβ : (d : ℝ) < 2 * β0')
    (η0 : P2Vec r) : NlBetaFamily 3 r d where
  ℓ θ _ ω := jEll Ba Bb θ ω
  Dℓ θ _ ω := jDEll Ba Bb θ ω
  ϑ0 := ![τ0, a0', β0']
  η0 := η0
  iτ := 0
  iβ := 2
  τβ := by decide
  β0 := β0'
  β0_eq := by simp
  dim_lt := hdβ
  d1 θ η ω := hasFDerivAt_jEll ham.le θ ω
  meas θ η := (continuous_jEll ham.le θ).measurable
  measD θ η a := by
    simp_rw [jDEll_apply]
    have hm : Measurable fun ω : E => Ba.b (θ 1) + ‖ω‖ ^ 2 := measurable_const.add (measurable_norm.pow_const 2)
    exact (measurable_const.sub ((measurable_const.mul (Real.measurable_log.comp hm)).mul measurable_const)).sub
      ((measurable_const.div hm).mul measurable_const)
  even θ η ω := by simp [jEll]
  c0 := Real.exp τ0 * max a0' 1 ^ (-β0')
  C0 := Real.exp τ0 * (2 / min a0' 1) ^ β0'
  c0_pos := by have : (0 : ℝ) < max a0' 1 := lt_max_of_lt_right one_pos
               positivity
  lo ω := by
    have ha : 0 < a0' := by have := Ba.lt a0'; rw [ha0] at this; linarith
    have hβ : 0 ≤ β0' := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                            linarith
    have e : jEll (d := d) Ba Bb ![τ0, a0', β0'] ω = mEll ![τ0, a0', β0'] ω := by
      simp [jEll, mEll, ha0, hb0]
    have := (matern_twoSided_52t (d := d) (al := a0') (au := a0') (βu := β0') (τl := τ0) (τu := τ0) ha
      (θ := ![τ0, a0', β0']) (by simp) (by simp) (by simpa using hβ) (by simp) (by simp) (by simp) ω).1
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
    show _ ≤ Real.exp (jEll Ba Bb ![τ0, a0', β0'] ω)
    rw [e]; exact this
  hi ω := by
    have ha : 0 < a0' := by have := Ba.lt a0'; rw [ha0] at this; linarith
    have hβ : 0 ≤ β0' := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                            linarith
    have e : jEll (d := d) Ba Bb ![τ0, a0', β0'] ω = mEll ![τ0, a0', β0'] ω := by
      simp [jEll, mEll, ha0, hb0]
    have := (matern_twoSided_52t (d := d) (al := a0') (au := a0') (βu := β0') (τl := τ0) (τu := τ0) ha
      (θ := ![τ0, a0', β0']) (by simp) (by simp) (by simpa using hβ) (by simp) (by simp) (by simp) ω).2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
    show Real.exp (jEll Ba Bb ![τ0, a0', β0'] ω) ≤ _
    rw [e]; exact this
  score_τ θ η ω := jDEll_tau Ba Bb θ ω
  Cβ := |Real.log (min a0' 1 / 2)| + |Real.log (max a0' 1)|
  score_β ω := by
    have ha : 0 < a0' := by have := Ba.lt a0'; rw [ha0] at this; linarith
    show |jDEll Ba Bb ![τ0, a0', β0'] ω (Pi.single 2 1) + 2 * Real.log (1 + ‖ω‖)| ≤ _
    rw [jDEll_beta]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.tail_cons, hbD0, ha0, one_mul]
    have := abs_log_sq_sub_le ha ‖ω‖ (norm_nonneg _)
    rw [← abs_neg]
    convert this using 2
    ring
  locDom θ η := by
    set Amax := Ba.b (θ 1 + 1)
    set Bmax := Bb.b (θ 2 + 1)
    set Dma := Ba.bD (θ 1 + 1)
    set Dmb := Bb.bD (θ 2 + 1)
    set c := min am 1 / 2
    have hc0 : 0 < c := by have := lt_min ham one_pos; positivity
    have hc1 : c ≤ 1 := by have : min am 1 ≤ 1 := min_le_right _ _
                           simp only [c]; linarith
    set Cl := |Real.log c| + |Real.log (max Amax 1)| + 2
    have hβm0 : 0 ≤ βm := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                             linarith
    have hBmax : 0 ≤ Bmax := by have := Bb.lt (θ 2 + 1); simp only [Bmax]; linarith
    have hDma : 0 ≤ Dma := (Ba.D_pos _).le
    have hDmb : 0 ≤ Dmb := (Bb.D_pos _).le
    have hCl : 0 ≤ Cl := by positivity
    set K := max (Real.exp (θ 0 + 1) * c ^ (-Bmax)) (max 1 (max (Dmb * Cl) (Bmax * Dma / am)))
    refine ⟨1, one_pos, K, 2 * βm, hdm, fun t ht ω => ?_⟩
    have hdist : ∀ i, |t i - θ i| < 1 := fun i => by
      have := (norm_le_pi_norm (t - θ) i).trans_lt (by rwa [mem_ball, dist_eq_norm] at ht)
      simpa [Real.norm_eq_abs] using this
    have ht0 : t 0 ≤ θ 0 + 1 := by linarith [(abs_lt.1 (hdist 0)).2]
    have ht1 : t 1 ≤ θ 1 + 1 := by linarith [(abs_lt.1 (hdist 1)).2]
    have ht2 : t 2 ≤ θ 2 + 1 := by linarith [(abs_lt.1 (hdist 2)).2]
    set A := Ba.b (t 1)
    set b := Bb.b (t 2)
    have hA : am < A := Ba.lt _
    have hAA : A ≤ Amax := Ba.mono ht1
    have hb : βm < b := Bb.lt _
    have hbB : b ≤ Bmax := Bb.mono ht2
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg _
    have hA0 : 0 < A := ham.trans hA
    constructor
    · show Real.exp (jEll Ba Bb t ω) ≤ K * (1 + x) ^ (-(2 * βm))
      have hexp : Real.exp (jEll Ba Bb t ω) = Real.exp (t 0) * (A + x ^ 2) ^ (-b) := by
        have hX : 0 < A + x ^ 2 := by positivity
        simp only [jEll]
        rw [Real.exp_sub, Real.rpow_def_of_pos hX, div_eq_mul_inv, ← Real.exp_neg]
        show Real.exp (t 0) * Real.exp (-(b * Real.log (A + x ^ 2))) = _
        ring_nf
      rw [hexp]
      obtain ⟨hlo, -⟩ := sq_two_sided hA0 x hx
      have hcA : c * (1 + x) ^ 2 ≤ min A 1 / 2 * (1 + x) ^ 2 := by
        have := min_le_min_right 1 hA.le
        exact mul_le_mul_of_nonneg_right (by simp only [c]; linarith) (by positivity)
      have h1 : (A + x ^ 2) ^ (-b) ≤ (c * (1 + x) ^ 2) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hcA.trans hlo) (by linarith)
      have h2 : (c * (1 + x) ^ 2) ^ (-b) = c ^ (-b) * (1 + x) ^ (-(2 * b)) := by
        rw [Real.mul_rpow hc0.le (by positivity), show -(2 * b) = 2 * (-b) by ring,
          Real.rpow_mul (by positivity), Real.rpow_two]
      have h3 : c ^ (-b) ≤ c ^ (-Bmax) := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by linarith)
      have h4 : (1 + x) ^ (-(2 * b)) ≤ (1 + x) ^ (-(2 * βm)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h5 : Real.exp (t 0) ≤ Real.exp (θ 0 + 1) := Real.exp_le_exp.2 ht0
      calc Real.exp (t 0) * (A + x ^ 2) ^ (-b)
          ≤ Real.exp (θ 0 + 1) * (c ^ (-Bmax) * (1 + x) ^ (-(2 * βm))) := by
            refine mul_le_mul h5 (h1.trans (h2.le.trans (mul_le_mul h3 h4 (by positivity) (by positivity))))
              (by positivity) (Real.exp_pos _).le
        _ = (Real.exp (θ 0 + 1) * c ^ (-Bmax)) * (1 + x) ^ (-(2 * βm)) := by ring
        _ ≤ K * (1 + x) ^ (-(2 * βm)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · intro i
      show |jDEll Ba Bb t ω (Pi.single i 1)| ≤ K * (1 + Real.log (1 + x))
      have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
      have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      have hKD : Dmb * Cl ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hKa : Bmax * Dma / am ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, jDEll_tau, abs_one]
        nlinarith
      · simp only [Fin.mk_one, Fin.isValue, jDEll_a, abs_neg]
        have hX : 0 < A + x ^ 2 := by positivity
        have hDa : Ba.bD (t 1) ≤ Dma := Ba.D_mono ht1
        have hDa0 : 0 ≤ Ba.bD (t 1) := (Ba.D_pos _).le
        have hb0 : 0 ≤ b := by linarith
        rw [abs_of_nonneg (by positivity)]
        have hq : b * Ba.bD (t 1) / (A + x ^ 2) ≤ Bmax * Dma / am := by
          rw [div_le_div_iff₀ hX ham]
          have : b * Ba.bD (t 1) ≤ Bmax * Dma := mul_le_mul hbB hDa hDa0 hBmax
          have : am ≤ A + x ^ 2 := by nlinarith
          nlinarith [mul_nonneg hBmax hDma]
        have : Bmax * Dma / am ≤ K * (1 + Real.log (1 + x)) := by
          have := mul_le_mul hKa (by linarith : (1:ℝ) ≤ 1 + Real.log (1 + x)) zero_le_one
            (by linarith : (0:ℝ) ≤ K)
          linarith
        linarith
      · simp only [Fin.reduceFinMk, Fin.isValue, jDEll_beta, abs_neg]
        have hDb : Bb.bD (t 2) ≤ Dmb := Bb.D_mono ht2
        have hDb0 : 0 ≤ Bb.bD (t 2) := (Bb.D_pos _).le
        have hlog := abs_log_sq_le_unif ham hA.le hAA x hx
        rw [abs_mul, abs_of_nonneg hDb0]
        calc Bb.bD (t 2) * |Real.log (A + x ^ 2)| ≤ Dmb * (Cl * (1 + Real.log (1 + x))) :=
              mul_le_mul hDb hlog (abs_nonneg _) hDmb
          _ = (Dmb * Cl) * (1 + Real.log (1 + x)) := by ring
          _ ≤ K * (1 + Real.log (1 + x)) := mul_le_mul_of_nonneg_right hKD (by linarith)

end Family

/-- The open region where the affine-near links are the identity. -/
def thetaStar_52t (am ac βm βc : ℝ) : Set (Fin 3 → ℝ) :=
  {θ | ac - (ac - am) / 2 < θ 1 ∧ βc - (βc - βm) / 2 < θ 2}

/-- **The Matérn `(τ, a, β)` `NlBetaFamily` with affine-near links is the Matérn family on `Θ'_*`**: with
`b_a = affLink`, `b_β = affLink` (identity on `[a_c − (a_c−a_m)/2, ∞)`, `[β_c − (β_c−β_m)/2, ∞)`), for every truth
`(τ₀, a₀, β₀)` in that region. So every result of `MaternNlBetaFields_52t` applies to it, for every `Θ ⊆ Θ' ⊆ Θ'_*`. -/
theorem maternJetNlBeta_maternOn_52t {r : ℕ} {am ac βm βc : ℝ} (ham : 0 < am) (hamc : am < ac) (hβc : βm < βc)
    (hdm : (d : ℝ) < 2 * βm) (τ0 a0' β0' : ℝ) (ha0 : ac - (ac - am) / 2 < a0') (hb0 : βc - (βc - βm) / 2 < β0')
    (η0 : P2Vec r) :
    MaternOn_52t (maternJetNlBeta_52t (d := d) (affLinkData hamc) (affLinkData hβc) ham hdm τ0 a0' β0'
      (affLink_of_le ha0.le) (affLink_of_le hb0.le) (affLinkD_of_le hb0.le) (by linarith) η0)
      (thetaStar_52t am ac βm βc) where
  iτ := rfl
  iβ := rfl
  isOpen := (isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt continuous_const (continuous_apply 2))
  mem0 := ⟨by show ac - (ac - am) / 2 < ![τ0, a0', β0'] 1; simpa using ha0,
    by show βc - (βc - βm) / 2 < ![τ0, a0', β0'] 2; simpa using hb0⟩
  a_pos θ hθ := by have := hθ.1; linarith
  ell θ hθ η ω := by
    show jEll (affLinkData hamc) (affLinkData hβc) θ ω = mEll θ ω
    simp only [jEll, mEll, affLinkData]
    rw [affLink_of_le hθ.1.le, affLink_of_le hθ.2.le]

end MLEJets.Bridge.MaternNlBetaR52t
