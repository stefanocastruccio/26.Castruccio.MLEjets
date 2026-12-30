import MLEJets.Bridge.P1ScoreLocalF
import MLEJets.Partials19b
import GaussianLean.Traces.GramBessel

/-!
# Part 1: a concrete instance of `ass:info`, and all hypotheses of `genlan_paper_F` on one witness

* `P1ScoreFamily.Iθ_unit`: if the score of the (single) parameter at the truth is `≡ 1` (a scale coordinate
  `τ`, `f_{τ,η} = e^τ f_{0,η}`), the Gaussian information on any design of `K` distinct points is `K/2`
  (equality case of `gd-thm:bound`(a), `info_eq_of_const`).
* `P1ScoreFamily.Jm_le`: `J_{n} = ∫_{|ω|<K^{1/d}} 1 ≤ |B(0,1)| K` for an order-`0` coordinate.
* `P1ScoreFamily.infoAss_unit`: `ass:info` (`InfoAss`) for the model of such a family on **any** design, through
  `cor:verify`'s `cor_verify_info` with the limit `Δ'ₙIₙΔ'ₙ = 1 → Γ = 1`.
* `P1ScoreFamily.cor_verify_a_tau`: `cor:verify`(a) when `τ` is the only jet coordinate: any design, `Iₙ = Kₙ/2`,
  `Γₙ = 1`, `ass:info`.
* `P1ScoreLocal'.infoAss_unit`: the same for the model of the extension used by `genlan_paper_F`.
* `instFamily1`, `instLocal1`: `log f_{τ,η}(ω) = τ + ηw_{γ'}(ω) − s log(1+|ω|)` (unknown variance `τ`,
  nuisance `η` of order `γ'`).
* `genlan_paper_F_instance`: on `instLocal1` and the regular grid `{j/(n+1)}` of `D = [-1,1]` (`d = 1`), every
  hypothesis of `genlan_paper_F` holds (including `InfoAss`), and hence its conclusion.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable (P : P1ScoreFamily 1 N d)

/-- **The information about a scale coordinate is `K/2`**: if `∂_τ log f_{τ,η₀}(ω) = 1` at the truth, then
`Σ'_τ = Σ` and `Iₙ = ½tr(Σ⁻¹ΣΣ⁻¹Σ) = Kₙ/2` on any design of `Kₙ` distinct points. -/
theorem Iθ_unit (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) : P.Iθ K x hx n 0 0 = K n / 2 := by
  set C := (P.cov K x one).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE one)
  have hD : ∀ ω, P.DrE one n 0 P.η0 ω (Pi.single 0 1) = 1 := by
    intro ω; rw [DrE_single, p3Loc_zero, div_self (exp_pos _).ne', hu]; simp [one]
  have hS : C.Sig n 0 P.η0 = specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
    simp [C, P1CovData.toCovData, P1CovData.Sig, cov, p3Loc_zero]
  have hdS : C.dSig n P.η0 0 = specCov volume (x n) (fun ω => 1 * Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
    simp only [C, P1CovData.toCovData, P1CovData.dSigE, hD]; rfl
  have hpd := C.Sig_pd n 0 P.η0
  rw [hS] at hpd
  have hdet : IsUnit (specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  obtain ⟨h1, -⟩ := info_eq_of_const (μ := volume) (x n) (P.integrable_exp P.θ0 P.η0) hdet 1
  show C.info n P.η0 0 0 = K n / 2
  simp only [CovData.info, of_apply, hS, hdS]
  have : (K n : ℝ) * 1 ^ 2 / 2 = K n / 2 := by ring
  rw [one_pow, mul_one] at h1
  simp only [one_mul] at h1 ⊢
  convert h1 using 1
  rw [div_eq_mul_one_div, mul_comm]
  rfl

/-- `J_{n} = ∫_{|ω|<K^{1/d}} m² ≤ |B(0,1)|K` for an order-`0` coordinate (`m ≡ 1`), `K ≥ 1`. -/
theorem Jm_le (a : Fin 1) (hγ : P.γ a = 0) (K : ℕ → ℕ) (hK : ∀ n, 1 ≤ K n) (n : ℕ) :
    P.Jm K n a ≤ volume.real (ball (0 : E) 1) * K n := by
  have hK1 : (1 : ℝ) ≤ K n := by exact_mod_cast hK n
  have hR : 0 < (K n : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (by linarith) _
  have hm : ∀ ω : E, P.m a ω ^ 2 = 1 := fun ω => by simp [m, wN, hγ]
  simp only [Jm, hm, setIntegral_const, smul_eq_mul, mul_one]
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hR, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simpa using hK1
  · rw [inv_mul_cancel₀ (by exact_mod_cast h.ne'), Real.rpow_one]


/-- **`ass:info` for a scale coordinate, on any design** (`InfoAss` of `P1ScoreFamily.model`): with
`Iₙ = Kₙ/2` (`Iθ_unit`), `Δ'ₙ = (Kₙ/2)^{-1/2}` gives `Δ'ₙIₙΔ'ₙ = 1 → Γ = 1 ≻ 0` and `Δ'²J ≤ 2|B(0,1)|`, so
`cor:verify`'s `cor_verify_info` applies. -/
theorem infoAss_unit {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    {Θ : Set (Fin 1 → ℝ)} {Dset : Set E} {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) 1 N}
    {trE2 kl₁ kl₂ : ℕ → (Fin 1 → ℝ) → ℝ}
    (hγ : P.γ 0 = 0) (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hK : ∀ n, 1 ≤ K n) :
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  have hI : ∀ n a b, P.Iθ K x hx n a b = K n / 2 := fun n a b => by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; exact P.Iθ_unit hu K x hx n
  have hKp : ∀ n, (0 : ℝ) < K n / 2 := fun n => by
    have : (1 : ℝ) ≤ K n := by exact_mod_cast hK n
    linarith
  refine Partials19b.cor_verify_info (P.model K x hx Θ Dset O trE2 kl₁ kl₂)
    (fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0) (fun _ _ => rfl) (Δ' := P.Δn K x hx)
    (Γ := 1) (fun n a => ?_) (fun a b => ?_) (fun a => one_apply_eq a) PosDef.one
    (C := 2 * volume.real (ball (0 : E) 1) + 1) (by positivity) (Eventually.of_forall fun n a => ?_) trivial
  · show 0 < 1 / √(P.Iθ K x hx n a a)
    rw [hI]; have := hKp n; positivity
  · rw [Subsingleton.elim a 0, Subsingleton.elim b 0, one_apply_eq]
    refine tendsto_const_nhds.congr fun n => ?_
    show (1 : ℝ) = 1 / √(P.Iθ K x hx n 0 0) * P.Iθ K x hx n 0 0 * (1 / √(P.Iθ K x hx n 0 0))
    rw [hI]
    have h := hKp n
    have hs : √(K n / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    field_simp
    rw [Real.sq_sqrt h.le]
    ring
  · show (1 / √(P.Iθ K x hx n a a)) ^ 2 * P.Jm K n a ≤ _
    rw [hI, div_pow, Real.sq_sqrt (hKp n).le, one_pow]
    have hJ := P.Jm_le a (by rw [Subsingleton.elim a 0]; exact hγ) K hK n
    have h := hKp n
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h]
    have : 0 ≤ volume.real (ball (0 : E) 1) := measureReal_nonneg
    nlinarith

/-- **`cor:verify`(a), the case "`τ` is the only jet coordinate"** (`supp/part1.tex`, Corollary `cor:verify`(a), last
sentence): no condition on the design is needed (any `Kₙ ≥ 1` distinct points): `Iₙ = Kₙ/2`, `Γₙ = 1` for every `n`
(so `Γₙ → Γ = 1`), and `ass:info` holds. -/
theorem cor_verify_a_tau {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    {Θ : Set (Fin 1 → ℝ)} {Dset : Set E} {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) 1 N}
    {trE2 kl₁ kl₂ : ℕ → (Fin 1 → ℝ) → ℝ}
    (hγ : P.γ 0 = 0) (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hK : ∀ n, 1 ≤ K n) :
    (∀ n a b, P.Iθ K x hx n a b = K n / 2) ∧
    (∀ n, (P.model K x hx Θ Dset O trE2 kl₁ kl₂).E.Γ n (P.model K x hx Θ Dset O trE2 kl₁ kl₂).E.η₀ = 1) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  have hI : ∀ n a b, P.Iθ K x hx n a b = K n / 2 := fun n a b => by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; exact P.Iθ_unit hu K x hx n
  refine ⟨hI, fun n => ?_, P.infoAss_unit hx hγ hu hK⟩
  have hΓ : GammaLink (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  rw [hΓ n]
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, one_apply_eq, mul_diagonal, diagonal_mul]
  show 1 / √(P.Iθ K x hx n 0 0) * P.Iθ K x hx n 0 0 * (1 / √(P.Iθ K x hx n 0 0)) = 1
  rw [hI]
  have h : (0 : ℝ) < K n / 2 := by
    have : (1 : ℝ) ≤ K n := by exact_mod_cast hK n
    linarith
  have hs : √(K n / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

end P1ScoreFamily

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' 1 N d)

/-- **`ass:info` for a scale coordinate on the model used by `genlan_paper_F`** (the extension agrees with `P`,
with its derivative, at the truth: `Dℓe_eq`). -/
theorem infoAss_unit {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E}
    (hx : ∀ n, Function.Injective (x n)) {Θ : Set (Fin 1 → ℝ)} {Dset : Set E}
    {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) 1 N} {trE2 kl₁ kl₂ : ℕ → (Fin 1 → ℝ) → ℝ}
    (hγ : P.γ 0 = 0) (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hK : ∀ n, 1 ≤ K n) :
    InfoAss (P1ScoreFamily.model (P.toLocal.extend R hR) K x hx Θ Dset O trE2 kl₁ kl₂) :=
  P1ScoreFamily.infoAss_unit _ hx hγ (fun ω => by
    show P.toLocal.Dℓe R P.θ0 P.η0 ω (Pi.single (0 : Fin 1) 1) = 1
    have h := P.toLocal.Dℓe_eq R hR (θ := P.toLocal.θ0) (η := P.toLocal.η0) (mem_ball_self P.toLocal.rr_pos)
      ⟨P.η0_mem, mem_ball_self hR⟩ ω
    exact (DFunLike.congr_fun h _).trans (hu ω)) hK

end P1ScoreLocal'

/-! ### The concrete witness: unknown variance with a nuisance -/

/-- `log f_{τ,η}(ω) = τ + ηw_{γ'}(ω) − s log(1+|ω|)`. -/
noncomputable def instℓ1 (s γ' : ℝ) (θ : Fin 1 → ℝ) (η : ℝ) (ω : E) : ℝ :=
  θ 0 + η * wN γ' ‖ω‖ - s * Real.log (1 + ‖ω‖)

/-- **The witness family** (any `d`, `s > d`, `2γ' > d`; `τ₀ = 0`, `η₀ = 0`, `U`, `H'` the closed unit balls). -/
noncomputable def instFamily1 (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ') :
    P1ScoreFamily 1 ℝ d where
  ℓ := instℓ1 s γ'
  Dℓ _ _ _ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  D2ℓ _ _ _ _ := 0
  Dηℓ _ _ ω := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (wN γ' ‖ω‖)
  DηDℓ _ _ _ _ := 0
  θ0 := 0
  η0 := 0
  s := s
  γ := 0
  γ' := γ'
  U := closedBall 0 1
  H' := closedBall 0 1
  Cℓ := 1
  RU := 1
  RH := 1
  s_gt := hs
  γ_nonneg _ := le_rfl
  γ'_gt := hγ'
  U_convex := convex_closedBall _ _
  H'_convex := convex_closedBall _ _
  θ0_mem := mem_closedBall_self zero_le_one
  η0_mem := mem_closedBall_self zero_le_one
  U_bd θ h := by simpa [dist_eq_norm] using h
  H'_bd η h := by simpa [dist_eq_norm] using h
  Cℓ_nonneg := zero_le_one
  d1 θ η ω := by
    have e : (fun t : Fin 1 → ℝ => instℓ1 s γ' t η ω) = fun t =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 t +
          (η * wN γ' ‖ω‖ - s * Real.log (1 + ‖ω‖)) := by
      funext t; simp [instℓ1]; ring
    rw [e]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.add_const _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := by
    have e : (fun e : ℝ => instℓ1 s γ' θ e ω) = fun e =>
        (θ 0 - s * Real.log (1 + ‖ω‖)) + e * wN γ' ‖ω‖ := by
      funext e; simp [instℓ1]; ring
    rw [e]
    have := ((hasDerivAt_id η).mul_const (wN γ' ‖ω‖)).const_add (θ 0 - s * Real.log (1 + ‖ω‖))
    refine this.hasFDerivAt.congr_fderiv ?_
    ext; simp
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := by
    unfold instℓ1
    exact (measurable_const.add (measurable_const.mul (measurable_wN γ'))).sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_norm)))
  measD θ η a := measurable_const
  even θ η ω := by simp [instℓ1]
  c0 := 1
  C0 := 1
  c0_pos := one_pos
  lo ω := by
    have : Real.exp (instℓ1 s γ' 0 0 ω) = (1 + ‖ω‖) ^ (-s) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [instℓ1]; ring_nf
    rw [this, one_mul]
  hi ω := by
    have : Real.exp (instℓ1 s γ' 0 0 ω) = (1 + ‖ω‖) ^ (-s) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [instℓ1]; ring_nf
    rw [this, one_mul]
  b1 θ _ η _ a ω := by
    rw [Subsingleton.elim a 0]; simp [wN]
  b2 θ _ η _ a b ω := by
    have : |((0 : (Fin 1 → ℝ) →L[ℝ] ℝ) (Pi.single b 1))| = 0 := by simp
    refine this.le.trans ?_
    exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  bη θ _ η _ ω := by
    rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, abs_of_nonneg (wN_nonneg _ _), one_mul]
    exact mul_le_of_le_one_left (wN_nonneg _ _) ContinuousLinearMap.norm_id_le
  bηd a θ _ η _ ω := by
    have : ‖(0 : ℝ →L[ℝ] ℝ)‖ = 0 := norm_zero
    refine this.le.trans ?_
    exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  locDom θ η := by
    refine ⟨1, one_pos, max (Real.exp (‖θ‖ + 1 + |η|)) 1, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht' : ‖t‖ ≤ ‖θ‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t θ
        rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
      have h0 : |t 0| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 0; rw [Real.norm_eq_abs] at this; linarith
      have w2 := wN_nonneg γ' ‖ω‖
      have hγ'0 : 0 ≤ γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
      have w2' := wN_le_one hγ'0 ‖ω‖
      have hb : t 0 + η * wN γ' ‖ω‖ ≤ ‖θ‖ + 1 + |η| := by
        have a2 : η * wN γ' ‖ω‖ ≤ |η| := by
          calc η * wN γ' ‖ω‖ ≤ |η| * wN γ' ‖ω‖ := mul_le_mul_of_nonneg_right (le_abs_self _) w2
            _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left w2' (abs_nonneg _)
            _ = |η| := mul_one _
        linarith [le_abs_self (t 0)]
      have e : Real.exp (instℓ1 s γ' t η ω) = Real.exp (t 0 + η * wN γ' ‖ω‖) * (1 + ‖ω‖) ^ (-s) := by
        rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; unfold instℓ1; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hb).trans (le_max_left _ _)) (by positivity)
    · rw [Subsingleton.elim a 0]
      refine le_trans ?_ (le_max_right _ _)
      simp

/-- The witness restricted to the open unit balls (a `P1ScoreLocal'`, the input type of `genlan_paper_F`). -/
noncomputable def instLocal1 (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ') : P1ScoreLocal' 1 ℝ d :=
  (instFamily1 s γ' hs hγ').toLocal' (ball 0 1) (ball 0 1)
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩

/-- The witness is non-degenerate: both `τ` and the nuisance `η` change the spectral density at every frequency. -/
lemma instLocal1_nondeg (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ') (ω : E) :
    (instLocal1 s γ' hs hγ').ℓ (fun _ => 1 / 2) 0 ω ≠ (instLocal1 s γ' hs hγ').ℓ 0 0 ω ∧
      (instLocal1 s γ' hs hγ').ℓ 0 (1 / 2) ω ≠ (instLocal1 s γ' hs hγ').ℓ 0 0 ω := by
  have h2 : 0 < wN γ' ‖ω‖ := Real.rpow_pos_of_pos (by positivity) _
  simp only [instLocal1, P1ScoreFamily.toLocal', instFamily1, instℓ1]
  constructor <;> simpa using h2.ne'

/-! ### The grid design on `D = [-1,1]` (`d = 1`) and all hypotheses of `genlan_paper_F` -/

/-- The regular grid `{j/(n+1) : 0 ≤ j ≤ n} = D ∩ (n+1)⁻¹ℤ ∩ [0,1)` in `ℝ¹`. -/
noncomputable def gridDesign1 (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((j : ℝ) / (n + 1))

lemma gridDesign1_injective (n : ℕ) : Function.Injective (gridDesign1 n) := by
  intro i j h
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simp only [gridDesign1] at h'
  simp at h'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_left_inj₀ hn] at h'
  exact Fin.ext (by exact_mod_cast h')

lemma gridDesign1_mem (n : ℕ) (j : Fin (n + 1)) : gridDesign1 n j ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [mem_closedBall_zero_iff, gridDesign1, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_le_one (by positivity)]
  have := j.isLt
  have : (j : ℝ) < n + 1 := by exact_mod_cast this
  linarith

/-- **All hypotheses of `genlan_paper_F` hold simultaneously on a concrete witness** (non-vacuity of the main-text
LAN/efficiency theorem): the family `instLocal1` (`log f = τ + ηw_{γ'} − s log(1+|ω|)`, `d = 1`, any `s > 1`,
`2γ' > 1`), the grid `{j/(n+1)}` in `D = B̄(0,1)`, `R = 1`, `H₂ = Hc = B̄(0,1/2)`, any `Θ`, `trE2`, `kl₁`, `kl₂`:
the design hypotheses, jet coordinates, the nuisance sets and **`ass:info` (`InfoAss`)** all hold, and so does the
conclusion of `genlan_paper_F`. -/
theorem genlan_paper_F_instance (s γ' : ℝ) (hs : (1 : ℝ) < s) (hγ' : (1 : ℝ) < 2 * γ') (Θ : Set (Fin 1 → ℝ))
    (trE2 kl₁ kl₂ : ℕ → (Fin 1 → ℝ) → ℝ) :
    let P := instLocal1 (d := 1) s γ' (by exact_mod_cast hs) (by exact_mod_cast hγ')
    let M := P1ScoreFamily.model (P.toLocal.extend 1 one_pos) (fun n => n + 1) gridDesign1 gridDesign1_injective Θ
      (closedBall 0 1) (P1ScoreFamily.fieldO (P.toLocal.extend 1 one_pos) (fun n => n + 1) gridDesign1
        gridDesign1_injective (closedBall 0 1)) trE2 kl₁ kl₂
    let Hc : Set ℝ := closedBall 0 (1 / 2)
    (Bornology.IsBounded (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (∀ n j, gridDesign1 n j ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (∀ n, 1 ≤ n + 1) ∧ Tendsto (fun n : ℕ => n + 1) atTop atTop ∧ (∀ a, 2 * P.γ a ≤ (1 : ℕ)) ∧
      (IsCompact Hc ∧ Convex ℝ Hc ∧ Hc ⊆ Hc ∧ Hc ⊆ P.H') ∧ Hc ⊆ ball P.η0 1 ∧ P.η0 ∈ Hc ∧ InfoAss M) ∧
    ((LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧ LamAt M.E M.E.η₀) ∧
      (∀ η ∈ Hc, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
        MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
      (M.Dense → M.O.indep ∧ M.O.expConv Hc)) := by
  intro P M Hc
  have hD : Bornology.IsBounded (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := isBounded_closedBall
  have hKt : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hγd : ∀ a, 2 * P.γ a ≤ (1 : ℕ) := fun a => by
    show 2 * (0 : Fin 1 → ℝ) a ≤ (1 : ℕ); simp
  have hsub : Hc ⊆ ball (0 : ℝ) 1 := closedBall_subset_ball (by norm_num)
  have hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ Hc ⊆ Hc ∧ Hc ⊆ P.H' :=
    ⟨isCompact_closedBall _ _, convex_closedBall _ _, subset_rfl, hsub⟩
  have hη₀ : P.η0 ∈ Hc := mem_closedBall_self (by norm_num)
  have hinfo : InfoAss M :=
    P.infoAss_unit one_pos gridDesign1_injective rfl (fun ω => by
      show (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (Pi.single 0 1) = 1; simp)
      (fun n => Nat.le_add_left 1 n)
  exact ⟨⟨hD, gridDesign1_mem, fun n => Nat.le_add_left 1 n, hKt, hγd, hHc, hsub, hη₀, hinfo⟩,
    genlan_paper_F P one_pos gridDesign1_injective Θ hD gridDesign1_mem (fun n => Nat.le_add_left 1 n) hKt hγd
      hHc hsub hη₀ hinfo⟩

end MLEJets.Bridge
