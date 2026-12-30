import MLEJets.Bridge.NuisRenorm_56b
import MLEJets.Bridge.P1CorVerifyPeriodicEv

/-!
# `thm:gdperiodic`, the Whittle half of `thm:nuislan`(a) for `Ĩ^per`

`Δ_h{Ĩ^per_h(η) - Ĩ^per_h(η₀)}Δ_h → 0` for the multivariate Whittle information of a periodic design, `Δ_h` the
norming at `η₀`.

* `P1ScoreFamily.rebase_56b`: the family with the truth moved to `(ϑ₀,η)`, `η ∈ H'`; its information is `Iₙ(η)`
  (`rebase_Iθ_56b`), its Whittle information is `Ĩ^per(η)`.
* `quad_squeeze_56b` (algebra): if `Qₙ(I) → Γ` as quadratic forms, `Qₙ(I) ≤ (1+ε)Qₙ(J) + ε` eventually, and
  `lim Jₙ,aa ≤ Γ_aa`, then `Jₙ → Γ` entrywise.
* **`periodic_whittle_56b`**: at `(ϑ₀,η)` the upper bound `tr(ΠSΠS) ≤ (1+ε)Ĩ^per(η) + ε` (`upper_limsup`, any norming
  `→ 0`) and the exact information `Δ_hI_h(η)Δ_h → Γ` give Assumption C (first part) at `η`; the lower bound at `η`
  (`hlo_diag_fam_qbil_ev`) then gives `Δ_hĨ^per(η)Δ_h → Γ`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Shared56b

open Filter Topology Matrix

/-- Quadratic squeeze; see the module docstring. -/
theorem quad_squeeze_56b {q : ℕ} {A B : ℕ → Matrix (Fin q) (Fin q) ℝ} (hBs : ∀ n, (B n).IsSymm)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓs : Γ.IsSymm) (hA : ∀ a b, Tendsto (fun n => A n a b) atTop (𝓝 (Γ a b)))
    (hup : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      ∑ a, ∑ b, u a * u b * A n a b ≤ (1 + ε) * ∑ a, ∑ b, u a * u b * B n a b + ε)
    (hdiag : ∀ a, Tendsto (fun n => B n a a) atTop (𝓝 (Γ a a))) :
    ∀ a b, Tendsto (fun n => B n a b) atTop (𝓝 (Γ a b)) := by
  have hQA : ∀ u : Fin q → ℝ, Tendsto (fun n => ∑ a, ∑ b, u a * u b * A n a b) atTop
      (𝓝 (∑ a, ∑ b, u a * u b * Γ a b)) := fun u =>
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (hA a b).const_mul _
  -- lower bound on the quadratic form of `B`
  have hlow : ∀ u : Fin q → ℝ, ∀ δ > 0, ∀ᶠ n in atTop,
      ∑ a, ∑ b, u a * u b * Γ a b - δ ≤ ∑ a, ∑ b, u a * u b * B n a b := by
    intro u δ hδ
    set g := ∑ a, ∑ b, u a * u b * Γ a b
    have hcont : Tendsto (fun ε : ℝ => (g - ε - ε) / (1 + ε)) (𝓝 0) (𝓝 ((g - 0 - 0) / (1 + 0))) := by
      exact ((by fun_prop : Continuous fun ε : ℝ => g - ε - ε).tendsto 0).div
        ((by fun_prop : Continuous fun ε : ℝ => 1 + ε).tendsto 0) (by norm_num)
    simp only [sub_zero, add_zero, div_one] at hcont
    obtain ⟨ε, hε, hεpos⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by linarith : g - δ < g))).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hεpos : 0 < ε := hεpos
    filter_upwards [hup u ε hεpos, (hQA u).eventually (lt_mem_nhds (by linarith : g - ε < g))] with n h1 h2
    refine hε.le.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- polarisation
  have hpol : ∀ (M : Matrix (Fin q) (Fin q) ℝ), M.IsSymm → ∀ (a b : Fin q) (s : ℝ), s ^ 2 = 1 →
      ∑ i, ∑ j, ((Pi.single a (1 : ℝ) : Fin q → ℝ) i + s * (Pi.single b (1 : ℝ) : Fin q → ℝ) i) *
        ((Pi.single a (1 : ℝ) : Fin q → ℝ) j + s * (Pi.single b (1 : ℝ) : Fin q → ℝ) j) * M i j =
        M a a + M b b + 2 * s * M a b := by
    intro M hM a b s hs
    have h1 : ∀ v w : Fin q → ℝ, ∑ i, ∑ j, v i * w j * M i j = v ⬝ᵥ (M *ᵥ w) := fun v w => by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 := h1 (fun i => (Pi.single a (1 : ℝ) : Fin q → ℝ) i + s * (Pi.single b (1 : ℝ) : Fin q → ℝ) i)
      (fun i => (Pi.single a (1 : ℝ) : Fin q → ℝ) i + s * (Pi.single b (1 : ℝ) : Fin q → ℝ) i)
    rw [h2]
    have e : (fun i => (Pi.single a (1 : ℝ) : Fin q → ℝ) i + s * (Pi.single b (1 : ℝ) : Fin q → ℝ) i) =
        Pi.single a 1 + s • Pi.single b 1 := by funext i; simp
    have hab : M b a = M a b := by rw [← hM.apply]
    rw [e, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [single_dotProduct, mulVec_single_one, smul_eq_mul, one_mul, Matrix.col_apply, hab]
    linear_combination M b b * hs
  intro a b
  have hΓ2 : ∀ s : ℝ, s ^ 2 = 1 → ∀ δ > 0, ∀ᶠ n in atTop, 2 * s * Γ a b - δ ≤ 2 * s * B n a b := by
    intro s hs δ hδ
    filter_upwards [hlow (fun i => (Pi.single a (1 : ℝ) : Fin q → ℝ) i + s * (Pi.single b (1 : ℝ) : Fin q → ℝ) i)
      (δ / 3) (by positivity), (hdiag a).eventually (gt_mem_nhds (by linarith : Γ a a < Γ a a + δ / 3)),
      (hdiag b).eventually (gt_mem_nhds (by linarith : Γ b b < Γ b b + δ / 3))] with n h1 h2 h3
    rw [hpol Γ hΓs a b s hs, hpol (B n) (hBs n) a b s hs] at h1
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hΓ2 1 (by norm_num) ε hε).and (hΓ2 (-1) (by norm_num) ε hε))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end MLEJets.Shared56b

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic MLEJets.Shared56b
open GaussianLean.Skeleton GaussianLean.Skeleton.LK

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The family re-based at `(ϑ₀,η)`**, `η ∈ H'`: same functions, truth `η`. -/
def rebase_56b (η : N) (hη : η ∈ P.H') : P1ScoreFamily q N d :=
  { P with
    η0 := η
    RH := 2 * P.RH
    η0_mem := hη
    H'_bd := fun e he => by
      calc ‖e - η‖ = ‖(e - P.η0) - (η - P.η0)‖ := by congr 1; abel
        _ ≤ ‖e - P.η0‖ + ‖η - P.η0‖ := norm_sub_le _ _
        _ ≤ 2 * P.RH := by linarith [P.H'_bd e he, P.H'_bd η hη]
    c0 := P.c0 * Real.exp (-(P.Cℓ * P.RH))
    C0 := P.C0 * Real.exp (P.Cℓ * P.RH)
    c0_pos := mul_pos P.c0_pos (Real.exp_pos _)
    lo := fun ω => by
      have hγ' : 0 ≤ P.γ' := by
        have := P.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
      have hRH : 0 ≤ P.RH := (norm_nonneg _).trans (P.H'_bd _ P.η0_mem)
      have h1 := abs_le.1 ((P.ell_eta_sub_le hη ω).trans
        (mul_le_of_le_one_right (mul_nonneg P.Cℓ_nonneg hRH) (wN_le_one hγ' _)))
      calc P.c0 * Real.exp (-(P.Cℓ * P.RH)) * (1 + ‖ω‖) ^ (-P.s) =
            Real.exp (-(P.Cℓ * P.RH)) * (P.c0 * (1 + ‖ω‖) ^ (-P.s)) := by ring
        _ ≤ Real.exp (-(P.Cℓ * P.RH)) * Real.exp (P.ℓ P.θ0 P.η0 ω) :=
            mul_le_mul_of_nonneg_left (P.lo ω) (Real.exp_pos _).le
        _ ≤ Real.exp (P.ℓ P.θ0 η ω) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [h1.1])
    hi := fun ω => by
      have hγ' : 0 ≤ P.γ' := by
        have := P.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
      have hRH : 0 ≤ P.RH := (norm_nonneg _).trans (P.H'_bd _ P.η0_mem)
      have h1 := abs_le.1 ((P.ell_eta_sub_le hη ω).trans
        (mul_le_of_le_one_right (mul_nonneg P.Cℓ_nonneg hRH) (wN_le_one hγ' _)))
      calc Real.exp (P.ℓ P.θ0 η ω) ≤ Real.exp (P.Cℓ * P.RH) * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [h1.2])
        _ ≤ Real.exp (P.Cℓ * P.RH) * (P.C0 * (1 + ‖ω‖) ^ (-P.s)) :=
            mul_le_mul_of_nonneg_left (P.hi ω) (Real.exp_pos _).le
        _ = _ := by ring }

/-- The information of the re-based family is `Iₙ(η)`. -/
theorem rebase_Iθ_56b (η : N) (hη : η ∈ P.H') (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) : (P.rebase_56b η hη).Iθ K x hx n = P.IθAt_56b K x hx n η := by
  have hd : ∀ a, ((P.rebase_56b η hη).cov K x one).dSigE ((P.rebase_56b η hη).DrE one) n η a =
      (P.cov K x one).dSigE (P.DrE one) n η a := fun a => by
    simp only [P1CovData.dSigE]
    congr 1; funext ω
    simp only [DrE_single, p3Loc_zero, cov]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (Real.exp_pos _).ne', div_mul_eq_mul_div,
      div_mul_cancel₀ _ (Real.exp_pos _).ne']
    rfl
  ext a b
  show ((((P.rebase_56b η hη).cov K x one).Sig n 0 η)⁻¹ * ((P.rebase_56b η hη).cov K x one).dSigE
      ((P.rebase_56b η hη).DrE one) n η a * (((P.rebase_56b η hη).cov K x one).Sig n 0 η)⁻¹ *
      ((P.rebase_56b η hη).cov K x one).dSigE ((P.rebase_56b η hη).DrE one) n η b).trace / 2 =
    (((P.cov K x one).Sig n 0 η)⁻¹ * (P.cov K x one).dSigE (P.DrE one) n η a * ((P.cov K x one).Sig n 0 η)⁻¹ *
      (P.cov K x one).dSigE (P.DrE one) n η b).trace / 2
  rw [hd, hd]
  rfl

/-- `f_{ϑ₀,η}` in coordinates `ℝ^d`. -/
def fηR_56b (η : N) (v : Fin d → ℝ) : ℝ := Real.exp (P.ℓ P.θ0 η (WithLp.toLp 2 v))

/-- `∂_af_{ϑ₀,η} = s_{η,a}f_{ϑ₀,η}` in coordinates `ℝ^d`. -/
def gηR_56b (η : N) (a : Fin q) (v : Fin d → ℝ) : ℝ :=
  P.Dℓ P.θ0 η (WithLp.toLp 2 v) (Pi.single a 1) * P.fηR_56b η v

set_option maxHeartbeats 1000000 in
/-- **The Whittle half of `thm:nuislan`(a) for a periodic design**: if `Δ_hI_h(η)Δ_h → Γ` (unit diagonal) for the exact
information at `(ϑ₀,η)` in the norming `Δ_h = diag(Ĩ^per_h(η₀))^{-1/2}`, then `Δ_hĨ^per_h(η)Δ_h → Γ`. Hypotheses at `η`:
(B2) at `(ϑ₀,η)`; at `η₀`: the first part of Assumption C. -/
theorem periodic_whittle_56b (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
    {η : N} (hη : η ∈ P.H') {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 η y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 η y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 η x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.Dℓ P.θ0 η y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 η y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.Dℓ P.θ0 η y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 η y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 η x))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓs : Γ.IsSymm) (hΓd : ∀ a, Γ a a = 1)
    (hI : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.IθAt_56b K x hx n η a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) :
    ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) (P.fηR_56b η) (P.gηR_56b η) a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)) := by
  classical
  set Q := P.rebase_56b η hη with hQ
  set vD := (volume (closure Dd)).toReal
  have hD0 : 0 < vD := vol_closure_pos_of_interior hDb hDi
  set Δ : ℕ → Fin q → ℝ := fun n a => Pat.Iper vD (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)
  set J : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => Matrix.of fun a b => Pat.Iper vD (h n) (P.fηR_56b η) (P.gηR_56b η) a b
  have hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0) := P.hΔ_of_assC_ev hd Pat hh hh0 hγd hC
  -- (B2) at `η` in score form
  obtain ⟨hdℓ, hbℓ, hds, hbs⟩ := Q.B2_score_grad hCB hdf hbf hdg hbg
  have hCB' : 0 ≤ CB + Q.Cℓ * CB := add_nonneg hCB (mul_nonneg Q.Cℓ_nonneg hCB)
  have hbℓ' : ∀ x, ‖fderiv ℝ (Q.ℓ Q.θ0 Q.η0) x‖ ≤ (CB + Q.Cℓ * CB) / (1 + ‖x‖) := fun x =>
    (hbℓ x).trans (div_le_div_of_nonneg_right (by linarith [mul_nonneg Q.Cℓ_nonneg hCB])
      (by have := norm_nonneg x; linarith))
  have hslow := Q.hslow_of_fderiv_le hCB' hdℓ hbℓ'
  have hosc := Q.hsoscRel_of_fderiv_le hCB' hds hbs
  have hIθ : ∀ n, Q.Iθ K x hx n = P.IθAt_56b K x hx n η := fun n => P.rebase_Iθ_56b η hη K x hx n
  set A : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => Matrix.of fun a b => Δ n a * P.IθAt_56b K x hx n η a b * Δ n b
  set B : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => Matrix.of fun a b => Δ n a * J n a b * Δ n b
  have hJs : ∀ n a b, J n a b = J n b a := fun n a b => by
    have := congrFun (congrFun (Pat.Iper_symm vD (h n) (P.fηR_56b η) (P.gηR_56b η)) a) b
    exact this.symm
  have hBs : ∀ n, (B n).IsSymm := fun n => by
    ext a b
    show Δ n b * J n b a * Δ n a = Δ n a * J n a b * Δ n b
    rw [hJs n a b]; ring
  have hup : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      ∑ a, ∑ b, u a * u b * A n a b ≤ (1 + ε) * ∑ a, ∑ b, u a * u b * B n a b + ε := by
    intro u ε hε
    filter_upwards [Q.upper_limsup Pat hD hDb hD0 hslow K x hx h hh hh0 r lam hxe hxD Δ hΔ0 u ε hε] with n hn
    rw [hIθ n] at hn
    have e1 : ∑ a, ∑ b, u a * u b * A n a b =
        ∑ a, ∑ b, (Δ n a * u a) * (Δ n b * u b) * P.IθAt_56b K x hx n η a b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp only [A, Matrix.of_apply]; ring
    have e2 : ∑ a, ∑ b, u a * u b * B n a b =
        ∑ a, ∑ b, (Δ n a * u a) * (Δ n b * u b) * Pat.Iper vD (h n) Q.f0R Q.g0R a b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        have e : Pat.Iper vD (h n) Q.f0R Q.g0R a b = J n a b := rfl
        rw [e]; simp only [B, Matrix.of_apply]; ring
    rw [e1, e2]; exact hn
  -- the diagonal
  have hIp0 : ∀ᶠ n in atTop, ∀ a, 0 < Pat.Iper vD (h n) P.f0R P.g0R a a := by
    obtain ⟨cA, hcA, hCev⟩ := hC
    filter_upwards [hCev] with n hn a
    exact lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hn a)
  have hAd : ∀ a, Tendsto (fun n => Δ n a * P.IθAt_56b K x hx n η a a * Δ n a) atTop (𝓝 1) := fun a => by
    rw [← hΓd a]; exact hI a a
  have hBhalf : ∀ᶠ n in atTop, ∀ a, 1 / 4 * Pat.Iper vD (h n) P.f0R P.g0R a a ≤ J n a a := by
    refine eventually_all.2 fun a => ?_
    filter_upwards [hup (Pi.single a 1) (1 / 4) (by norm_num), (hAd a).eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
      hIp0] with n h1 h2 h3
    have e : ∀ M : Matrix (Fin q) (Fin q) ℝ, ∑ i, ∑ j, (Pi.single a (1 : ℝ) : Fin q → ℝ) i *
        (Pi.single a (1 : ℝ) : Fin q → ℝ) j * M i j = M a a := fun M => by
      rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
        Finset.sum_eq_single a (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    rw [e, e] at h1
    have h4 : 1 / 4 ≤ Δ n a * J n a a * Δ n a := by
      have h5 : A n a a = Δ n a * P.IθAt_56b K x hx n η a a * Δ n a := rfl
      have h6 : B n a a = Δ n a * J n a a * Δ n a := rfl
      rw [h5, h6] at h1
      linarith
    have h7 : Δ n a ^ 2 * Pat.Iper vD (h n) P.f0R P.g0R a a = 1 := rpow_neg_half_sq_mul (h3 a)
    have h8 : 0 < Δ n a ^ 2 := by
      rcases (sq_nonneg (Δ n a)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h7; simp at h7
    have h9 : Δ n a ^ 2 * (1 / 4 * Pat.Iper vD (h n) P.f0R P.g0R a a) ≤ Δ n a ^ 2 * J n a a := by
      calc _ = 1 / 4 * (Δ n a ^ 2 * Pat.Iper vD (h n) P.f0R P.g0R a a) := by ring
        _ ≤ Δ n a ^ 2 * J n a a := by rw [h7]; linarith
    exact le_of_mul_le_mul_left h9 h8
  have hCη : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (Q.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper vD (h n) Q.f0R Q.g0R a a := by
    obtain ⟨cA, hcA, hCev⟩ := hC
    refine ⟨1 / 4 * cA, by positivity, ?_⟩
    filter_upwards [hCev, hBhalf] with n h1 h2 a
    calc _ = 1 / 4 * (cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) := by
          rw [mul_assoc]; rfl
      _ ≤ 1 / 4 * Pat.Iper vD (h n) P.f0R P.g0R a a := mul_le_mul_of_nonneg_left (h1 a) (by norm_num)
      _ ≤ _ := h2 a
  have hΔη : ∀ a, Tendsto (fun n => Pat.Iper vD (h n) Q.f0R Q.g0R a a ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) :=
    Q.hΔ_of_assC_ev hd Pat hh hh0 hγd hCη
  have hlo := Q.hlo_diag_fam_qbil_ev Pat hD hDb hfr hD0 hslow hosc K x hx h hh hh0 r lam hxe hfull hCη hΔη
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < J n a a := (hBhalf.and hIp0).mono fun n hn a =>
    lt_of_lt_of_le (mul_pos (by norm_num) (hn.2 a)) (hn.1 a)
  -- `J_aa(1 - 2ε) ≤ I_aa(η)`
  have hlo' : ∀ a, ∀ ε > 0, ∀ᶠ n in atTop, (1 - 2 * ε) * J n a a ≤ P.IθAt_56b K x hx n η a a := by
    intro a ε hε
    filter_upwards [hlo a ε hε, hJpos] with n h1 h2
    rw [qbil_diag_scale, qbil_diag_scale, Matrix.of_apply, hIθ n] at h1
    have e : Pat.Iper vD (h n) Q.f0R Q.g0R a a = J n a a := rfl
    rw [e, rpow_neg_half_sq_mul (h2 a), mul_one] at h1
    have h3 := rpow_neg_half_sq_mul (h2 a)
    have h4 : 0 < (J n a a ^ (-(1 : ℝ) / 2)) ^ 2 := pow_pos (Real.rpow_pos_of_pos (h2 a) _) 2
    refine le_of_mul_le_mul_left (?_ : (J n a a ^ (-(1 : ℝ) / 2)) ^ 2 * _ ≤ _) h4
    calc _ = (1 - 2 * ε) * ((J n a a ^ (-(1 : ℝ) / 2)) ^ 2 * J n a a) := by ring
      _ ≤ _ := by rw [h3]; linarith
  have hdiag : ∀ a, Tendsto (fun n => B n a a) atTop (𝓝 (Γ a a)) := by
    intro a
    rw [hΓd a]
    have hBnn : ∀ n, B n a a = Δ n a ^ 2 * J n a a := fun n => by simp only [B, Matrix.of_apply]; ring
    have hAnn : ∀ n, Δ n a * P.IθAt_56b K x hx n η a a * Δ n a = Δ n a ^ 2 * P.IθAt_56b K x hx n η a a := fun n => by ring
    rw [tendsto_order]
    have e : ∀ M : Matrix (Fin q) (Fin q) ℝ, ∑ i, ∑ j, (Pi.single a (1 : ℝ) : Fin q → ℝ) i *
        (Pi.single a (1 : ℝ) : Fin q → ℝ) j * M i j = M a a := fun M => by
      rw [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
        Finset.sum_eq_single a (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    constructor
    · intro c hc
      -- `(1+ε)B + ε ≥ A → 1`
      have hcont : Tendsto (fun ε : ℝ => (1 - ε - ε) / (1 + ε)) (𝓝 0) (𝓝 ((1 - 0 - 0) / (1 + 0))) :=
        ((by fun_prop : Continuous fun ε : ℝ => 1 - ε - ε).tendsto 0).div
          ((by fun_prop : Continuous fun ε : ℝ => 1 + ε).tendsto 0) (by norm_num)
      simp only [sub_zero, add_zero, div_one] at hcont
      obtain ⟨ε, hε, hεpos⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds hc)).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      have hεpos : 0 < ε := hεpos
      filter_upwards [hup (Pi.single a 1) ε hεpos, (hAd a).eventually (lt_mem_nhds (by linarith : 1 - ε < 1))]
        with n h1 h2
      rw [e, e] at h1
      have h5 : A n a a = Δ n a * P.IθAt_56b K x hx n η a a * Δ n a := rfl
      rw [h5] at h1
      refine hε.trans_le ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    · intro c hc
      have hcont : Tendsto (fun ε : ℝ => (1 + ε) / (1 - 2 * ε)) (𝓝 0) (𝓝 ((1 + 0) / (1 - 2 * 0))) :=
        ((by fun_prop : Continuous fun ε : ℝ => 1 + ε).tendsto 0).div
          ((by fun_prop : Continuous fun ε : ℝ => 1 - 2 * ε).tendsto 0) (by norm_num)
      simp only [add_zero, mul_zero, sub_zero, div_one] at hcont
      obtain ⟨ε, ⟨hε, hε4⟩, hεpos⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)).and
        ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds) |>.and
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      have hεpos : 0 < ε := hεpos
      filter_upwards [hlo' a ε hεpos, (hAd a).eventually (gt_mem_nhds (by linarith : 1 < 1 + ε))] with n h1 h2
      rw [hAnn] at h2
      rw [hBnn]
      refine lt_of_le_of_lt ?_ hε
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Δ n a))
      nlinarith
  exact quad_squeeze_56b (A := A) (B := B) hBs hΓs hI hup hdiag

end MLEJets.Bridge.P1ScoreFamily
