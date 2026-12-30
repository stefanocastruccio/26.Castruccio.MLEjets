import MLEJets.Bridge.VerKnown_56b

/-!
# `pa-lem:verify`, unknown smoothness

`L_n = (log n)/d`; centred coordinates `τ^c = τ - 2(β-β₀)L_n`, the others unchanged; local coordinates
`u = Δ⁻¹(ϑ^c - ϑ₀^c)`, so `ϑ_a = ϑ₀_a + Δ_{aa}u_a` (`a ≠ τ`), `τ = τ₀ + Δ_{ττ}u_τ + 2L_nΔ_{ββ}u_β` (`locC_56b`).
`m_β = 1 + |log{(1+|ω|)n^{-1/d}}|` (`mU_56b`).

**`verify_unknown_56b`**: under (i)-(iii), (F1)-(F5), (E), (N), (B) hold on `𝒰ₙ × H_∘`, `𝒰ₙ` the image of
`𝒩 = {ϑ ∈ U : |β-β₀| < C₀/L_n}`, with `M_a = C_*Δ_{aa}m_a(1+|ω|)^{κ_n}`, `κ_n = C_*C₀/L_n`, `w' = w_{γ''}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open GaussianLean.Skeleton.LK (EigBdd)
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `L_n = (log n)/d`. -/
def Lsc_56b (d n : ℕ) : ℝ := Real.log n / d

/-- `ϑ` as a function of the local centred coordinates `u`. -/
def locC_56b (iτ iβ : Fin q) (L : ℝ) (θ0 Δ u : Fin q → ℝ) : Fin q → ℝ := fun a =>
  θ0 a + Δ a * u a + if a = iτ then 2 * L * (Δ iβ * u iβ) else 0

/-- The envelopes: `m_a = w_{γ_a}` for `a ≠ β`, `m_β = 1 + |log{(1+|ω|)n^{-1/d}}|`. -/
def mU_56b (iβ : Fin q) (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) (ω : E) : ℝ :=
  if a = iβ then 1 + |Real.log ((1 + ‖ω‖) * (n : ℝ) ^ (-(1 / (d : ℝ))))| else (1 + ‖ω‖) ^ (-γ a)

/-- The linear part of `locC_56b`. -/
def centL_56b (iτ iβ : Fin q) (L : ℝ) (Δ : Fin q → ℝ) : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun a => Δ a • ContinuousLinearMap.proj a +
    (if a = iτ then 2 * L * Δ iβ else 0) • ContinuousLinearMap.proj iβ

lemma locC_eq_56b (iτ iβ : Fin q) (L : ℝ) (θ0 Δ u : Fin q → ℝ) :
    locC_56b iτ iβ L θ0 Δ u = θ0 + centL_56b iτ iβ L Δ u := by
  funext a
  by_cases h : a = iτ
  · simp [locC_56b, centL_56b, h]; ring
  · simp [locC_56b, centL_56b, h]

lemma centL_single_56b {iτ iβ : Fin q} (hne : iτ ≠ iβ) (L : ℝ) (Δ : Fin q → ℝ) (a : Fin q) :
    centL_56b iτ iβ L Δ (Pi.single a 1) = Δ a • Pi.single a 1 + (if a = iβ then 2 * L * Δ iβ else 0) • Pi.single iτ 1 := by
  funext c
  simp only [centL_56b, ContinuousLinearMap.coe_pi', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  show Δ c * (Pi.single a (1 : ℝ) : Fin q → ℝ) c + (if c = iτ then 2 * L * Δ iβ else 0) * (Pi.single a (1 : ℝ) : Fin q → ℝ) iβ = _
  by_cases h1 : c = a <;> by_cases h2 : a = iβ <;> by_cases h3 : c = iτ <;> simp_all [Pi.single_apply, eq_comm]

/-- `|m| bounds`: `1 ≤ m_β`, and the log form of `m_β` for `n ≥ 1`. -/
lemma mβ_eq_56b (n : ℕ) (hn : 1 ≤ n) (ω : E) :
    1 + |Real.log ((1 + ‖ω‖) * (n : ℝ) ^ (-(1 / (d : ℝ))))| = 1 + |Real.log (1 + ‖ω‖) - Lsc_56b d n| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn0]
  unfold Lsc_56b; congr 2; ring

lemma log_sq_56b (ω : E) : |2 * Real.log (1 + ‖ω‖) - Real.log (1 + ‖ω‖ ^ 2)| ≤ 1 ∧ 0 ≤ Real.log (1 + ‖ω‖ ^ 2) ∧
    Real.log (1 + ‖ω‖ ^ 2) ≤ 2 * Real.log (1 + ‖ω‖) := by
  have hs := norm_nonneg ω
  have h1 : Real.log (1 + ‖ω‖ ^ 2) ≤ 2 * Real.log (1 + ‖ω‖) := by
    rw [show 2 * Real.log (1 + ‖ω‖) = Real.log ((1 + ‖ω‖) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 2 * Real.log (1 + ‖ω‖) ≤ Real.log 2 + Real.log (1 + ‖ω‖ ^ 2) := by
    rw [show 2 * Real.log (1 + ‖ω‖) = Real.log ((1 + ‖ω‖) ^ 2) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (1 - ‖ω‖)])
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, Real.log_nonneg (by nlinarith [sq_nonneg ‖ω‖]), h1⟩

set_option maxHeartbeats 4000000 in
/-- **`pa-lem:verify`, unknown smoothness**; see the module docstring. -/
theorem verify_unknown_56b [Nontrivial E] (P : ScoreFam_56b q N d) {iτ iβ : Fin q} {γ : Fin q → ℝ}
    (hB : P.UnknownB_56b iτ iβ γ) {D : Set E}
    (hD : Bornology.IsBounded D) {t : ∀ n : ℕ, Fin n → E} (ht : ∀ n, Function.Injective (t n)) (htD : ∀ n j, t n j ∈ D)
    {Hc : Set N} (hHc : Hc ⊆ P.H') (hη0 : P.η0 ∈ Hc) {Δ : ℕ → Fin q → ℝ} (hΔ0 : ∀ᶠ n in atTop, ∀ a, 0 < Δ n a)
    -- (i), (ii)
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : EigBdd Γ) (hΔt : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔ2 : ∃ C, ∀ᶠ n : ℕ in atTop, ∀ a, a ≠ iβ → Δ n a ^ 2 *
      ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ a)) ^ 2 ≤ C)
    -- (iii)
    (hΔβ : ∃ C, ∀ᶠ n : ℕ in atTop, Δ n iβ ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ))
    (hm4 : ∃ C, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (mU_56b iβ γ n iβ ω ^ 4) ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n)) ≤
      ENNReal.ofReal (C * n))
    (hsep : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j k, j ≠ k → (n : ℝ) ^ (-C) ≤ dist (t n j) (t n k))
    {C0' : ℝ} (hC0' : 0 < C0') {γ'' : ℝ} (hγ'' : (d : ℝ) / 2 < γ'') (hγ''2 : γ'' < P.γ') :
    ∃ Cs c₁ C₁ C₄ C₅ : ℝ, 0 < Cs ∧ 0 < c₁ ∧
      LkBase_56b P t (fun n => locC_56b iτ iβ (Lsc_56b d n) P.θ0 (Δ n))
        (fun n => {u | locC_56b iτ iβ (Lsc_56b d n) P.θ0 (Δ n) u ∈ {θ | θ ∈ P.U ∧ |θ iβ - P.θ0 iβ| < C0' / Lsc_56b d n}}) Hc
        (fun n a ω => Cs * (Δ n a * mU_56b iβ γ n a ω * (1 + ‖ω‖) ^ (Cs * C0' / Lsc_56b d n))) γ'' Γ c₁ C₁ C₄ C₅ := by
  have hd0 : (0 : ℝ) < d := by
    have := Module.finrank_pos (R := ℝ) (M := E)
    rw [finrank_euclideanSpace_fin] at this; exact_mod_cast this
  have hd1 : (1 : ℝ) ≤ d := by
    have : 0 < d := by exact_mod_cast hd0
    exact_mod_cast this
  have hne := hB.ne
  have hW1 : ∀ ω : E, 1 ≤ 1 + ‖ω‖ := fun ω => by linarith [norm_nonneg ω]
  have hw0 : ∀ a (ω : E), 0 < (1 + ‖ω‖) ^ (-γ a) := fun a ω => Real.rpow_pos_of_pos (by linarith [hW1 ω]) _
  have hw1 : ∀ a (ω : E), (1 + ‖ω‖) ^ (-γ a) ≤ 1 := fun a ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (hW1 ω) (by linarith [hB.γ_nonneg a])
  have hlW : ∀ ω : E, 0 ≤ Real.log (1 + ‖ω‖) := fun ω => Real.log_nonneg (hW1 ω)
  have hm0 : ∀ n a (ω : E), 0 ≤ mU_56b iβ γ n a ω := fun n a ω => by
    unfold mU_56b; split_ifs
    · positivity
    · exact (hw0 a ω).le
  have hmw : ∀ n a (ω : E), (1 + ‖ω‖) ^ (-γ a) ≤ mU_56b iβ γ n a ω := fun n a ω => by
    unfold mU_56b; split_ifs
    · exact (hw1 a ω).trans (by linarith [abs_nonneg (Real.log ((1 + ‖ω‖) * (n : ℝ) ^ (-(1 / (d : ℝ)))))])
    · exact le_rfl
  have hmm : ∀ n a, Measurable (mU_56b (d := d) iβ γ n a) := fun n a => by
    unfold mU_56b; split_ifs <;> fun_prop
  set Ln : ℕ → ℝ := fun n => Lsc_56b d n with hLn
  have hL0 : ∀ n, 0 ≤ Ln n := fun n => div_nonneg (Real.log_natCast_nonneg n) hd0.le
  have hnn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogt : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hnn
  have hLt : Tendsto Ln atTop atTop := hlogt.atTop_div_const hd0
  obtain ⟨R1, hR1, hetab⟩ := P.eta_bound
  obtain ⟨R2, hR2, hUb⟩ := P.U_bound
  have hC0 := P.C_nonneg
  set K := (∑ _a : Fin q, R2 * P.C) + P.C * R1 with hK
  have hK0 : 0 ≤ K := by positivity
  set C := P.C + 3 with hCdef
  have hCC : P.C ≤ C := by simp only [C]; linarith
  have hC1 : 1 ≤ C := by simp only [C]; linarith
  set Cs := max (csOf_56b K C) 2 with hCs
  have hCs0 : 0 < Cs := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hCs2 : 2 ≤ Cs := le_max_right _ _
  set κ : ℕ → ℝ := fun n => Cs * C0' / Ln n with hκ
  have hκ0 : ∀ n, 0 ≤ κ n := fun n => div_nonneg (by positivity) (hL0 n)
  have hκt : Tendsto κ atTop (𝓝 0) := tendsto_const_nhds.div_atTop hLt
  -- log bound
  have hlogη : ∀ η ∈ P.H', ∀ ω, |P.ℓ P.θ0 η ω - P.ℓ P.θ0 P.η0 ω| ≤ K := fun η hη ω => by
    refine (hetab _ P.θ0_mem η hη ω).trans ?_
    have : 0 ≤ ∑ _a : Fin q, R2 * P.C := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hduβ : ∀ v ∈ P.U, ∀ η ∈ P.H', ∀ ω, |du_56b (fun v e => P.ℓ v e ω) iβ v η| ≤ P.C + 2 * Real.log (1 + ‖ω‖) :=
    fun v hv η hη ω => by
      obtain ⟨-, h2, h3⟩ := log_sq_56b ω
      have h1 := abs_le.1 (hB.bβ v hv η hη ω)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hlog : ∀ n, ∀ θ ∈ P.U, |θ iβ - P.θ0 iβ| < C0' / Ln n → ∀ η ∈ P.H', ∀ ω,
      |P.ℓ θ η ω - P.ℓ P.θ0 P.η0 ω| ≤ K + κ n * Real.log (1 + ‖ω‖) := fun n θ hθ hβ η hη ω => by
    have h1 := mv_theta_56b (F := fun v e => P.ℓ v e ω) P.U_open P.H'_open P.U_convex (P.C2 ω) P.θ0_mem hθ P.η0_mem
      (B := fun a => P.C + if a = iβ then 2 * Real.log (1 + ‖ω‖) else 0) (fun v hv a => by
        by_cases ha : a = iβ
        · subst ha; simp only [ite_true]; exact hduβ v hv _ P.η0_mem ω
        · simp only [ha, ite_false, add_zero]
          exact (hB.b1 v hv _ P.η0_mem a ha ω).trans (mul_le_of_le_one_right hC0 (hw1 a ω)))
    have h2 := hetab θ hθ η hη ω
    have h3 : ∑ a, |θ a - P.θ0 a| * (P.C + if a = iβ then 2 * Real.log (1 + ‖ω‖) else 0) ≤
        (∑ _a : Fin q, R2 * P.C) + κ n * Real.log (1 + ‖ω‖) := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine add_le_add (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hUb θ hθ a) hC0) ?_
      calc |θ iβ - P.θ0 iβ| * (2 * Real.log (1 + ‖ω‖)) ≤ (C0' / Ln n) * (2 * Real.log (1 + ‖ω‖)) :=
            mul_le_mul_of_nonneg_right hβ.le (by linarith [hlW ω])
        _ = (2 * (C0' / Ln n)) * Real.log (1 + ‖ω‖) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (hlW ω)
            simp only [κ]; rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hCs2 (div_nonneg hC0'.le (hL0 n))
    calc _ = |(P.ℓ θ η ω - P.ℓ θ P.η0 ω) + (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ P.C * R1 + ((∑ _a : Fin q, R2 * P.C) + κ n * Real.log (1 + ‖ω‖)) := add_le_add h2 (h1.trans h3)
      _ = _ := by simp only [K]; ring
  -- the sets
  set Nn : ℕ → Set (Fin q → ℝ) := fun n => {θ | θ ∈ P.U ∧ |θ iβ - P.θ0 iβ| < C0' / Ln n} with hNn
  have hNo : ∀ n, IsOpen (Nn n) := fun n => by
    have h1 : Continuous fun θ : Fin q → ℝ => |θ iβ - P.θ0 iβ| := by fun_prop
    exact P.U_open.inter (isOpen_lt h1 (continuous_const (y := C0' / Ln n)))
  have hNU : ∀ n, Nn n ⊆ P.U := fun n θ h => h.1
  set 𝒰 : ℕ → Set (Fin q → ℝ) := fun n => {u | locC_56b iτ iβ (Ln n) P.θ0 (Δ n) u ∈ Nn n} with h𝒰def
  obtain ⟨CΔ, hCΔ⟩ := hΔβ
  -- `L_nΔ_β → 0`
  have hnh : ∀ B : ℝ, Tendsto (fun n : ℕ => (B * Real.log n) * (n : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := fun B => by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 := (h1.comp hnn).const_mul B
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.rpow_neg (Nat.cast_nonneg n)]; ring
  have hΔL : Tendsto (fun n => Ln n * Δ n iβ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnh (CΔ / d)) ?_ ?_
    · filter_upwards [hΔ0] with n hn using mul_nonneg (hL0 n) (hn iβ).le
    · filter_upwards [hCΔ] with n hn
      calc Ln n * Δ n iβ ≤ Ln n * (CΔ * (n : ℝ) ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left hn (hL0 n)
        _ = _ := by simp only [Ln, Lsc_56b]; ring
  have hballs : ∀ T, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n := by
    intro T
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 (P.U_open.mem_nhds P.θ0_mem)
    have h : ∀ᶠ n in atTop, ∀ a, |Δ n a| * |T| < ε / 4 := by
      rw [eventually_all]
      intro a
      have h1 : Tendsto (fun n => |Δ n a| * |T|) atTop (𝓝 0) := by simpa using ((hΔt a).abs).mul_const |T|
      exact h1.eventually (gt_mem_nhds (by positivity))
    have hx : Tendsto (fun n => (Ln n * Δ n iβ) * |T|) atTop (𝓝 0) := by simpa using hΔL.mul_const |T|
    filter_upwards [h, hx.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)), hx.eventually (gt_mem_nhds hC0'), hΔ0,
      hLt.eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 u hu
    have hu' : ∀ a, |u a| ≤ |T| := fun a => ((norm_le_pi_norm u a).trans (by simpa using hu)).trans (le_abs_self T)
    have hβv : locC_56b iτ iβ (Ln n) P.θ0 (Δ n) u iβ - P.θ0 iβ = Δ n iβ * u iβ := by
      simp only [locC_56b]; rw [ite_eq_right (Ne.symm hne)]; ring
    refine ⟨hεS ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_) (half_lt_self hε)
      show ‖(P.θ0 a + Δ n a * u a + if a = iτ then 2 * Ln n * (Δ n iβ * u iβ) else 0) - P.θ0 a‖ ≤ ε / 2
      rw [show (P.θ0 a + Δ n a * u a + if a = iτ then 2 * Ln n * (Δ n iβ * u iβ) else 0) - P.θ0 a =
        Δ n a * u a + if a = iτ then 2 * Ln n * (Δ n iβ * u iβ) else 0 by ring, Real.norm_eq_abs]
      have h6 : |Δ n a * u a| ≤ ε / 4 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hu' a) (abs_nonneg _)).trans (h1 a).le
      have h7 : |if a = iτ then 2 * Ln n * (Δ n iβ * u iβ) else 0| ≤ ε / 4 := by
        split_ifs
        · rw [abs_mul, abs_of_nonneg (by linarith [hL0 n] : 0 ≤ 2 * Ln n), abs_mul, abs_of_pos (h4 iβ)]
          calc _ ≤ 2 * Ln n * (Δ n iβ * |T|) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu' iβ) (h4 iβ).le) (by linarith [hL0 n])
            _ = 2 * ((Ln n * Δ n iβ) * |T|) := by ring
            _ ≤ _ := by linarith
        · rw [abs_zero]; positivity
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ ε / 2 := by linarith
    · show |locC_56b iτ iβ (Ln n) P.θ0 (Δ n) u iβ - P.θ0 iβ| < C0' / Ln n
      rw [hβv, abs_mul, abs_of_pos (h4 iβ), lt_div_iff₀ h5]
      calc _ ≤ Δ n iβ * |T| * Ln n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu' iβ) (h4 iβ).le) h5.le
        _ = (Ln n * Δ n iβ) * |T| := by ring
        _ < C0' := h3
  -- chain rule
  have hch := fun n ω => chain_56b (F := fun v e => P.ℓ v e ω) (hNo n) P.H'_open ((P.C2 ω).mono (prod_mono_left (hNU n)))
    P.θ0 (centL_56b iτ iβ (Ln n) (Δ n)) (Δ n) (fun a => if a = iβ then 2 * Ln n * Δ n iβ else 0) (fun _ => iτ)
    (centL_single_56b hne (Ln n) (Δ n))
  simp only [← locC_eq_56b] at hch
  -- derivatives involving `τ` vanish
  have hτ1 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω c, duu_56b (fun v e => P.ℓ v e ω) iτ c θ η = 0 := fun θ hθ η hη ω c => by
    have h1 : (fun v => du_56b (fun v e => P.ℓ v e ω) iτ v η) =ᶠ[𝓝 θ] fun _ => 1 := by
      filter_upwards [P.U_open.mem_nhds hθ] with v hv using hB.tau v hv η hη ω
    unfold duu_56b; rw [h1.fderiv_eq]; simp
  have hτ2 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω c, duu_56b (fun v e => P.ℓ v e ω) c iτ θ η = 0 := fun θ hθ η hη ω c => by
    rw [duu_symm_56b P.U_open P.H'_open (P.C2 ω) hθ hη]; exact hτ1 θ hθ η hη ω c
  have hτ3 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω, dun_56b (fun v e => P.ℓ v e ω) iτ θ η = 0 := fun θ hθ η hη ω => by
    have h1 : (fun e => du_56b (fun v e => P.ℓ v e ω) iτ θ e) =ᶠ[𝓝 η] fun _ => 1 := by
      filter_upwards [P.H'_open.mem_nhds hη] with e he using hB.tau θ hθ e he ω
    unfold dun_56b; rw [h1.fderiv_eq]; simp
  have hfm := P.f_meas P.θ0_mem P.η0_mem
  have hev : ∀ ω, P.f P.θ0 P.η0 (-ω) = P.f P.θ0 P.η0 ω := fun ω => by
    unfold ScoreFam_56b.f; rw [P.even _ P.θ0_mem _ P.η0_mem]
  have hV : ∀ᶠ n in atTop, LogV2_56b (fun u η ω => P.ℓ (locC_56b iτ iβ (Ln n) P.θ0 (Δ n) u) η ω - P.ℓ P.θ0 P.η0 ω) (𝒰 n) Hc
      (Δ n) (mU_56b iβ γ n) K (κ n) C P.γ' := by
    filter_upwards [hΔ0, eventually_ge_atTop 1] with n hn hn1 u hu η hη ω
    obtain ⟨-, -, hc⟩ := hch n ω
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc u hu η (hHc hη)
    have hθU : locC_56b iτ iβ (Ln n) P.θ0 (Δ n) u ∈ P.U := hu.1
    simp only [du_sub_56b, duu_sub_56b, dn_sub_56b, dnn_sub_56b, dun_sub_56b]
    have hw' : 0 ≤ (1 + ‖ω‖) ^ (-P.γ') := by positivity
    refine ⟨hlog n _ hθU hu.2 η (hHc hη) ω, fun a => ?_, fun a b => ?_, ?_, ?_, fun a => ?_⟩
    · rw [c1 a]
      by_cases ha : a = iβ
      · subst ha
        rw [ite_eq_left rfl, hB.tau _ hθU η (hHc hη) ω, mul_one,
          show ∀ x : ℝ, Δ n a * x + 2 * Ln n * Δ n a = Δ n a * (x + 2 * Ln n) from fun x => by ring, abs_mul, abs_of_pos (hn a)]
        have h1 := hB.bβ _ hθU η (hHc hη) ω
        obtain ⟨h2, -, -⟩ := log_sq_56b ω
        have hmβ : mU_56b a γ n a ω = 1 + |Real.log (1 + ‖ω‖) - Ln n| := by
          unfold mU_56b; rw [ite_eq_left rfl, mβ_eq_56b n hn1 ω]
        have h3 : |du_56b (fun v e => P.ℓ v e ω) a (locC_56b iτ a (Ln n) P.θ0 (Δ n) u) η + 2 * Ln n| ≤ C * mU_56b a γ n a ω := by
          rw [hmβ]
          set x := du_56b (fun v e => P.ℓ v e ω) a (locC_56b iτ a (Ln n) P.θ0 (Δ n) u) η
          have h4 : x + 2 * Ln n = (x + Real.log (1 + ‖ω‖ ^ 2)) + (2 * Real.log (1 + ‖ω‖) - Real.log (1 + ‖ω‖ ^ 2)) -
              2 * (Real.log (1 + ‖ω‖) - Ln n) := by ring
          rw [h4]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_two]
          have h5 := abs_add_le (x + Real.log (1 + ‖ω‖ ^ 2)) (2 * Real.log (1 + ‖ω‖) - Real.log (1 + ‖ω‖ ^ 2))
          have h6 := abs_nonneg (Real.log (1 + ‖ω‖) - Ln n)
          simp only [C]; nlinarith
        calc _ ≤ Δ n a * (C * mU_56b a γ n a ω) := mul_le_mul_of_nonneg_left h3 (hn a).le
          _ = _ := by ring
      · rw [ite_eq_right ha, zero_mul, add_zero, abs_mul, abs_of_pos (hn a)]
        have hma : mU_56b iβ γ n a ω = (1 + ‖ω‖) ^ (-γ a) := by unfold mU_56b; rw [ite_eq_right ha]
        rw [hma]
        calc _ ≤ Δ n a * (P.C * (1 + ‖ω‖) ^ (-γ a)) := mul_le_mul_of_nonneg_left (hB.b1 _ hθU η (hHc hη) a ha ω) (hn a).le
          _ = P.C * (Δ n a * (1 + ‖ω‖) ^ (-γ a)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCC (mul_nonneg (hn a).le (hw0 a ω).le)
    · rw [c2 a b, hτ2 _ hθU η (hHc hη) ω a, hτ1 _ hθU η (hHc hη) ω b, hτ1 _ hθU η (hHc hη) ω iτ]
      simp only [mul_zero, add_zero]
      rw [abs_mul, abs_mul, abs_of_pos (hn a), abs_of_pos (hn b)]
      calc _ ≤ Δ n a * (Δ n b * (P.C * ((1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-γ b)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB.b2 _ hθU η (hHc hη) a b ω) (hn b).le) (hn a).le
        _ = P.C * ((Δ n a * (1 + ‖ω‖) ^ (-γ a)) * (Δ n b * (1 + ‖ω‖) ^ (-γ b))) := by ring
        _ ≤ C * ((Δ n a * mU_56b iβ γ n a ω) * (Δ n b * mU_56b iβ γ n b ω)) := by
            have h1 := mul_le_mul_of_nonneg_left (hmw n a ω) (hn a).le
            have h2 := mul_le_mul_of_nonneg_left (hmw n b ω) (hn b).le
            have h3 := mul_nonneg (hn b).le (hw0 b ω).le
            have h4 := mul_nonneg (hn a).le (hm0 n a ω)
            exact mul_le_mul hCC (mul_le_mul h1 h2 h3 h4)
              (mul_nonneg (mul_nonneg (hn a).le (hw0 a ω).le) h3) (by linarith)
    · rw [c3]; exact (P.bη _ hθU η (hHc hη) ω).trans (mul_le_mul_of_nonneg_right hCC hw')
    · rw [c4]; exact (P.bηη _ hθU η (hHc hη) ω).trans (mul_le_mul_of_nonneg_right hCC hw')
    · rw [c5 a, hτ3 _ hθU η (hHc hη) ω, smul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (hn a)]
      calc _ ≤ Δ n a * (P.C * ((1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-P.γ'))) :=
            mul_le_mul_of_nonneg_left (hB.b3 _ hθU η (hHc hη) a ω) (hn a).le
        _ = P.C * (Δ n a * (1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-P.γ')) := by ring
        _ ≤ C * (Δ n a * mU_56b iβ γ n a ω * (1 + ‖ω‖) ^ (-P.γ')) := by
            have h1 := mul_le_mul_of_nonneg_left (hmw n a ω) (hn a).le
            exact mul_le_mul hCC (mul_le_mul_of_nonneg_right h1 hw')
              (mul_nonneg (mul_nonneg (hn a).le (hw0 a ω).le) hw') (by linarith)
  -- (V3)
  obtain ⟨Cg, hCg0, hCg⟩ := mass_env_56b hD P
  obtain ⟨C2, hC2⟩ := hΔ2
  obtain ⟨C4, hC4⟩ := hm4
  have hma : ∀ n a, a ≠ iβ → ∀ ω : E, mU_56b iβ γ n a ω = (1 + ‖ω‖) ^ (-γ a) := fun n a ha ω => by
    unfold mU_56b; rw [ite_eq_right ha]
  have hmβ1 : ∀ n (ω : E), 1 ≤ mU_56b iβ γ n iβ ω := fun n ω => by
    unfold mU_56b; rw [ite_eq_left rfl]; linarith [abs_nonneg (Real.log ((1 + ‖ω‖) * (n : ℝ) ^ (-(1 / (d : ℝ)))))]
  have hV2a : ∀ᶠ n in atTop, ∀ a, a ≠ iβ → ∫⁻ ω, ENNReal.ofReal ((Δ n a * mU_56b iβ γ n a ω) ^ 2)
      ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n)) ≤ ENNReal.ofReal (Cg * C2) := by
    filter_upwards [hC2, eventually_ge_atTop 1] with n h1 h2 a ha
    simp only [hma n a ha, mul_pow]
    rw [show (fun ω : E => ENNReal.ofReal (Δ n a ^ 2 * ((1 + ‖ω‖) ^ (-γ a)) ^ 2)) = fun ω =>
      ENNReal.ofReal (Δ n a ^ 2) * ENNReal.ofReal (((1 + ‖ω‖) ^ (-γ a)) ^ 2) from
      funext fun ω => ENNReal.ofReal_mul (sq_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hCg n h2 (t n) (ht n) (htD n) (γ a) (hB.γ_nonneg a)) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = Cg * (Δ n a ^ 2 * ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ a)) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1 a ha) hCg0
  -- `Δ_β² ≤ C²/n`
  have hΔβ2 : ∀ᶠ n : ℕ in atTop, Δ n iβ ^ 2 * n ≤ CΔ ^ 2 := by
    filter_upwards [hCΔ, hΔ0, eventually_ge_atTop 1] with n h1 h2 h3
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
    have h4 := pow_le_pow_left₀ (h2 iβ).le h1 2
    have h5 : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 * n = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hn0.ne']
    calc _ ≤ (CΔ * (n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 * n := mul_le_mul_of_nonneg_right h4 hn0.le
      _ = CΔ ^ 2 * (((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 * n) := by ring
      _ = _ := by rw [h5, mul_one]
  have hβ4 : ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Δ n iβ ^ 2 * mU_56b iβ γ n iβ ω ^ 4)
      ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n)) ≤ ENNReal.ofReal (CΔ ^ 2 * |C4|) := by
    filter_upwards [hC4, hΔβ2] with n h1 h2
    rw [show (fun ω : E => ENNReal.ofReal (Δ n iβ ^ 2 * mU_56b iβ γ n iβ ω ^ 4)) = fun ω =>
      ENNReal.ofReal (Δ n iβ ^ 2) * ENNReal.ofReal (mU_56b iβ γ n iβ ω ^ 4) from
      funext fun ω => ENNReal.ofReal_mul (sq_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Δ n iβ ^ 2 * (C4 * n) = (Δ n iβ ^ 2 * n) * C4 := by ring
      _ ≤ (Δ n iβ ^ 2 * n) * |C4| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hV2 : ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((Δ n a * mU_56b iβ γ n a ω) ^ 2)
      ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n)) ≤ ENNReal.ofReal (max (Cg * C2) (CΔ ^ 2 * |C4|)) := by
    filter_upwards [hV2a, hβ4] with n h1 h2 a
    by_cases ha : a = iβ
    · subst ha
      refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) (h2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hmβ1 n ω) (by norm_num)) (sq_nonneg _)
    · exact (h1 a ha).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hV4 : ∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Δ n a * mU_56b iβ γ n a ω) ^ 4)
      ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n))) atTop (𝓝 0) := fun a => by
    have h1 : Tendsto (fun n => ENNReal.ofReal (Δ n a ^ 2) * ENNReal.ofReal (max (Cg * C2) (CΔ ^ 2 * |C4|))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ENNReal.ofReal (Δ n a ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((hΔt a).pow 2); simpa using this
      have h3 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (max (Cg * C2) (CΔ ^ 2 * |C4|))) h2
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [zero_mul] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hV2, hβ4] with n hn hn4
    by_cases ha : a = iβ
    · subst ha
      refine le_trans ?_ (mul_le_mul_right (hn4.trans (ENNReal.ofReal_le_ofReal (le_max_right (Cg * C2) _))) _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · refine le_trans ?_ (mul_le_mul_right (hn a) _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), hma n a ha]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (Δ n a * (1 + ‖ω‖) ^ (-γ a)) ^ 2 ≤ Δ n a ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hw0 a ω).le (hw1 a ω))
      calc _ = (Δ n a * (1 + ‖ω‖) ^ (-γ a)) ^ 2 * (Δ n a * (1 + ‖ω‖) ^ (-γ a)) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  -- `ϰ ≤ n^{C₁}`
  have hvk : ∃ C₁ : ℝ, ∀ᶠ n : ℕ in atTop, varkappa_55e (P.f P.θ0 P.η0) 0 (t n) ≤ ENNReal.ofReal ((n : ℝ) ^ C₁) := by
    obtain ⟨Csep, hCsep⟩ := hsep
    obtain ⟨_, _, _, _, _, h⟩ := separated_55e (d := d) P.β0_gt P.c0_pos P.C0
    obtain ⟨_, C₁, h⟩ := h |Csep|
    refine ⟨C₁, ?_⟩
    filter_upwards [hCsep, eventually_ge_atTop 2] with n h1 h2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact (h _ hfm hev P.lo P.hi n h2 (t n) ((n : ℝ) ^ (-|Csep|)) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [abs_nonneg Csep]))
      (fun j k hjk => (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_abs_self _))).trans (h1 j k hjk)) le_rfl).2
  have hmg : ∀ᶠ n : ℕ in atTop, ∀ a (ω : E), mU_56b iβ γ n a ω ≤ 1 * (1 + Real.log n + Real.log (1 + ‖ω‖)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn a ω
    have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [one_mul]
    by_cases ha : a = iβ
    · subst ha
      unfold mU_56b; rw [ite_eq_left rfl, mβ_eq_56b n hn ω]
      have h1 : Lsc_56b d n ≤ Real.log n := div_le_self hln hd1
      have h2 : 0 ≤ Lsc_56b d n := hL0 n
      have h3 : |Real.log (1 + ‖ω‖) - Lsc_56b d n| ≤ Real.log (1 + ‖ω‖) + Lsc_56b d n := by
        rw [abs_le]; constructor <;> linarith [hlW ω]
      linarith
    · rw [hma n a ha]; linarith [hw1 a ω, hlW ω]
  have hsm : ∀ a (A : ℝ), ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ ω : E, ‖ω‖ ≤ (n : ℝ) ^ A → Δ n a * mU_56b iβ γ n a ω ≤ ε := by
    intro a A ε hε
    by_cases ha : a = iβ
    · subst ha
      have h1 := (hnh (CΔ * (4 + |A|))).eventually (gt_mem_nhds hε)
      filter_upwards [h1, hCΔ, hmg, hlogt.eventually_ge_atTop 1, eventually_ge_atTop 1, hΔ0] with n h1 h2 h3 h4 h5 h6 ω hω
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h5
      have hn0 : (0 : ℝ) < n := by linarith
      have h7 : 1 ≤ (n : ℝ) ^ |A| := Real.one_le_rpow hn1 (abs_nonneg _)
      have h8 : 1 + ‖ω‖ ≤ 2 * (n : ℝ) ^ |A| := by
        have := hω.trans (Real.rpow_le_rpow_of_exponent_le hn1 (le_abs_self A)); linarith
      have h9 : Real.log (1 + ‖ω‖) ≤ 1 + |A| * Real.log n := by
        calc _ ≤ Real.log (2 * (n : ℝ) ^ |A|) := Real.log_le_log (by linarith [hW1 ω]) h8
          _ = Real.log 2 + |A| * Real.log n := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn0]
          _ ≤ _ := by have := Real.log_two_lt_d9; linarith
      have h10 : mU_56b a γ n a ω ≤ (4 + |A|) * Real.log n := by
        refine (h3 a ω).trans ?_
        rw [one_mul]; nlinarith
      calc Δ n a * mU_56b a γ n a ω ≤ (CΔ * (n : ℝ) ^ (-(1 / 2) : ℝ)) * ((4 + |A|) * Real.log n) :=
            mul_le_mul h2 h10 (hm0 n a ω) ((h6 a).le.trans h2)
        _ = (CΔ * (4 + |A|) * Real.log n) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by ring
        _ ≤ ε := h1.le
    · filter_upwards [(hΔt a).eventually (Iic_mem_nhds hε), hΔ0] with n h1 h2 ω _
      rw [hma n a ha]
      exact (mul_le_of_le_one_right (h2 a).le (hw1 a ω)).trans h1
  have hκl : ∃ Cκ, ∀ᶠ n : ℕ in atTop, κ n * Real.log n ≤ Cκ := by
    refine ⟨Cs * C0' * d, ?_⟩
    filter_upwards [hlogt.eventually_gt_atTop 0] with n hn
    simp only [κ, Ln, Lsc_56b]
    apply le_of_eq; field_simp
  obtain ⟨c₁, C₁, C₄, C₅, hc₁, h⟩ := verify_core_56b (β₀ := P.β0)
    (Λ := fun n u η ω => P.ℓ (locC_56b iτ iβ (Ln n) P.θ0 (Δ n) u) η ω - P.ℓ P.θ0 P.η0 ω)
    (l0 := fun b ω => P.ℓ P.θ0 b ω - P.ℓ P.θ0 P.η0 ω) (𝒰 := 𝒰) (H' := P.H') (Hc := Hc) (K := K) (C := C) (γ' := P.γ')
    (γ'' := γ'') (Δ := Δ) (m := mU_56b iβ γ) (κ := κ) (Cs := Cs)
    hD hfm hev P.β0_gt P.c0_pos P.lo P.hi ht htD (fun n => (hch n 0).1) P.H'_open hHc hballs
    (fun n u hu η hη => (P.cont _ hu.1 η (hHc hη)).measurable.sub (P.cont _ P.θ0_mem _ P.η0_mem).measurable)
    (fun b hb => (P.cont _ P.θ0_mem b (hHc hb)).measurable.sub (P.cont _ P.θ0_mem _ P.η0_mem).measurable)
    (fun n ω => ((hch n ω).2.1).sub contDiffOn_const) hK0 hC1 P.γ'_pos
    (fun b hb ω => hlogη b (hHc hb) ω) hΔ0 hΔt hm0 hmm
    hκ0 hκt hκl ((hκt.eventually (gt_mem_nhds (sub_pos.2 hγ''2))).mono fun n hn => hn.le) hV ⟨_, hV2⟩ hV4
    (Or.inr ⟨hvk, ⟨1, zero_le_one, hmg⟩, hsm⟩) (le_max_left _ _)
  exact ⟨Cs, c₁, C₁, C₄, C₅, hCs0, hc₁, pack_56b P hη0 hΓ hballs fun b hb => h b hb⟩

end MLEJets.Verify56b
