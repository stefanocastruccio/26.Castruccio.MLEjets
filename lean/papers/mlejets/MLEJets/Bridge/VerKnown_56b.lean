import MLEJets.Bridge.VerFam_56b
import GaussianLean.Lattice.BallPowerDiverge
import MLEJets.Skeleton.Part1

/-!
# `pa-lem:verify`, known smoothness

* `LkBase_56b`: (F1)-(F5), (E), (N) on `𝒰ₙ × H_∘` at the base point `(ϑ₀,η₀)` and (B) at every `η ∈ H_∘`, for the
  parametrisation `ϑ = par n u`, `μ = μ_T`, `r^b_{u,η} = f_{par(u),η}/f_{ϑ₀,b} - 1`;
* **`verify_known_56b`**: (F1)-(F5), (E), (N), (B) with `𝒰ₙ = Δ⁻¹(U-ϑ₀)`, `M_a = C_*Δ_{aa}m_a`, `w' = w_{γ'}`;
* **`verify_PK_56b`**: (P) and (K) under `ass:ident`;
* **`info_known_56b`**: `ass:info` gives (i)-(ii) for `Δ = diag(I_n)^{-1/2}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric Matrix ProbabilityTheory
open GaussianLean.Skeleton.LK (EigBdd quad HypP cubeHull)
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The symbol `r^b_{u,η} = f_{par(u),η}/f_{ϑ₀,b} - 1` at the base point `(ϑ₀,b)`. -/
def ScoreFam_56b.rb (P : ScoreFam_56b q N d) (par : ℕ → (Fin q → ℝ) → (Fin q → ℝ)) (b : N) (n : ℕ) (u : Fin q → ℝ) (η : N)
    (ω : E) : ℝ := P.f (par n u) η ω / P.f P.θ0 b ω - 1

/-- **The hypotheses (F1)-(F5), (E), (N), (B) of `sec:lk-hyp`** on `𝒰ₙ × H_∘` (no noise), with `μ = μ_T`, normalised envelopes
`M`, `w' = w_γ`, `Γₙ = Γ n`, and one set of constants. (B) at `η`: (F2)-(F4) except the eigenvalue condition, and (E), for the
representation at the base point `(ϑ₀,η)`, `H = {η}`, `𝒰ₙ = {|u| ≤ T}`, the same constants and `Δ` (in `M`). -/
def LkBase_56b (P : ScoreFam_56b q N d) (t : ∀ n : ℕ, Fin n → E) (par : ℕ → (Fin q → ℝ) → (Fin q → ℝ))
    (𝒰 : ℕ → Set (Fin q → ℝ)) (Hc : Set N) (M : ℕ → Fin q → E → ℝ) (γ : ℝ) (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (c₁ C₁ C₄ C₅ : ℝ) : Prop :=
  F1_56b (P.f P.θ0 P.η0) t (P.rb par P.η0) 𝒰 Hc c₁ C₁ ∧
  F2_56b (P.f P.θ0 P.η0) t (P.rb par P.η0) Hc ∧
  F3_56b (P.f P.θ0 P.η0) t ∧
  (EigBdd Γ ∧ F4_56b (P.f P.θ0 P.η0) t M C₄) ∧
  F5_56b (P.f P.θ0 P.η0) t C₅ ∧
  E_56b (P.rb par P.η0) 𝒰 Hc P.H' M ∧
  N_56b (P.rb par P.η0) 𝒰 Hc M γ C₅ ∧
  ∀ η ∈ Hc, F2_56b (P.f P.θ0 η) t (P.rb par η) {η} ∧ F3_56b (P.f P.θ0 η) t ∧ F4_56b (P.f P.θ0 η) t M C₄ ∧
    ∀ T : ℝ, E_56b (P.rb par η) (fun _ => closedBall 0 T) {η} P.H' M

/-- From the conclusion of `verify_core_56b` to `LkBase_56b`. -/
theorem pack_56b (P : ScoreFam_56b q N d) {t : ∀ n : ℕ, Fin n → E} {par : ℕ → (Fin q → ℝ) → (Fin q → ℝ)}
    {𝒰 : ℕ → Set (Fin q → ℝ)} {Hc : Set N} (hη0 : P.η0 ∈ Hc) {M : ℕ → Fin q → E → ℝ} {γ : ℝ}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : EigBdd Γ) {c₁ C₁ C₄ C₅ : ℝ}
    (hballs : ∀ T, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (h : ∀ b ∈ Hc,
      let fb : E → ℝ := fun ω => P.f P.θ0 P.η0 ω * Real.exp (P.ℓ P.θ0 b ω - P.ℓ P.θ0 P.η0 ω)
      let r : ℕ → (Fin q → ℝ) → N → E → ℝ := fun n u η ω =>
        Real.exp ((P.ℓ (par n u) η ω - P.ℓ P.θ0 P.η0 ω) - (P.ℓ P.θ0 b ω - P.ℓ P.θ0 P.η0 ω)) - 1
      F1_56b fb t r 𝒰 Hc c₁ C₁ ∧ F2_56b fb t r Hc ∧ F3_56b fb t ∧ F4_56b fb t M C₄ ∧ F5_56b fb t C₅ ∧
        E_56b r 𝒰 Hc P.H' M ∧ N_56b r 𝒰 Hc M γ C₅) :
    LkBase_56b P t par 𝒰 Hc M γ Γ c₁ C₁ C₄ C₅ := by
  have e1 : ∀ b, (fun ω => P.f P.θ0 P.η0 ω * Real.exp (P.ℓ P.θ0 b ω - P.ℓ P.θ0 P.η0 ω)) = P.f P.θ0 b := fun b => by
    funext ω; unfold ScoreFam_56b.f; rw [← Real.exp_add]; congr 1; ring
  have e2 : ∀ b, (fun n u η ω => Real.exp ((P.ℓ (par n u) η ω - P.ℓ P.θ0 P.η0 ω) -
      (P.ℓ P.θ0 b ω - P.ℓ P.θ0 P.η0 ω)) - 1) = P.rb par b := fun b => by
    funext n u η ω; unfold ScoreFam_56b.rb ScoreFam_56b.f; rw [← Real.exp_sub]; congr 2; ring
  simp only [e1, e2] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h _ hη0
  refine ⟨h1, h2, h3, ⟨hΓ, h4⟩, h5, h6, h7, fun η hη => ?_⟩
  obtain ⟨-, k2, k3, k4, -, k6, -⟩ := h η hη
  exact ⟨F2_mono_56b k2 (singleton_subset_iff.2 hη), k3, k4, fun T =>
    E_mono_56b k6 (hballs T) (singleton_subset_iff.2 hη)⟩

/-- The Fisher information `½tr(Σ₀⁻¹∂_aΣΣ₀⁻¹∂_bΣ)`, `∂_aΣ = Σ[s_af₀]`, for scores `s_a` relative to `f₀`. -/
def infoMat_56b (f₀ : E → ℝ) (s : Fin q → E → ℝ) {n : ℕ} (t : Fin n → E) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => (1 / 2 : ℝ) * ((specCov volume t f₀)⁻¹ * specCov volume t (fun ω => s a ω * f₀ ω) *
    (specCov volume t f₀)⁻¹ * specCov volume t (fun ω => s b ω * f₀ ω)).trace

/-- Known smoothness: `ϑ = ϑ₀ + Δu`. -/
def locK_56b (θ0 : Fin q → ℝ) (Δ : Fin q → ℝ) (u : Fin q → ℝ) : Fin q → ℝ := fun a => θ0 a + Δ a * u a

/-- The linear map `u ↦ Δu`. -/
def diagL_56b (Δ : Fin q → ℝ) : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun a => Δ a • ContinuousLinearMap.proj a

lemma locK_eq_56b (θ0 Δ u : Fin q → ℝ) : locK_56b θ0 Δ u = θ0 + diagL_56b Δ u := by
  funext a; simp [locK_56b, diagL_56b]

/-- `{|u| ≤ T} ⊆ Δ⁻¹(S - ϑ₀)` eventually, `S` a neighbourhood of `ϑ₀`. -/
lemma ballsK_56b {θ0 : Fin q → ℝ} {S : Set (Fin q → ℝ)} (hS : S ∈ 𝓝 θ0) {Δ : ℕ → Fin q → ℝ}
    (hΔt : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ {u | locK_56b θ0 (Δ n) u ∈ S} := by
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  have h : ∀ᶠ n in atTop, ∀ a, |Δ n a| * |T| < ε / 2 := by
    rw [eventually_all]
    intro a
    have h1 : Tendsto (fun n => |Δ n a| * |T|) atTop (𝓝 0) := by simpa using ((hΔt a).abs).mul_const |T|
    exact h1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h] with n hn u hu
  refine hεS ?_
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_) (half_lt_self hε)
  have hu' : |u a| ≤ |T| := ((norm_le_pi_norm u a).trans (by simpa using hu)).trans (le_abs_self T)
  show ‖θ0 a + Δ n a * u a - θ0 a‖ ≤ ε / 2
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hu' (abs_nonneg _)).trans (hn a).le

set_option maxHeartbeats 1000000 in
/-- **`pa-lem:verify`, known smoothness, (F1)-(F5), (E), (N), (B)**; see the module docstring. -/
theorem verify_known_56b [Nontrivial E] (P : ScoreFam_56b q N d) {γ : Fin q → ℝ} (hB : P.KnownB_56b γ) {D : Set E}
    (hD : Bornology.IsBounded D) {t : ∀ n : ℕ, Fin n → E} (ht : ∀ n, Function.Injective (t n)) (htD : ∀ n j, t n j ∈ D)
    {Hc : Set N} (hHc : Hc ⊆ P.H') (hη0 : P.η0 ∈ Hc) {Δ : ℕ → Fin q → ℝ} (hΔ0 : ∀ᶠ n in atTop, ∀ a, 0 < Δ n a)
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : EigBdd Γ) (hΔt : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔ2 : ∃ C, ∀ᶠ n : ℕ in atTop, ∀ a, Δ n a ^ 2 *
      ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ a)) ^ 2 ≤ C) :
    ∃ Cs c₁ C₁ C₄ C₅ : ℝ, 0 < Cs ∧ 0 < c₁ ∧
      LkBase_56b P t (fun n => locK_56b P.θ0 (Δ n)) (fun n => {u | locK_56b P.θ0 (Δ n) u ∈ P.U}) Hc
        (fun n a ω => Cs * (Δ n a * (1 + ‖ω‖) ^ (-γ a))) P.γ' Γ c₁ C₁ C₄ C₅ := by
  have hUn : P.U ∈ 𝓝 P.θ0 := P.U_open.mem_nhds P.θ0_mem
  have hballs := fun T => ballsK_56b hUn hΔt T
  have hW1 : ∀ ω : E, 1 ≤ 1 + ‖ω‖ := fun ω => by linarith [norm_nonneg ω]
  have hw0 : ∀ a (ω : E), 0 < (1 + ‖ω‖) ^ (-γ a) := fun a ω => Real.rpow_pos_of_pos (by linarith [hW1 ω]) _
  have hw1 : ∀ a (ω : E), (1 + ‖ω‖) ^ (-γ a) ≤ 1 := fun a ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (hW1 ω) (by linarith [hB.γ_nonneg a])
  obtain ⟨R1, hR1, hetab⟩ := P.eta_bound
  obtain ⟨R2, hR2, hUb⟩ := P.U_bound
  have hC0 := P.C_nonneg
  set K := (∑ _a : Fin q, R2 * P.C) + P.C * R1 with hK
  have hK0 : 0 ≤ K := by positivity
  set C := P.C + 1
  -- log bound
  have hlog : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω, |P.ℓ θ η ω - P.ℓ P.θ0 P.η0 ω| ≤ K := fun θ hθ η hη ω => by
    have h1 := mv_theta_56b (F := fun v e => P.ℓ v e ω) P.U_open P.H'_open P.U_convex (P.C2 ω) P.θ0_mem hθ P.η0_mem
      (B := fun _ => P.C) (fun v hv a => (hB.b1 v hv _ P.η0_mem a ω).trans (mul_le_of_le_one_right hC0 (hw1 a ω)))
    have h2 := hetab θ hθ η hη ω
    calc _ = |(P.ℓ θ η ω - P.ℓ θ P.η0 ω) + (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ P.C * R1 + ∑ _a : Fin q, R2 * P.C := add_le_add h2 (h1.trans (Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (hUb θ hθ a) hC0))
      _ = K := add_comm _ _
  set 𝒰 : ℕ → Set (Fin q → ℝ) := fun n => {u | locK_56b P.θ0 (Δ n) u ∈ P.U} with h𝒰def
  have hA : ∀ n a, diagL_56b (Δ n) (Pi.single a 1) = Δ n a • Pi.single a 1 + (0 : ℝ) • Pi.single a 1 := fun n a => by
    funext c
    by_cases h : c = a
    · subst h; simp [diagL_56b]
    · simp [diagL_56b, h]
  have hch := fun n ω => chain_56b (F := fun v e => P.ℓ v e ω) P.U_open P.H'_open (P.C2 ω) P.θ0 (diagL_56b (Δ n)) (Δ n)
    (fun _ => 0) id (hA n)
  simp only [← locK_eq_56b] at hch
  have hfm := P.f_meas P.θ0_mem P.η0_mem
  have hev : ∀ ω, P.f P.θ0 P.η0 (-ω) = P.f P.θ0 P.η0 ω := fun ω => by
    unfold ScoreFam_56b.f; rw [P.even _ P.θ0_mem _ P.η0_mem]
  have hV : ∀ᶠ n in atTop, LogV2_56b (fun u η ω => P.ℓ (locK_56b P.θ0 (Δ n) u) η ω - P.ℓ P.θ0 P.η0 ω) (𝒰 n) Hc (Δ n)
      (fun a ω => (1 + ‖ω‖) ^ (-γ a)) K 0 C P.γ' := by
    filter_upwards [hΔ0] with n hn u hu η hη ω
    obtain ⟨-, -, hc⟩ := hch n ω
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc u hu η (hHc hη)
    simp only [du_sub_56b, duu_sub_56b, dn_sub_56b, dnn_sub_56b, dun_sub_56b]
    have hCC : P.C ≤ C := by simp only [C]; linarith
    have hw' : 0 ≤ (1 + ‖ω‖) ^ (-P.γ') := by positivity
    refine ⟨by rw [zero_mul, add_zero]; exact hlog _ hu η (hHc hη) ω, fun a => ?_, fun a b => ?_, ?_, ?_, fun a => ?_⟩
    · rw [c1 a, zero_mul, add_zero, abs_mul, abs_of_pos (hn a)]
      calc _ ≤ Δ n a * (P.C * (1 + ‖ω‖) ^ (-γ a)) := mul_le_mul_of_nonneg_left (hB.b1 _ hu η (hHc hη) a ω) (hn a).le
        _ = P.C * (Δ n a * (1 + ‖ω‖) ^ (-γ a)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCC (mul_nonneg (hn a).le (hw0 a ω).le)
    · rw [c2 a b]
      simp only [zero_mul, add_zero]
      rw [abs_mul, abs_mul, abs_of_pos (hn a), abs_of_pos (hn b)]
      calc _ ≤ Δ n a * (Δ n b * (P.C * ((1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-γ b)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB.b2 _ hu η (hHc hη) a b ω) (hn b).le) (hn a).le
        _ = P.C * ((Δ n a * (1 + ‖ω‖) ^ (-γ a)) * (Δ n b * (1 + ‖ω‖) ^ (-γ b))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCC (mul_nonneg (mul_nonneg (hn a).le (hw0 a ω).le)
            (mul_nonneg (hn b).le (hw0 b ω).le))
    · rw [c3]; exact (P.bη _ hu η (hHc hη) ω).trans (mul_le_mul_of_nonneg_right hCC hw')
    · rw [c4]; exact (P.bηη _ hu η (hHc hη) ω).trans (mul_le_mul_of_nonneg_right hCC hw')
    · rw [c5 a, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (hn a)]
      calc _ ≤ Δ n a * (P.C * ((1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-P.γ'))) :=
            mul_le_mul_of_nonneg_left (hB.b3 _ hu η (hHc hη) a ω) (hn a).le
        _ = P.C * (Δ n a * (1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-P.γ')) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCC (mul_nonneg (mul_nonneg (hn a).le (hw0 a ω).le) hw')
  -- (V3)
  obtain ⟨Cg, hCg0, hCg⟩ := mass_env_56b hD P
  obtain ⟨C2, hC2⟩ := hΔ2
  have hwm : ∀ a, Measurable fun ω : E => (1 + ‖ω‖) ^ (-γ a) := fun a => by fun_prop
  have hV2 : ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((Δ n a * (1 + ‖ω‖) ^ (-γ a)) ^ 2)
      ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n)) ≤ ENNReal.ofReal (Cg * C2) := by
    filter_upwards [hC2, eventually_ge_atTop 1] with n h1 h2 a
    simp only [mul_pow]
    rw [show (fun ω : E => ENNReal.ofReal (Δ n a ^ 2 * ((1 + ‖ω‖) ^ (-γ a)) ^ 2)) = fun ω =>
      ENNReal.ofReal (Δ n a ^ 2) * ENNReal.ofReal (((1 + ‖ω‖) ^ (-γ a)) ^ 2) from
      funext fun ω => ENNReal.ofReal_mul (sq_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hCg n h2 (t n) (ht n) (htD n) (γ a) (hB.γ_nonneg a)) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = Cg * (Δ n a ^ 2 * ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ a)) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1 a) hCg0
  have hV4 : ∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Δ n a * (1 + ‖ω‖) ^ (-γ a)) ^ 4)
      ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n))) atTop (𝓝 0) := fun a => by
    have h1 : Tendsto (fun n => ENNReal.ofReal (Δ n a ^ 2) * ENNReal.ofReal (Cg * C2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ENNReal.ofReal (Δ n a ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((hΔt a).pow 2); simpa using this
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hV2] with n hn
    refine le_trans ?_ (mul_le_mul_right (hn a) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (Δ n a * (1 + ‖ω‖) ^ (-γ a)) ^ 2 ≤ Δ n a ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hw0 a ω).le (hw1 a ω))
    calc _ = (Δ n a * (1 + ‖ω‖) ^ (-γ a)) ^ 2 * (Δ n a * (1 + ‖ω‖) ^ (-γ a)) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  set Cs := csOf_56b K C with hCs
  have hCs0 : 0 < Cs := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨c₁, C₁, C₄, C₅, hc₁, h⟩ := verify_core_56b (β₀ := P.β0) (Λ := fun n u η ω => P.ℓ (locK_56b P.θ0 (Δ n) u) η ω - P.ℓ P.θ0 P.η0 ω)
    (l0 := fun b ω => P.ℓ P.θ0 b ω - P.ℓ P.θ0 P.η0 ω) (𝒰 := 𝒰) (H' := P.H') (Hc := Hc) (K := K) (C := C) (γ' := P.γ')
    (γ'' := P.γ') (Δ := Δ) (m := fun _ a ω => (1 + ‖ω‖) ^ (-γ a)) (κ := fun _ => 0) (Cs := Cs)
    hD hfm hev P.β0_gt P.c0_pos P.lo P.hi ht htD (fun n => (hch n 0).1) P.H'_open hHc hballs
    (fun n u hu η hη => (P.cont _ hu η (hHc hη)).measurable.sub (P.cont _ P.θ0_mem _ P.η0_mem).measurable)
    (fun b hb => (P.cont _ P.θ0_mem b (hHc hb)).measurable.sub (P.cont _ P.θ0_mem _ P.η0_mem).measurable)
    (fun n ω => ((hch n ω).2.1).sub contDiffOn_const) hK0 (by simp only [C]; linarith) P.γ'_pos
    (fun b hb ω => hlog _ P.θ0_mem b (hHc hb) ω) hΔ0 hΔt (fun _ a ω => (hw0 a ω).le) (fun _ a => hwm a)
    (fun _ => le_rfl) tendsto_const_nhds ⟨0, Eventually.of_forall fun n => by rw [zero_mul]⟩
    (Eventually.of_forall fun n => by rw [sub_self]) hV ⟨_, hV2⟩ hV4
    (Or.inl ⟨fun _ => rfl, fun a ε hε => by
      filter_upwards [(hΔt a).eventually (Iic_mem_nhds hε), hΔ0] with n h1 h2 ω
      exact (mul_le_of_le_one_right (h2 a).le (hw1 a ω)).trans h1⟩) le_rfl
  refine ⟨Cs, c₁, C₁, C₄, C₅, hCs0, hc₁, pack_56b P hη0 hΓ hballs fun b hb => ?_⟩
  have h1 := h b hb
  simp only [Real.rpow_zero, mul_one] at h1
  exact h1

end MLEJets.Verify56b
