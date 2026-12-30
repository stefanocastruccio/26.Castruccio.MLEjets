import MLEJets.Bridge.NuisClauses_58a
import MLEJets.Bridge.NuisWeight_58g

/-!
# `lem:pc-nuis`, clause (ii): (B) at every base point `(ϑ₀,η₁)`, `η₁ ∈ H`, with one constant (58a)
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Partials19b

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
/-- `u ↦ f_{u,η,h}(ω)` is `C²` for `η ∈ H` (no bound on `∂²_ηlog f` needed). -/
theorem NuisStage_58a.second_u {ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : Set (Fin q → ℝ)} {H H' : Set (P3Vec r)}
    {η₀ : P3Vec r} {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : Fin q → ℝ} {A h : ℝ} (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h)
    {u₀ : Fin q → ℝ} (hu₀ : u₀ ∈ S) {e₀ : P3Vec r} (heH : e₀ ∈ H) (hdec : Dec_58a (fun ξ => Real.exp (ℓ u₀ e₀ ξ))) (ω : Fin d → ℝ) :
    ContDiffAt ℝ 2 (fun t => foldSum h (fun ξ => Real.exp (ℓ t e₀ ξ)) ω) u₀ := by
  have he₀ := T.H_sub heH
  obtain ⟨C, b, hb, hC⟩ := hdec
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 T.S_open u₀ hu₀
  have hA := T.A_nonneg
  have hsd : 0 ≤ ∑ a, δ a := Finset.sum_nonneg fun a _ => T.δ_nonneg a
  set B1 := A * (1 + ‖e₀ - η₀‖) * (∑ a, δ a) + A
  set B2 := A * ((∑ a, δ a) * ∑ a, δ a)
  have hB1 : 0 ≤ B1 := by positivity
  have hB2 : 0 ≤ B2 := by positivity
  have hΛ := fun ξ : Fin d → ℝ => one_le_lamH h ξ
  have hinl : ∀ t : Fin q → ℝ, HasFDerivAt (fun t : Fin q → ℝ => ((t, e₀) : (Fin q → ℝ) × P3Vec r)) (ContinuousLinearMap.inl ℝ _ _) t :=
    fun t => (hasFDerivAt_id t).prodMk (hasFDerivAt_const e₀ t)
  have hcd : ∀ ξ, ContDiffOn ℝ 2 (fun t => ℓ t e₀ ξ) S := fun ξ =>
    (T.c2 ξ).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t ht => ⟨ht, he₀⟩
  have hd1 : ∀ t ∈ S, ∀ ξ, HasFDerivAt (fun t => ℓ t e₀ ξ) (resJ_58a (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r)) (fderiv ℝ (lz_58a ℓ ξ) (t, e₀))) t :=
    fun t ht ξ => HasFDerivAt.comp (g := lz_58a ℓ ξ) t (T.diff ht he₀ ξ).hasFDerivAt (hinl t)
  have hd2 : ∀ t ∈ S, ∀ ξ, HasFDerivAt (fderiv ℝ (fun t => ℓ t e₀ ξ)) ((resJ_58a (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r))).comp
      ((fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (t, e₀)).comp (ContinuousLinearMap.inl ℝ _ _))) t := fun t ht ξ => by
    have h1 := (resJ_58a (ContinuousLinearMap.inl ℝ (Fin q → ℝ) (P3Vec r))).hasFDerivAt.comp t
      (HasFDerivAt.comp (g := fderiv ℝ (lz_58a ℓ ξ)) t (T.diff2 ht he₀ ξ).hasFDerivAt (hinl t))
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (T.S_open.mem_nhds ht) fun t' ht' => (hd1 t' ht' ξ).fderiv)
  have hs := convex_ball u₀ ρ
  have hz₀ := Metric.mem_ball_self (x := u₀) hρ
  have n1 : ∀ t ∈ Metric.ball u₀ ρ, ∀ ξ, ‖fderiv ℝ (fun t => ℓ t e₀ ξ) t‖ ≤ (B1 + B2) * lamH h ξ := fun t ht ξ => by
    rw [(hd1 t (hsub ht) ξ).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (by linarith [hΛ ξ])) fun w => ?_
    refine ((fderiv ℝ (lz_58a ℓ ξ) (t, e₀)).le_opNorm (w, 0)).trans (mul_le_mul ?_ (inl_norm_58a w) (norm_nonneg _)
      (mul_nonneg (by positivity) (by linarith [hΛ ξ])))
    exact (T.norm1 (hsub ht) he₀ (norm_nonneg _) le_rfl ξ).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hΛ ξ]))
  have n2 : ∀ t ∈ Metric.ball u₀ ρ, ∀ ξ, ‖fderiv ℝ (fderiv ℝ fun t => ℓ t e₀ ξ) t‖ ≤ (B1 + B2) * lamH h ξ ^ 2 := fun t ht ξ => by
    rw [(hd2 t (hsub ht) ξ).fderiv]
    have hl := hΛ ξ
    refine (clm_norm_le_sum_58a _).trans ((Finset.sum_le_sum fun b _ => clm_norm_le_sum_58a _).trans ?_)
    calc _ ≤ ∑ b, ∑ a, A * ((δ a * lamH h ξ) * (δ b * lamH h ξ)) := Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => by
          refine (T.b4 t (hsub ht) e₀ heH ξ a b).trans (mul_le_mul_of_nonneg_left ?_ hA)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (T.P_le ξ a) (T.δ_nonneg a)) (mul_le_mul_of_nonneg_left (T.P_le ξ b) (T.δ_nonneg b))
            (mul_nonneg (T.δ_nonneg b) (T.P_nonneg ξ b)) (mul_nonneg (T.δ_nonneg a) (by linarith))
      _ = B2 * lamH h ξ ^ 2 := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]; simp only [B2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨ρ₁, hρ₁, hF1⟩ := fold_exp_first_58a hs (ℓ := fun t ξ => ℓ t e₀ ξ) (A := B1 + B2) T.h_pos T.h_le (by positivity) hb hz₀ hC
    (fun t ht ξ => (hd1 t (hsub ht) ξ).differentiableAt) n1 ω
  obtain ⟨ρ₂, hρ₂, hF2, hc⟩ := fold_exp_fields_58a hs T.S_open hsub (ℓ := fun t ξ => ℓ t e₀ ξ) (A := B1 + B2) hcd T.h_pos T.h_le
    (by positivity) hb hz₀ hC n1 n2 ω
  set s' := Metric.ball u₀ (min ρ (min ρ₁ ρ₂))
  have s1 : s' ⊆ Metric.ball u₀ ρ ∩ Metric.ball u₀ ρ₁ := fun t ht => ⟨Metric.ball_subset_ball (min_le_left _ _) ht,
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht⟩
  have s2 : s' ⊆ Metric.ball u₀ ρ ∩ Metric.ball u₀ ρ₂ := fun t ht => ⟨Metric.ball_subset_ball (min_le_left _ _) ht,
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht⟩
  have hpos : 0 < min ρ (min ρ₁ ρ₂) := lt_min hρ (lt_min hρ₁ hρ₂)
  exact (contDiffWithinAt_two_58a (Metric.mem_ball_self hpos) (fun t ht => (hF1 t (s1 ht)).2.mono s1) (fun t ht => (hF2 t (s2 ht)).mono s2)
    (hc.mono s2)).contDiffAt (Metric.ball_mem_nhds _ hpos)

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
  {ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : ℕ → Set (Fin q → ℝ)} {H H' : Set (P3Vec r)} {η₀ : P3Vec r}
  {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : ℕ → Fin q → ℝ} {A : ℝ} {φ₀ : P3Vec r → (Fin d → ℝ) → ℝ} {c C s : ℝ}

/-- **(B) at the base point `(ϑ₀,η₁)`**, for the representation `R` there: (F2), (F3), (F4) without the eigenvalue condition, and
(E), with `H = {η₁}` and `𝒰ₙ = {|u| ≤ t}`; `C₂` bounds `∫M_a²dμ`; the first `n` in each clause is `n₀`. -/
structure BaseB_58a (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) (C₁ C₂ : ℝ) : Prop where
  /-- (F2): `sup{σ(∂_{u_a}R) : |u| ≤ t} → 0`, `σ(G) = ‖GΠ‖`, uniformly in `η₁ ∈ H` -/
  F2 : ∀ t ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ u : Fin q → ℝ, ‖u‖ ≤ t → ∀ a,
    SigLe_58a ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).ν n) ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).φ n)
      ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).dr n a u η₁) ε
  /-- (F3) -/
  F3 : ∀ η₁, ∀ hη₁ : η₁ ∈ H, (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).HF3
  F4_nonneg : ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ n a x, 0 ≤ (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).M n a x
  F4_int : ∀ n, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ a (j : ℕ), Integrable (fun x => (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).M n a x ^ j *
    chrW ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).φ n) x) ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).ν n)
  /-- (F4): `∫M_a²dμ ≤ C₂` -/
  F4_two : ∀ n, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ a, ∫ x, (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).M n a x ^ 2 *
    chrW ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).φ n) x ∂(T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).ν n ≤ C₂
  /-- (F4): `∫M_a⁴dμ → 0`, uniformly in `η₁` -/
  F4_four : ∀ ε > 0, ∀ᶠ n in atTop, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ a, ∫ x, (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).M n a x ^ 4 *
    chrW ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).φ n) x ∂(T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).ν n ≤ ε
  /-- (F4): `sup M_a → 0` (over all `ω`, so over `|ω| ≤ A`) -/
  F4_sup : ∀ ε > 0, ∀ᶠ n in atTop, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ a x, (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).M n a x ≤ ε
  /-- (E): derivatives and envelopes -/
  E1 : ∀ t : ℝ, ∀ᶠ n in atTop, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ u : Fin q → ℝ, ‖u‖ ≤ t → (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).Ept n u η₁
  /-- (E): `C²` in `u` -/
  E2 : ∀ t : ℝ, ∀ᶠ n in atTop, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ u : Fin q → ℝ, ‖u‖ ≤ t → ∀ x,
    ContDiffAt ℝ 2 (fun v => (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).r n v η₁ x) u

/-- `f_{ϑ(u),η}` decays at the points of `𝒰ₙ`, for large `n`. -/
theorem NuisSeq_58a.dec (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) {C₀ κ : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hU : NearSets_58a h ℓ S η₀ φ₀ c C s C₀ κ 𝒰) :
    ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ S n ∧ ∀ e ∈ H', Dec_58a (fun ξ => Real.exp (ℓ n u e ξ)) := by
  obtain ⟨ε, hε, hev⟩ := hU
  have hs := T.s_gt
  filter_upwards [hev, hε.eventually (gt_mem_nhds (show 0 < (s - d) / 2 by linarith))] with n hn hεn u hu
  obtain ⟨huS, hN⟩ := hn u hu
  have hφ : ∀ ξ, 0 < φ₀ η₀ ξ := fun ξ => by rw [← T.base n η₀ (T.stage n).η0_mem' ξ]; exact Real.exp_pos _
  exact ⟨huS, fun e he => dec_of_near_58a T.c_pos T.C_nonneg ((T.stage n).nearBase huS he le_rfl hφ hN) hεn.le hs⟩

theorem NuisSeq_58a.clause_ii (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) {C₀ κ D₀ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hD₀ : 0 ≤ D₀) (hHD : ∀ e ∈ H, ‖e - η₀‖ ≤ D₀)
    (hball : ∀ t : ℝ, NearSets_58a h ℓ S η₀ φ₀ c C s C₀ κ (fun _ => Metric.closedBall 0 t)) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => envM_58a (h n) g k a) (fun n => δ n a) Aex)
    {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) (hgrid : ∀ n j, h n • (zE (m n j) : E) ∈ D) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ C₁, Cb ≤ C₁ → ∃ C₂, BaseB_58a T C₁ C₂ := by
  obtain ⟨Cb, hCb, hP⟩ := T.clause_ii_pt hC₀ hκ hD₀ hHD hball hES
  refine ⟨Cb, hCb, fun C₁ hC₁ => ?_⟩
  have hC₁0 : 0 < C₁ := by linarith
  obtain ⟨h2, h1⟩ := hP C₁ hC₁
  have hHH' := (T.stage 0).H_sub
  obtain ⟨⟨C₂, -, i2⟩, i4, ii⟩ := T.env_int_58g hD hD0 hgrid D₀ C₁ hES
  refine ⟨C₂, h2, fun η₁ hη₁ => L2Rep.hF3 _, fun η₁ hη₁ n a x => ?_, fun n η₁ hη₁ a j => ii n η₁ _ a j,
    fun n η₁ hη₁ a => i2 n η₁ _ (hHD _ hη₁) a, fun ε hε => (i4 ε hε).mono fun n hn η₁ hη₁ a => hn η₁ _ (hHD _ hη₁) a, fun ε hε => ?_, h1, fun t => ?_⟩
  · exact mul_nonneg hC₁0.le (mul_nonneg ((T.stage n).δ_nonneg a) (envM_nonneg_58a _ _ _ _ _))
  · filter_upwards [T.env_small hES (div_pos hε hC₁0)] with n hn η₁ hη₁ a x
    calc C₁ * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1)) ≤ C₁ * (ε / C₁) := mul_le_mul_of_nonneg_left (hn a _) hC₁0.le
      _ = ε := by field_simp
  · filter_upwards [T.dec (hball t)] with n hn η₁ hη₁ u hu x
    obtain ⟨huS, hd⟩ := hn u (by simpa using hu)
    exact (((T.stage n).second_u huS hη₁ (hd η₁ (hHH' hη₁)) (WithLp.ofLp x.1)).div_const _).sub contDiffAt_const

end MLEJets.Bridge
