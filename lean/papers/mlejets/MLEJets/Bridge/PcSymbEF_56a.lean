import MLEJets.Bridge.PcSymbAB_56a

/-!
# `lem:pc-symb`(b): unknown smoothness

`f_ϑ = exp(L ϑ ·)`, `f = f_{ϑ₀}`; the raw point of the centred parameter `ϑ^c` is `x`, `F^c(ω;ϑ^c) = exp(L x ω)`, and
`∂_a` (`a = τ^c, θ_j, β`) is the derivative along `A_he_a = centLin h e_a` (`cent_add_smul`): `∂_{β}` at fixed `τ^c`.
`centEnv γ h a = M^h_a` (`1`, `m_{γ_j}`, `Λ̄_h`).

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {p d : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

/-- **The sets `N_h` of `lem:foldS`** (raw points): in `U`, `|β−β₀| ≤ ε_h`, `ε_h → 0`, `ε_hlog(1/h) ≤ C`, and
`|log{F^c(ω;ϑ^c)/F^c(ω;ϑ₀^c)}| ≤ C + Cε_hΛ_h(ω)`. -/
structure NhS_56a (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (Nh : ℝ → Set (Jet p)) (εh : ℝ → ℝ)
    (C : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  eps_nonneg : ∀ h, 0 < h → h ≤ 1 → 0 ≤ εh h
  eps_lim : Tendsto εh (𝓝[>] 0) (𝓝 0)
  eps_log : ∀ h, 0 < h → h ≤ 1 → εh h * Real.log (1 / h) ≤ C
  sub : ∀ h, 0 < h → h ≤ 1 → Nh h ⊆ U
  beta : ∀ h, 0 < h → h ≤ 1 → ∀ x ∈ Nh h, |x.2.2 - x₀.2.2| ≤ εh h
  ratio : ∀ h, 0 < h → h ≤ 1 → ∀ x ∈ Nh h, ∀ ω,
    |Real.log (Real.exp (L x ω) / Real.exp (L x₀ ω))| ≤ C + C * εh h * lamH h ω

/-- **Assumption F(iii) at the raw point `x`** with the constant `C`. -/
def GradF_56a (L : Jet p → (Fin d → ℝ) → ℝ) (γ : Fin p → ℝ) (C : ℝ) (x : Jet p) : Prop :=
  (ContDiff ℝ 1 (L x) ∧ (∀ j, ContDiff ℝ 1 (pd L x (eTh j))) ∧ ContDiff ℝ 1 (pd L x eBe)) ∧
  ∀ ω, gradNorm (L x) ω ≤ C * Partials19b.wEnv 1 ω ∧
    (∀ j, gradNorm (pd L x (eTh j)) ω ≤ C * (Partials19b.wEnv (γ j) ω * Partials19b.wEnv 1 ω)) ∧
    gradNorm (fun ω => pd L x eBe ω + Real.log (1 + nsq ω)) ω ≤ C * Partials19b.wEnv 1 ω

/-- F(iii) as operator-norm bounds, with a constant depending on `C` and `d` only. -/
theorem GradF_56a.fderiv_le {C : ℝ} {x : Jet p} (hG : GradF_56a L γ C x) (hγ : ∀ j, 0 ≤ γ j) (η : Fin d → ℝ) :
    ‖fderiv ℝ (L x) η‖ ≤ √d * (|C| + 8) * GaussianLean.wEnv 1 η ∧
    (∀ j, ‖fderiv ℝ (pd L x (eTh j)) η‖ ≤ √d * (|C| + 8) * (GaussianLean.wEnv (γ j) η * GaussianLean.wEnv 1 η)) ∧
    ‖fderiv ℝ (pd L x eBe) η‖ ≤ √d * (|C| + 8) * GaussianLean.wEnv 1 η := by
  obtain ⟨⟨hL, hT, hB⟩, hC⟩ := hG
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have hw1 := wEnvE_le_wEnv (d := d) zero_le_one η
  have hw1n := Partials19b.wEnv_nonneg 1 η
  have hW1 := GaussianLean.wEnv_nonneg 1 η
  have hA : |C| ≤ |C| + 8 := by linarith
  refine ⟨?_, fun j => ?_, ?_⟩
  · refine (norm_fderiv_le_sqrt_mul_gradNorm (hL.differentiable one_ne_zero η)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC η).1.trans ?_) hsd
    exact mul_le_mul ((le_abs_self C).trans hA) hw1 hw1n (by positivity)
  · refine (norm_fderiv_le_sqrt_mul_gradNorm ((hT j).differentiable one_ne_zero η)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (((hC η).2.1 j).trans ?_) hsd
    exact mul_le_mul ((le_abs_self C).trans hA) (mul_le_mul (wEnvE_le_wEnv (hγ j) η) hw1 hw1n
      (GaussianLean.wEnv_nonneg _ _)) (mul_nonneg (Partials19b.wEnv_nonneg _ _) hw1n) (by positivity)
  · set g := fun ω : Fin d → ℝ => Real.log (1 + nsq ω)
    have hbd : DifferentiableAt ℝ (pd L x eBe) η := hB.differentiable one_ne_zero η
    have hgd : DifferentiableAt ℝ g η := differentiable_log_one_add_nsq η
    have hsum : DifferentiableAt ℝ (fun ω => pd L x eBe ω + g ω) η := hbd.add hgd
    have e : fderiv ℝ (pd L x eBe) η = fderiv ℝ (fun ω => pd L x eBe ω + g ω) η - fderiv ℝ g η := by
      rw [show (fun ω => pd L x eBe ω + g ω) = pd L x eBe + g from rfl, fderiv_add hbd hgd]; abel
    rw [e]
    have h1 := norm_fderiv_le_sqrt_mul_gradNorm hsum
    have h2 := norm_fderiv_le_sqrt_mul_gradNorm hgd
    have h3 : gradNorm (fun ω => pd L x eBe ω + g ω) η ≤ |C| * Partials19b.wEnv 1 η :=
      (hC η).2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw1n)
    have h4 := gradNorm_log_one_add_nsq_le η
    calc _ ≤ ‖fderiv ℝ (fun ω => pd L x eBe ω + g ω) η‖ + ‖fderiv ℝ g η‖ := norm_sub_le _ _
      _ ≤ √d * (|C| * Partials19b.wEnv 1 η) + √d * (8 * Partials19b.wEnv 1 η) :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 hsd)) (h2.trans (mul_le_mul_of_nonneg_left h4 hsd))
      _ = √d * (|C| + 8) * Partials19b.wEnv 1 η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw1 (by positivity)

/-- The centred score `∂_a log F^c` is `C¹` in `ω`, with gradient `O(w_{γ_a}w_1)`. -/
theorem GradF_56a.centScore {C : ℝ} {x : Jet p} (hG : GradF_56a L γ C x) (hγ : ∀ j, 0 ≤ γ j)
    (hd : ∀ ω, DifferentiableAt ℝ (fun y => L y ω) x) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (h : ℝ)
    (a : Fin (p + 2)) (η : Fin d → ℝ) :
    ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun ω => pd L x (centLin h (EuclideanSpace.single a 1)) ω) D η ∧
      ‖D‖ ≤ √d * (|C| + 8) * (GaussianLean.wEnv (cgam γ a) η * GaussianLean.wEnv 1 η) := by
  obtain ⟨-, h2, h3⟩ := hG.fderiv_le hγ η
  obtain ⟨⟨-, hT, hB⟩, -⟩ := hG
  have hW1 := GaussianLean.wEnv_nonneg 1 η
  induction a using Fin.cases with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simp only [pd_centLin_tau (hd _) hLS]; exact hasFDerivAt_const _ _
    · rw [norm_zero]; exact mul_nonneg (by positivity) (mul_nonneg (GaussianLean.wEnv_nonneg _ _) hW1)
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      refine ⟨fderiv ℝ (pd L x eBe) η, ?_, ?_⟩
      · simp only [pd_centLin_beta (hd _) hLS]
        exact (hB.differentiable one_ne_zero η).hasFDerivAt.add_const _
      · rw [cgam_beta, wEnv_zero_56a, one_mul]; exact h3
    | cast j =>
      refine ⟨fderiv ℝ (pd L x (eTh j)) η, ?_, ?_⟩
      · simp only [pd_centLin_theta (hd _) hLS]
        exact ((hT j).differentiable one_ne_zero η).hasFDerivAt
      · rw [cgam_theta]; exact h2 j

/-- The base hypotheses on `N_h`. -/
theorem NhS_56a.near {Nh : ℝ → Set (Jet p)} {εh : ℝ → ℝ} {C c₁ C₁ : ℝ} (hN : NhS_56a L x₀ U Nh εh C)
    (hb : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * x₀.2.2)) ≤ Real.exp (L x₀ ω) ∧ Real.exp (L x₀ ω) ≤ C₁ * (1 + ‖ω‖) ^ (-(2 * x₀.2.2)))
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {x : Jet p} (hx : x ∈ Nh h) :
    NearBase_56a (fun ω => Real.exp (L x₀ ω)) (fun ω => Real.exp (L x ω)) c₁ C₁ (2 * x₀.2.2) C (C * C) h (C * εh h) :=
  ⟨hh, hh1, mul_nonneg hN.C_nonneg (hN.eps_nonneg h hh hh1),
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hN.eps_log h hh hh1) hN.C_nonneg,
    fun η => (hb η).1, fun η => (hb η).2, fun η => Real.exp_pos _, fun η => hN.ratio h hh hh1 x hx η⟩

/-- For small `h` the exponent `Cε_h` is below any `e₀ > 0`. -/
theorem NhS_56a.small {Nh : ℝ → Set (Jet p)} {εh : ℝ → ℝ} {C e₀ : ℝ} (hN : NhS_56a L x₀ U Nh εh C) (he : 0 < e₀) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → C * εh h ≤ e₀ := by
  have h1 : Tendsto (fun h => C * εh h) (𝓝[>] 0) (𝓝 0) := by simpa using hN.eps_lim.const_mul C
  have h2 := h1.eventually (eventually_le_nhds he)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨δ, hδ, h3⟩ := h2
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun h hh hle => h3 ?_ hh⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh]
  exact (hle.trans (min_le_left _ _)).trans_lt (by linarith)

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-symb`(b)**: `F^c_h/f_h ∈ [c,C]`, `|(∂_aF^c)_h| ≤ CM^h_af_h`, `|(∂_a∂_bF^c)_h| ≤ CM^h_aM^h_bf_h`, uniformly on `N_h`
for small `h`, `ω ∈ ℝ^d`; and, at the points where Assumption F(iii) holds with a constant `C_g`,
`|∇(∂_aF^c)_h| ≤ CM^h_am₁f_h`, `|∇F^c_h| ≤ Cm₁f_h`, uniformly. -/
theorem pc_symb_b_56a (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) {Nh : ℝ → Set (Jet p)} {εh : ℝ → ℝ} {C : ℝ}
    (hN : NhS_56a L x₀ U Nh εh C) (Cg : ℝ) :
    ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ x ∈ Nh h, ∀ ω : Fin d → ℝ,
      let fh := foldSum h (fun η => Real.exp (L x₀ η)) ω
      let F : Jet p → (Fin d → ℝ) → ℝ := fun y η => Real.exp (L y η)
      let e : Fin (p + 2) → Jet p := fun a => centLin h (EuclideanSpace.single a 1)
      (0 < fh ∧ C'⁻¹ ≤ foldSum h (F x) ω / fh ∧ foldSum h (F x) ω / fh ≤ C') ∧
      (∀ a, FoldLe_56a h (fun η => dirD_56a (fun y => F y η) x (e a)) ω (C' * centEnv γ h a ω * fh)) ∧
      (∀ a b, FoldLe_56a h (fun η => dirD2_56a (fun y => F y η) x (e a) (e b)) ω
        (C' * (centEnv γ h a ω * centEnv γ h b ω) * fh)) ∧
      (GradF_56a L γ Cg x →
        (∀ a, ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (foldSum h (fun η => dirD_56a (fun y => F y η) x (e a))) D ω ∧
          ‖D‖ ≤ C' * (centEnv γ h a ω * mEnv h 1 ω) * fh) ∧
        ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (foldSum h (F x)) D ω ∧ ‖D‖ ≤ C' * mEnv h 1 ω * fh) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb⟩ := assE_sup hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  obtain ⟨K, e₀, hK, he₀, hcore⟩ := fold_core_56a (d := d) (C₀ := C) (K := C * C) hc₁ hC₁.le hs
    (mul_nonneg hN.C_nonneg hN.C_nonneg)
  obtain ⟨h₀, hh₀, hh₀1, hsmall⟩ := hN.small he₀
  obtain ⟨A₁, hA₁, hp1⟩ := abs_pd_centLin_le hF hU hLS
  obtain ⟨A₂, hA₂, hp2⟩ := abs_pd2_centLin_le hF hU hLS
  have hγ := fun j => (hF.order j).1
  set A₃ := √(d : ℝ) * (|Cg| + 8)
  have hA₃ : 0 ≤ A₃ := by positivity
  set A := A₁ + (A₂ + A₁ * A₁) + (A₁ * A₃ + A₃) + 1
  have hA : 0 ≤ A := by positivity
  have hA1 : 1 ≤ A := by simp only [A]; nlinarith [mul_nonneg hA₁ hA₁, mul_nonneg hA₁ hA₃]
  refine ⟨K * A, h₀, by positivity, hh₀, hh₀1, fun h hh hle x hx ω => ?_⟩
  have hh1 := hle.trans hh₀1
  have hxU := hN.sub h hh hh1 hx
  have hdiff : ∀ η, DifferentiableAt ℝ (fun y => L y η) x := fun η =>
    ((hF.smooth η).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
  obtain ⟨⟨r0, r1, r2⟩, hv, hg⟩ := hcore _ _ h _ (hN.near hb hh hh1 hx) (hsmall h hh hle) ω
  intro fh F e
  have hW := fun (t : ℝ) (η : Fin d → ℝ) => GaussianLean.wEnv_nonneg t η
  have hΛ := fun (η : Fin d → ℝ) => one_le_lamH h η
  have hg0 := fun a => cgam_nonneg hγ a
  -- pointwise bounds
  have e1 : ∀ a, (fun η => dirD_56a (fun y => F y η) x (e a)) = fun η => Real.exp (L x η) * pd L x (e a) η := fun a =>
    funext fun η => dirD_exp_56a (hdiff η) (e a)
  have hb1 : ∀ a η, |Real.exp (L x η) * pd L x (e a) η| ≤
      A * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a * Real.exp (L x η) := fun a η => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ((hp1 h hh x hxU a η).trans ?_) (Real.exp_pos _).le
    have : 0 ≤ lamH h η ^ ck a := pow_nonneg (by linarith [hΛ η]) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hW _ _)) this
    simp only [A]; nlinarith [mul_nonneg hA₁ hA₁, mul_nonneg hA₁ hA₃]
  refine ⟨⟨r0, ?_, ?_⟩, fun a => ?_, fun a b => ?_, fun hG => ⟨fun a => ?_, ?_⟩⟩
  · exact (inv_anti₀ hK (le_mul_of_one_le_right hK.le hA1)).trans r1
  · exact r2.trans (le_mul_of_one_le_right hK.le hA1)
  · rw [e1, centEnv_eq]
    exact (hv ℝ (fun η => Real.exp (L x η) * pd L x (e a) η) (ck a) (cgam γ a) A ((ck_le_one a).trans (by norm_num)) (hg0 a) hA (hb1 a))
  · have h1 := (hv ℝ (fun η => dirD2_56a (fun y => F y η) x (e a) (e b)) (ck a + ck b) (cgam γ a + cgam γ b) A
      (by have := ck_le_one a; have := ck_le_one b; omega) (add_nonneg (hg0 a) (hg0 b)) hA (fun η => by
        rw [dirD2_exp_56a hU (hF.smooth η) hxU, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have b1 := hp1 h hh x hxU a η
        have b2 := hp1 h hh x hxU b η
        have b3 := hp2 h x hxU b a η
        have hl1 : 1 ≤ lamH h η ^ (ck a + ck b) := one_le_pow₀ (hΛ η)
        have hw := mul_nonneg (hW (cgam γ a) η) (hW (cgam γ b) η)
        rw [GaussianLean.wEnv_add]
        rw [add_comm (cgam γ b), GaussianLean.wEnv_add] at b3
        have b4 : |dirD_56a (fun y => L y η) x (e a) * dirD_56a (fun y => L y η) x (e b)| ≤
            A₁ * A₁ * (GaussianLean.wEnv (cgam γ a) η * GaussianLean.wEnv (cgam γ b) η) * lamH h η ^ (ck a + ck b) := by
          rw [abs_mul]
          refine (mul_le_mul b1 b2 (abs_nonneg _) ((abs_nonneg _).trans b1)).trans (le_of_eq ?_)
          rw [pow_add]; ring
        have b5 : A₂ * (GaussianLean.wEnv (cgam γ a) η * GaussianLean.wEnv (cgam γ b) η) ≤
            A₂ * (GaussianLean.wEnv (cgam γ a) η * GaussianLean.wEnv (cgam γ b) η) * lamH h η ^ (ck a + ck b) :=
          le_mul_of_one_le_right (mul_nonneg hA₂ hw) hl1
        refine (abs_add_le _ _).trans ((add_le_add (b3.trans b5) b4).trans ?_)
        rw [← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hw) (by linarith)
        simp only [A]; nlinarith [mul_nonneg hA₁ hA₃]))
    rw [centEnv_eq, centEnv_eq]
    refine FoldLe_56a.mono h1 (le_of_eq ?_)
    rw [GaussianLean.mEnv_add, pow_add]
    simp only [fh]; ring
  · -- gradient of `∂_aF`
    have hLd : ∀ η, HasFDerivAt (L x) (fderiv ℝ (L x) η) η := fun η => (hG.1.1.differentiable one_ne_zero η).hasFDerivAt
    choose D hD hDb using fun η => hG.centScore hγ hdiff hLS h a η
    obtain ⟨D', hD', hDb'⟩ := hg (fun η => Real.exp (L x η) * pd L x (e a) η)
      (fun η => Real.exp (L x η) • D η + pd L x (e a) η • Real.exp (L x η) • fderiv ℝ (L x) η) (ck a) (cgam γ a) A
      ((ck_le_one a).trans (by norm_num)) (hg0 a) hA (fun η => (hLd η).exp.mul (hD η)) (hb1 a) (fun η => by
        have hE0 := Real.exp_pos (L x η)
        have b1 := hp1 h hh x hxU a η
        have b2 := (hG.fderiv_le hγ η).1
        have hl1 : 1 ≤ lamH h η ^ ck a := one_le_pow₀ (hΛ η)
        have hw := mul_nonneg (hW (cgam γ a) η) (hW 1 η)
        have n1 : ‖Real.exp (L x η) • D η‖ ≤ A₃ * (GaussianLean.wEnv (cgam γ a) η * GaussianLean.wEnv 1 η) *
            lamH h η ^ ck a * Real.exp (L x η) := by
          rw [norm_smul, Real.norm_of_nonneg hE0.le, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hDb η).trans (le_mul_of_one_le_right (mul_nonneg hA₃ hw) hl1)) hE0.le
        have n2 : ‖pd L x (e a) η • Real.exp (L x η) • fderiv ℝ (L x) η‖ ≤ A₁ * A₃ *
            (GaussianLean.wEnv (cgam γ a) η * GaussianLean.wEnv 1 η) * lamH h η ^ ck a * Real.exp (L x η) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hE0.le, Real.norm_eq_abs]
          refine (mul_le_mul b1 (mul_le_mul_of_nonneg_left b2 hE0.le) (by positivity) ((abs_nonneg _).trans b1)).trans
            (le_of_eq ?_)
          ring
        refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans ?_)
        rw [← add_mul, ← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hw)
          (by linarith)) hE0.le
        simp only [A]; nlinarith [mul_nonneg hA₁ hA₁])
    rw [e1, centEnv_eq]
    exact ⟨D', hD', hDb'⟩
  · obtain ⟨D', hD', hDb'⟩ := hg (fun η => Real.exp (L x η)) (fun η => Real.exp (L x η) • fderiv ℝ (L x) η) 0 0 A
      (by norm_num) le_rfl hA (fun η => (hG.1.1.differentiable one_ne_zero η).hasFDerivAt.exp) (fun η => by
        rw [pow_zero, mul_one, wEnv_zero_56a, mul_one, abs_of_pos (Real.exp_pos _)]
        exact le_mul_of_one_le_left (Real.exp_pos _).le hA1) (fun η => by
        rw [pow_zero, mul_one, wEnv_zero_56a, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        refine mul_le_mul_of_nonneg_right ((hG.fderiv_le hγ η).1.trans ?_) (Real.exp_pos _).le
        refine mul_le_mul_of_nonneg_right ?_ (hW _ _)
        simp only [A]; nlinarith [mul_nonneg hA₁ hA₁, mul_nonneg hA₁ hA₃])
    refine ⟨D', hD', hDb'.trans (le_of_eq ?_)⟩
    rw [pow_zero, mul_one, mEnv_zero_56a, one_mul]

end MLEJets.Bridge
