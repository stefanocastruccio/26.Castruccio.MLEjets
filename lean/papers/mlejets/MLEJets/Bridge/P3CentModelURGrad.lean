import MLEJets.Bridge.P3CentModelUKLower
import MLEJets.Bridge.GridCentRGrad

/-!
# The `ω`-gradient input of `lem:pc-K` (`P3RGradNear`) for the unclipped centred grid

Paper: `supp/part3.tex`, `lem:pc-K`, `ass:K`(i).

* `centRatio_gradU`: `centRatio_grad` with the segment hypothesis `A_h(ϑᶜ₀ + [0,1]w) ⊆ U`, `|δ_t| < ε₀/2`,
  `|δ_t|log(1/h) ≤ 1` (instead of `⊆ cmTheta`), and the log-ratio bound `abs_log_centRatio_le_U` (uniform `ass:K`(i),
  no distance bound);
* `centRGradNearU`: `P3RGradNear` for `cgMU` on `P3near(1, centU Θ)`, `Θ ⊆ U`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d : ℕ}

section coreU

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

/-- **The `ω`-gradient of the folded centred ratio** `r = f_{y,h}/f_{ϑ₀,h} - 1`, `y = A_h(ϑᶜ₀ + w)`, when the segment
`ϑᶜ₀ + [0,1]w` stays in `Θ'` with `|β-β₀|log(1/h) ≤ 1`: `‖∇_ωr‖ ≤ K(∑_a|w_a|M^h_a)m₁`. -/
theorem centRatio_gradU (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ w : P3Vec (p + 2),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, cent x₀.2.2 h (ofJet x₀ + t • w) ∈ U ∧
        |(jetOf (ofJet x₀ + t • w)).2.2 - x₀.2.2| < cmEps d x₀ / 2 ∧
        |(jetOf (ofJet x₀ + t • w)).2.2 - x₀.2.2| * Real.log (1 / h) ≤ 1) → ∀ ω : Fin d → ℝ,
      ∃ S : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun ω => foldSum h (fun ξ => Real.exp (L (cent x₀.2.2 h (ofJet x₀ + w)) ξ)) ω /
          foldSum h (fun ξ => Real.exp (L x₀ ξ)) ω - 1) S ω ∧
        ‖S‖ ≤ K * ((∑ a, |w a| * centEnv γ h a ω) * mEnv h 1 ω) := by
  obtain ⟨c0, C0, hc0, hC0, hb0⟩ := assE_sup hE
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U (d := d) 1 hK hx₀
  obtain ⟨A, hA, hpd⟩ := abs_pd_centLin_le hF hU hLS
  obtain ⟨CA, hCA, hLsub⟩ := fderiv_L_sub_le hK hF.order hF.smooth hU hUc hLS
  obtain ⟨A1, hA1, hgr⟩ := assF_grad_fderiv hF
  obtain ⟨s, hs, Cf, hCf, hfold⟩ := hasFDerivAt_fold_expL hK
  have hdec := hE.decay
  have hd0 := Nat.cast_nonneg (α := ℝ) d
  set ε := (2 * x₀.2.2 - d) / 8 with hεdef
  have hε : 0 < ε := by simp only [ε]; linarith
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have hX : 0 ≤ 1 + Real.log (1 + 2 * π) + 1 / ε := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 2 * π by linarith [pi_pos]); have : 0 ≤ 1 / ε := by positivity
    linarith
  set Kf : ℕ → ℝ := fun k => foldGenConst c0 C0 (2 * x₀.2.2) (k * ε + cmEps d x₀)
    ((1 + Real.log (1 + 2 * π) + 1 / ε) ^ k * Real.exp (cmEps d x₀ * (1 + Real.log (1 + 2 * π)) + 2)) d
    with hKf
  have hKf0 : ∀ k, 0 ≤ Kf k := fun k =>
    foldGenConst_nonneg hc0 hC0.le (mul_nonneg (pow_nonneg hX k) (Real.exp_pos _).le)
  set KF := Kf 0 + Kf 1 with hKFdef
  have hKF0 : 0 ≤ KF := add_nonneg (hKf0 0) (hKf0 1)
  have hKF : ∀ k, k ≤ 1 → Kf k ≤ KF := fun k hk => by
    interval_cases k
    · exact le_add_of_nonneg_right (hKf0 1)
    · exact le_add_of_nonneg_left (hKf0 0)
  have heC := (Real.exp_pos C₀).le
  refine ⟨KF * Real.exp C₀ * (CA + 2 * (A * A1)), by positivity, fun h hh hh1 w hw ω => ?_⟩
  -- notation
  set f0 : (Fin d → ℝ) → ℝ := fun ξ => Real.exp (L x₀ ξ) with hf0
  set y := cent x₀.2.2 h (ofJet x₀ + w) with hy
  set fy : (Fin d → ℝ) → ℝ := fun ξ => Real.exp (L y ξ) with hfy
  have hw1 : cent x₀.2.2 h (ofJet x₀ + w) ∈ U ∧ |(jetOf (ofJet x₀ + w)).2.2 - x₀.2.2| < cmEps d x₀ / 2 ∧
      |(jetOf (ofJet x₀ + w)).2.2 - x₀.2.2| * Real.log (1 / h) ≤ 1 := by
    have := hw 1 ⟨zero_le_one, le_rfl⟩; rwa [one_smul] at this
  have hyU : y ∈ U := hw1.1
  set δ := (jetOf (ofJet x₀ + w)).2.2 - x₀.2.2 with hδ
  have hδε : |δ| < cmEps d x₀ / 2 := hw1.2.1
  have hlogh : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  set e := 2 * |δ| with he
  have he0 : 0 ≤ e := by positivity
  have hee : e ≤ cmEps d x₀ := by linarith
  have heK : e * Real.log (1 / h) ≤ 2 := by rw [he, mul_assoc]; linarith [hw1.2.2]
  -- the densities along the segment
  have hxt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η, Real.exp (L (cent x₀.2.2 h (ofJet x₀ + t • w)) η) ≤
      Real.exp C₀ * Real.exp (e * lamH h η) * f0 η := by
    intro t ht η
    obtain ⟨hm, hcl, hL⟩ := hw t ht
    have h1 := hC₀ h hh hh1 _ hm (by linarith) hL η
    have hδt : |(jetOf (ofJet x₀ + t • w)).2.2 - x₀.2.2| ≤ |δ| := by
      have e1 : (jetOf (ofJet x₀ + t • w)).2.2 - x₀.2.2 = t * δ := by
        have h2 := jetOf_add_smul (ofJet x₀) w 1
        rw [one_smul] at h2
        rw [hδ, h2, jetOf_add_smul, jetOf_ofJet]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      rw [e1, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have h3 := (le_abs_self _).trans h1
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h3
    have hl := one_le_lamH h η
    have h4 : L (cent x₀.2.2 h (ofJet x₀ + t • w)) η ≤ C₀ + e * lamH h η + L x₀ η := by
      have : 2 * |(jetOf (ofJet x₀ + t • w)).2.2 - x₀.2.2| * lamH h η ≤ e * lamH h η :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    calc _ ≤ Real.exp (C₀ + e * lamH h η + L x₀ η) := Real.exp_le_exp.2 h4
      _ = _ := by rw [Real.exp_add, Real.exp_add]
  have hfy_le : ∀ η, fy η ≤ Real.exp C₀ * Real.exp (e * lamH h η) * f0 η := fun η => by
    have := hxt 1 ⟨zero_le_one, le_rfl⟩ η; rwa [one_smul] at this
  -- the pointwise difference `|f_y - f_0|`
  have hP2 : ∀ η, |fy η - f0 η| ≤ ∑ a, |w a| * (A * Real.exp C₀ * (GaussianLean.wEnv (cgam γ a) η *
      lamH h η ^ ck a * Real.exp (e * lamH h η) * f0 η)) := by
    intro η
    set φ : ℝ → ℝ := fun t => Real.exp (L (cent x₀.2.2 h (ofJet x₀ + t • w)) η) with hφ
    set D : ℝ → ℝ := fun t => ∑ a, Real.exp (L (cent x₀.2.2 h (ofJet x₀ + t • w)) η) *
      pd L (cent x₀.2.2 h (ofJet x₀ + t • w)) (centLin h (EuclideanSpace.single a 1)) η * w a
    have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (D t) (Set.Icc 0 1) t := by
      intro t ht
      have hc := hasFDerivAt_centF hF.smooth hU x₀.2.2 h (v := ofJet x₀ + t • w) (hw t ht).1 η
      have hl : HasDerivAt (fun s : ℝ => WithLp.ofLp (ofJet x₀ + s • w)) (WithLp.ofLp w) t := by
        have := ((hasDerivAt_id t).smul_const (WithLp.ofLp w)).const_add (WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)))
        simpa using this
      have h2 := hc.comp_hasDerivAt t hl
      refine h2.hasDerivWithinAt.congr_deriv ?_
      simp [D]
    have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖D t‖ ≤ ∑ a, |w a| * (A * Real.exp C₀ *
        (GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a * Real.exp (e * lamH h η) * f0 η)) := by
      intro t ht
      have ht' := Set.Ico_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      have hx := hxt t ht' η
      have hp := hpd h hh _ (hw t ht').1 a η
      have hM : 0 ≤ GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a :=
        mul_nonneg (GaussianLean.wEnv_nonneg _ _) (pow_nonneg (zero_le_one.trans (one_le_lamH h η)) _)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm _ |w a|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc _ ≤ (Real.exp C₀ * Real.exp (e * lamH h η) * f0 η) *
            (A * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a) :=
            mul_le_mul hx hp (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbd
    have e1 : φ 1 - φ 0 = fy η - f0 η := by
      simp only [hφ, one_smul, zero_smul, add_zero, cent_ofJet, fy, f0, y]
    rwa [e1, Real.norm_eq_abs] at key
  -- folding the envelopes (`foldS`)
  have hlo : ∀ η, c0 * (1 + ‖η‖) ^ (-(2 * x₀.2.2)) ≤ f0 η := fun η => (hb0 η).1
  have hhi : ∀ η, f0 η ≤ C0 * (1 + ‖η‖) ^ (-(2 * x₀.2.2)) := fun η => (hb0 η).2
  have hFS : ∀ k : ℕ, k ≤ 1 → ∀ γ' : ℝ, 0 ≤ γ' →
      Summable (fun q : Fin d → ℤ => GaussianLean.wEnv γ' (ω + (2 * π / h) • intVec q) *
        lamH h (ω + (2 * π / h) • intVec q) ^ k * Real.exp (e * lamH h (ω + (2 * π / h) • intVec q)) *
        f0 (ω + (2 * π / h) • intVec q)) ∧
      ∑' q : Fin d → ℤ, GaussianLean.wEnv γ' (ω + (2 * π / h) • intVec q) *
        lamH h (ω + (2 * π / h) • intVec q) ^ k * Real.exp (e * lamH h (ω + (2 * π / h) • intVec q)) *
        f0 (ω + (2 * π / h) • intVec q) ≤
        KF * (mEnv h γ' ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h f0 ω := by
    intro k hk γ' hγ'
    have has : (d : ℝ) < 2 * x₀.2.2 - (k * ε + cmEps d x₀) := by
      have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      have : (k : ℝ) * ε ≤ ε := by nlinarith
      simp only [ε, cmEps] at *; linarith
    have hpos : ∀ η, 0 ≤ GaussianLean.wEnv γ' η * lamH h η ^ k * Real.exp (e * lamH h η) * f0 η := fun η =>
      mul_nonneg (mul_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _)
        (pow_nonneg (zero_le_one.trans (one_le_lamH h η)) _)) (Real.exp_pos _).le) (Real.exp_pos _).le
    obtain ⟨hsum, hb⟩ := foldS (g := fun η => GaussianLean.wEnv γ' η * lamH h η ^ k * Real.exp (e * lamH h η) * f0 η)
      (f := f0) (A := 1) (K := 2) (e₀ := cmEps d x₀) (ε := ε) k hc0 hlo hhi hγ' he0 hee hε (by norm_num)
      zero_le_one has hh hh1 heK (fun η => by rw [Real.norm_eq_abs, abs_of_nonneg (hpos η)]; ring_nf; rfl) ω
    have hsum' := hsum.of_norm
    refine ⟨hsum', ?_⟩
    have hnn : 0 ≤ ∑' q : Fin d → ℤ, GaussianLean.wEnv γ' (ω + (2 * π / h) • intVec q) *
        lamH h (ω + (2 * π / h) • intVec q) ^ k * Real.exp (e * lamH h (ω + (2 * π / h) • intVec q)) *
        f0 (ω + (2 * π / h) • intVec q) := tsum_nonneg fun q => hpos _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hb
    refine hb.trans ?_
    have hm := mEnv_nonneg h γ' ω
    have hL := pow_nonneg (zero_le_one.trans (one_le_LambdaBar h (dualLattice h) ω)) k
    have hF := (foldSum_pos hc0 hlo hhi (by linarith) hh ω).le
    have := hKF k hk
    calc _ = Kf k * (mEnv h γ' ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h f0 ω := by
          simp only [Kf]; ring
      _ ≤ _ := by gcongr
  -- derivatives of the folded densities
  obtain ⟨-, hy2, hyD⟩ := hfold y hyU
  obtain ⟨-, h02, h0D⟩ := hfold x₀ hx₀
  set ωq : (Fin d → ℤ) → (Fin d → ℝ) := fun q => ω + (2 * π / h) • intVec q with hωq
  set L'y := fderiv ℝ (L y) with hL'y
  set L'0 := fderiv ℝ (L x₀) with hL'0
  have hL0b : ∀ η, ‖L'0 η‖ ≤ A1 * GaussianLean.wEnv 1 η := fun η => (hgr η).2.1
  have hL0b' : ∀ η, ‖L'0 η‖ ≤ A1 := fun η =>
    (hL0b η).trans (by have := GaussianLean.wEnv_le_one zero_le_one η; nlinarith)
  have hrp : ∀ η : Fin d → ℝ, 0 ≤ (1 + ‖η‖) ^ (-s) := fun η => by positivity
  have hsumR : ∀ g : (Fin d → ℝ) → ℝ, (∀ η, 0 ≤ g η) → (∀ η, g η ≤ (Cf * (1 + A1)) * (1 + ‖η‖) ^ (-s)) →
      Summable fun q => g (ωq q) := fun g h0 h1 => summable_fold_of_le hh hs h0 h1 ω
  have hCfle : ∀ η : Fin d → ℝ, Cf * (1 + ‖η‖) ^ (-s) ≤ (Cf * (1 + A1)) * (1 + ‖η‖) ^ (-s) := fun η =>
    mul_le_mul_of_nonneg_right (by nlinarith) (hrp η)
  have hfyb : ∀ η, fy η ≤ Cf * (1 + ‖η‖) ^ (-s) := fun η => (hfold y hyU).1 η
  have hf0b : ∀ η, f0 η ≤ Cf * (1 + ‖η‖) ^ (-s) := fun η => (hfold x₀ hx₀).1 η
  set a : (Fin d → ℤ) → ((Fin d → ℝ) →L[ℝ] ℝ) := fun q => fy (ωq q) • L'y (ωq q) with ha
  set b : (Fin d → ℤ) → ((Fin d → ℝ) →L[ℝ] ℝ) := fun q => fy (ωq q) • L'0 (ωq q) with hb
  set cc : (Fin d → ℤ) → ((Fin d → ℝ) →L[ℝ] ℝ) := fun q => f0 (ωq q) • L'0 (ωq q) with hcc
  have hsa : Summable a := Summable.of_norm (hsumR (fun η => ‖fy η • L'y η‖) (fun _ => norm_nonneg _)
    (fun η => (hy2 η).trans (hCfle η)))
  have hnb : ∀ η, ‖fy η • L'0 η‖ ≤ (Cf * (1 + A1)) * (1 + ‖η‖) ^ (-s) := fun η => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc fy η * ‖L'0 η‖ ≤ (Cf * (1 + ‖η‖) ^ (-s)) * A1 :=
          mul_le_mul (hfyb η) (hL0b' η) (norm_nonneg _) (mul_nonneg hCf (hrp η))
      _ ≤ _ := by nlinarith [mul_nonneg hCf (hrp η)]
  have hsb : Summable b := Summable.of_norm (hsumR (fun η => ‖fy η • L'0 η‖) (fun _ => norm_nonneg _) hnb)
  have hscc : Summable cc := Summable.of_norm (hsumR (fun η => ‖f0 η • L'0 η‖) (fun _ => norm_nonneg _)
    (fun η => (h02 η).trans (hCfle η)))
  set Fy := foldSum h fy ω with hFy
  set F0 := foldSum h f0 ω with hF0
  have hF0pos : 0 < F0 := foldSum_pos hc0 hlo hhi (by linarith) hh ω
  set R := Fy / F0 with hR
  have hFyd : HasFDerivAt (foldSum h fy) (∑' q, a q) ω := hyD h hh ω
  have hF0d : HasFDerivAt (foldSum h f0) (∑' q, cc q) ω := h0D h hh ω
  have hinv : HasFDerivAt (fun ω => (foldSum h f0 ω)⁻¹) (-(F0 ^ 2)⁻¹ • ∑' q, cc q) ω := by
    have := (hasFDerivAt_inv hF0pos.ne').comp ω hF0d
    refine this.congr_fderiv ?_
    ext v; simp; ring
  have hq := (hFyd.mul hinv).sub_const 1
  set S : (Fin d → ℝ) →L[ℝ] ℝ := F0⁻¹ • ((∑' q, a q) - R • ∑' q, cc q) with hS
  refine ⟨S, ?_, ?_⟩
  · have efun : (fun ω => foldSum h fy ω / foldSum h f0 ω - 1) =
        fun ω => foldSum h fy ω * (foldSum h f0 ω)⁻¹ - 1 := by
      funext ω; rw [div_eq_mul_inv]
    rw [efun]
    refine hq.congr_fderiv ?_
    ext v
    simp only [S, R]
    simp only [← hFy, ← hF0]
    simp
    field_simp
    ring
  -- the identity `∇F_y - R∇F_0 = ∑_k Φ(ω_k)`
  set Φ : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ) := fun η =>
    fy η • (L'y η - L'0 η) + (fy η - R * f0 η) • L'0 η with hΦdef
  have hΦ : (∑' q, a q) - R • ∑' q, cc q = ∑' q, Φ (ωq q) := by
    have e1 : ∀ q, Φ (ωq q) = (a q - b q) + (b q - R • cc q) := fun q => by
      simp only [Φ, a, b, cc]; ext v; simp; ring
    rw [tsum_congr e1, (hsa.sub hsb).tsum_add (hsb.sub (hscc.const_smul R)), hsa.tsum_sub hsb,
      hsb.tsum_sub (hscc.const_smul R), hscc.tsum_const_smul R]
    abel
  -- pointwise bound on `Φ`
  set B := Real.exp C₀ * (CA + A * A1) with hB
  set Q1 : Fin (p + 2) → (Fin d → ℝ) → ℝ := fun a η => GaussianLean.wEnv (cgam γ a + 1) η * lamH h η ^ ck a *
    Real.exp (e * lamH h η) * f0 η with hQ1
  set Q : Fin (p + 2) → (Fin d → ℝ) → ℝ := fun a η => GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a *
    Real.exp (e * lamH h η) * f0 η with hQ
  have hγa : ∀ a, 0 ≤ cgam γ a := cgam_nonneg (fun j => (hF.order j).1)
  have hQ0 : ∀ a η, 0 ≤ Q a η := fun a η =>
    mul_nonneg (mul_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _)
      (pow_nonneg (zero_le_one.trans (one_le_lamH h η)) _)) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hQ10 : ∀ a η, 0 ≤ Q1 a η := fun a η =>
    mul_nonneg (mul_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _)
      (pow_nonneg (zero_le_one.trans (one_le_lamH h η)) _)) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hyx : y - x₀ = centLin h w := by
    have := cent_add_smul x₀.2.2 h (ofJet x₀) w 1
    rw [one_smul, one_smul, cent_ofJet] at this
    rw [hy, this, add_sub_cancel_left]
  have hΦb : ∀ η, ‖Φ η‖ ≤ ∑ a, |w a| * (B * Q1 a η) +
      |1 - R| * (A1 * (GaussianLean.wEnv 1 η * f0 η)) := by
    intro η
    have hf0p : 0 < f0 η := Real.exp_pos _
    have hW1 := GaussianLean.wEnv_nonneg 1 η
    have hsplit : fy η - R * f0 η = (fy η - f0 η) + (1 - R) * f0 η := by ring
    have hT1 : ‖fy η • (L'y η - L'0 η)‖ ≤ ∑ a, |w a| * (Real.exp C₀ * CA * Q1 a η) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hd := hLsub x₀ hx₀ y hyU η
      rw [hyx] at hd
      have hst := sum_theta_beta_le γ h w η
      have hst' : (∑ j, |(centLin h w).2.1 j| * GaussianLean.wEnv (γ j) η + |(centLin h w).2.2|) ≤
          ∑ a, |w a| * (GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a) := hst
      have hEe : 0 ≤ Real.exp C₀ * Real.exp (e * lamH h η) * f0 η := by positivity
      calc fy η * ‖L'y η - L'0 η‖
          ≤ (Real.exp C₀ * Real.exp (e * lamH h η) * f0 η) *
            (CA * ((∑ a, |w a| * (GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a)) *
              GaussianLean.wEnv 1 η)) :=
            mul_le_mul (hfy_le η) (hd.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hst' hW1) hCA)) (norm_nonneg _) hEe
        _ = ∑ a, |w a| * (Real.exp C₀ * CA * Q1 a η) := by
            simp only [Q1, GaussianLean.wEnv_add, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
    have hT2 : |fy η - f0 η| * ‖L'0 η‖ ≤ ∑ a, |w a| * (A * Real.exp C₀ * A1 * Q1 a η) := by
      calc |fy η - f0 η| * ‖L'0 η‖ ≤ (∑ a, |w a| * (A * Real.exp C₀ * Q a η)) *
            (A1 * GaussianLean.wEnv 1 η) :=
            mul_le_mul (hP2 η) (hL0b η) (norm_nonneg _) (Finset.sum_nonneg fun a _ =>
              mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hA heC) (hQ0 a η)))
        _ = ∑ a, |w a| * (A * Real.exp C₀ * A1 * Q1 a η) := by
            simp only [Q, Q1, GaussianLean.wEnv_add, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
    calc ‖Φ η‖ ≤ ‖fy η • (L'y η - L'0 η)‖ + ‖(fy η - R * f0 η) • L'0 η‖ := norm_add_le _ _
      _ ≤ ‖fy η • (L'y η - L'0 η)‖ + (|fy η - f0 η| * ‖L'0 η‖ + |1 - R| * (f0 η * ‖L'0 η‖)) := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, hsplit]
          refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_pos hf0p]; ring
      _ ≤ ∑ a, |w a| * (Real.exp C₀ * CA * Q1 a η) + (∑ a, |w a| * (A * Real.exp C₀ * A1 * Q1 a η) +
            |1 - R| * (f0 η * (A1 * GaussianLean.wEnv 1 η))) := by
          gcongr
          exact hL0b η
      _ = _ := by
          rw [← add_assoc, ← Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun a _ => by simp only [B]; ring
          · ring
  -- folding the pointwise bound
  set W := ∑ a, |w a| * centEnv γ h a ω with hW
  set m1 := mEnv h 1 ω with hm1
  have hm10 : 0 ≤ m1 := mEnv_nonneg h 1 ω
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (centEnv_nonneg h a ω)
  have hsQ1 : ∀ a, Summable (fun q => Q1 a (ωq q)) ∧ ∑' q, Q1 a (ωq q) ≤ KF * (centEnv γ h a ω * m1) * F0 :=
    fun a => by
      obtain ⟨h1, h2⟩ := hFS (ck a) (ck_le_one a) (cgam γ a + 1) (by linarith [hγa a])
      refine ⟨h1, h2.trans (le_of_eq ?_)⟩
      rw [mEnv_add, centEnv_eq]; ring
  have hsQ : ∀ a, Summable (fun q => Q a (ωq q)) ∧ ∑' q, Q a (ωq q) ≤ KF * centEnv γ h a ω * F0 :=
    fun a => by
      obtain ⟨h1, h2⟩ := hFS (ck a) (ck_le_one a) (cgam γ a) (hγa a)
      refine ⟨h1, h2.trans (le_of_eq ?_)⟩
      rw [centEnv_eq]
  have hsf0 : Summable (fun q => f0 (ωq q)) :=
    hsumR f0 (fun η => (Real.exp_pos _).le) (fun η => (hf0b η).trans (hCfle η))
  have hsfy : Summable (fun q => fy (ωq q)) :=
    hsumR fy (fun η => (Real.exp_pos _).le) (fun η => (hfyb η).trans (hCfle η))
  have hsg3 : Summable (fun q => GaussianLean.wEnv 1 (ωq q) * f0 (ωq q)) :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le)
      (fun q => mul_le_of_le_one_left (Real.exp_pos _).le (GaussianLean.wEnv_le_one zero_le_one _)) hsf0
  have hg3 : ∑' q, GaussianLean.wEnv 1 (ωq q) * f0 (ωq q) ≤ m1 * F0 := by
    rw [hF0, show foldSum h f0 ω = ∑' q, f0 (ωq q) from rfl, ← hsf0.tsum_mul_left]
    exact hsg3.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_right (wEnv_alias_le_mEnv' zero_le_one ω q)
      (Real.exp_pos _).le) (hsf0.mul_left _)
  -- `|1 - R|F₀ ≤ A e^{C₀}K_F W F₀`
  have hR1 : |1 - R| * F0 ≤ A * Real.exp C₀ * KF * W * F0 := by
    have e0 : (1 - R) * F0 = -(Fy - F0) := by rw [hR]; field_simp; ring
    have e1 : |1 - R| * F0 = |∑' q, (fy (ωq q) - f0 (ωq q))| := by
      calc |1 - R| * F0 = |(1 - R) * F0| := by rw [abs_mul, abs_of_pos hF0pos]
        _ = |Fy - F0| := by rw [e0, abs_neg]
        _ = _ := by rw [hsfy.tsum_sub hsf0]; rfl
    have hsd : Summable (fun q => ∑ a, |w a| * (A * Real.exp C₀ * Q a (ωq q))) :=
      summable_sum fun a _ => (((hsQ a).1.mul_left (A * Real.exp C₀))).mul_left |w a|
    have hsn : Summable (fun q => ‖fy (ωq q) - f0 (ωq q)‖) :=
      Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => by rw [Real.norm_eq_abs]; exact hP2 _) hsd
    rw [e1, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    refine (hsn.tsum_le_tsum (fun q => by rw [Real.norm_eq_abs]; exact hP2 _) hsd).trans ?_
    rw [Summable.tsum_finsetSum (fun a _ => (((hsQ a).1.mul_left (A * Real.exp C₀))).mul_left |w a|)]
    calc ∑ a, ∑' q, |w a| * (A * Real.exp C₀ * Q a (ωq q))
        = ∑ a, |w a| * (A * Real.exp C₀ * ∑' q, Q a (ωq q)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Summable.tsum_mul_left _ ((hsQ a).1.mul_left _), Summable.tsum_mul_left _ (hsQ a).1]
      _ ≤ ∑ a, |w a| * (A * Real.exp C₀ * (KF * centEnv γ h a ω * F0)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsQ a).2 (mul_nonneg hA heC)) (abs_nonneg _)
      _ = A * Real.exp C₀ * KF * W * F0 := by
          simp only [hW, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
  -- the bound on `∑_k‖Φ(ω_k)‖`
  set Bd : (Fin d → ℤ) → ℝ := fun q => ∑ a, |w a| * (B * Q1 a (ωq q)) +
    |1 - R| * (A1 * (GaussianLean.wEnv 1 (ωq q) * f0 (ωq q))) with hBd
  have hsBd1 : Summable (fun q => ∑ a, |w a| * (B * Q1 a (ωq q))) :=
    summable_sum fun a _ => ((hsQ1 a).1.mul_left B).mul_left |w a|
  have hsBd2 : Summable (fun q => |1 - R| * (A1 * (GaussianLean.wEnv 1 (ωq q) * f0 (ωq q)))) :=
    (hsg3.mul_left A1).mul_left _
  have hsBd : Summable Bd := hsBd1.add hsBd2
  have hsΦ : Summable (fun q => ‖Φ (ωq q)‖) :=
    Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => hΦb _) hsBd
  have hBdsum : ∑' q, Bd q ≤ B * KF * W * m1 * F0 + A1 * m1 * (A * Real.exp C₀ * KF * W * F0) := by
    rw [hBd, hsBd1.tsum_add hsBd2, Summable.tsum_finsetSum (fun a _ => ((hsQ1 a).1.mul_left B).mul_left |w a|),
      Summable.tsum_mul_left _ (hsg3.mul_left A1), Summable.tsum_mul_left _ hsg3]
    have h1 : ∑ a, ∑' q, |w a| * (B * Q1 a (ωq q)) ≤ B * KF * W * m1 * F0 := by
      calc ∑ a, ∑' q, |w a| * (B * Q1 a (ωq q)) = ∑ a, |w a| * (B * ∑' q, Q1 a (ωq q)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Summable.tsum_mul_left _ ((hsQ1 a).1.mul_left _), Summable.tsum_mul_left _ (hsQ1 a).1]
        _ ≤ ∑ a, |w a| * (B * (KF * (centEnv γ h a ω * m1) * F0)) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hsQ1 a).2 (by positivity)) (abs_nonneg _)
        _ = B * KF * W * m1 * F0 := by
            simp only [hW, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
    have h2 : |1 - R| * (A1 * ∑' q, GaussianLean.wEnv 1 (ωq q) * f0 (ωq q)) ≤
        A1 * m1 * (A * Real.exp C₀ * KF * W * F0) := by
      calc |1 - R| * (A1 * ∑' q, GaussianLean.wEnv 1 (ωq q) * f0 (ωq q)) ≤ |1 - R| * (A1 * (m1 * F0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg3 hA1) (abs_nonneg _)
        _ = A1 * m1 * (|1 - R| * F0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hR1 (mul_nonneg hA1 hm10)
    linarith
  -- conclusion
  have hnorm : ‖∑' q, Φ (ωq q)‖ ≤ B * KF * W * m1 * F0 + A1 * m1 * (A * Real.exp C₀ * KF * W * F0) :=
    (norm_tsum_le_tsum_norm hsΦ).trans ((hsΦ.tsum_le_tsum (fun q => hΦb _) hsBd).trans hBdsum)
  rw [hS, hΦ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hF0pos)]
  calc F0⁻¹ * ‖∑' q, Φ (ωq q)‖ ≤ F0⁻¹ * (B * KF * W * m1 * F0 + A1 * m1 * (A * Real.exp C₀ * KF * W * F0)) :=
        mul_le_mul_of_nonneg_left hnorm (inv_pos.2 hF0pos).le
    _ = KF * Real.exp C₀ * (CA + 2 * (A * A1)) * (W * m1) := by
        rw [hB]; field_simp; ring

end coreU

section CentU

variable {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))}
  (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)
  (Θ : Set (Jet p))
  (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`P3RGradNear` for the unclipped centred grid** (`Θ ⊆ U`, `U` convex) on `P3near(1, centU Θ)` (`lem:pc-K`, the `ω`-gradient of
`r_u = f_{u,h}/f_{0,h} - 1`): `centRatio_grad` with `w = Δₙu`, read on `E` through `ofLp`
(`|w_a| = Δ_aa|u_a|`, so `∑_a|w_a|M^h_a = m̄_u`). Hypotheses: `ass:K`(i) (`centAssKi`) and the clipping domain
`Θ ⊆ U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}` of `centModel`. -/
theorem centRGradNearU (hUc : Convex ℝ U) (htend : Tendsto h atTop (𝓝 0)) (hΘ : Θ ⊆ U) :
    P3RGradNear h (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).fuN
      (fun n a ω => centEnv γ (h n) a ω) (centDelta Dd L x₀ h)
      (P3near ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd L x₀ h))) := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ with hMdef
  obtain ⟨K, hK0, hcore⟩ := centRatio_gradU hE hF hU hUc hx₀ hLS hK
  refine ⟨K, hK0, fun n u y => fderiv ℝ (fun ω : E => p3r h M.fuN n u (WithLp.ofLp ω)) y, ?_⟩
  filter_upwards [centNear_seg_memU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A hUc htend hΘ]
    with n hn u hu y _
  set w : P3Vec (p + 2) := WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b) with hw
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, cent x₀.2.2 (h n) (ofJet x₀ + t • w) ∈ U ∧
      |(jetOf (ofJet x₀ + t • w)).2.2 - x₀.2.2| < cmEps d x₀ / 2 ∧
      |(jetOf (ofJet x₀ + t • w)).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 1 := by
    intro t ht
    obtain ⟨h1, hcl, h2⟩ := hn u hu t ht
    have ept : M.pt n (WithLp.toLp 2 (t • WithLp.ofLp u)) = ofJet x₀ + t • w := by
      rw [cgMU_pt]; ext b; simp [w]; ring
    have eβ := centModelU_beta_sub hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm n
      (t • WithLp.ofLp u)
    rw [ept] at h1 eβ
    exact ⟨h1, by rw [eβ]; exact hcl, by rw [eβ]; exact h2⟩
  obtain ⟨S, hS, hSb⟩ := hcore (h n) (hh n) (hh1 n) w hseg (WithLp.ofLp y)
  have hfu : M.fuN n u = fun ξ => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀ + w)) ξ) :=
    cgMU_fuN_of_mem hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ hΘ hu.1
  have hfu0 := cgMU_fuN_zero hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ n
  have hfun : (fun ω : E => p3r h M.fuN n u (WithLp.ofLp ω)) =
      (fun ω => foldSum (h n) (fun ξ => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀ + w)) ξ)) ω /
        foldSum (h n) (fun ξ => Real.exp (L x₀ ξ)) ω - 1) ∘ WithLp.ofLp := by
    funext ω; simp only [p3r, Function.comp, hfu]; rw [hfu0]
  have hD' : HasFDerivAt (fun ω : E => p3r h M.fuN n u (WithLp.ofLp ω)) (S.comp ofLpCLM) y := by
    rw [hfun]; exact hS.comp y ofLpCLM.hasFDerivAt
  have he : fderiv ℝ (fun ω : E => p3r h M.fuN n u (WithLp.ofLp ω)) y = S.comp ofLpCLM := hD'.fderiv
  refine ⟨(he ▸ hD').hasFDerivWithinAt, ?_⟩
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) norm_ofLpCLM_le).trans (hSb.trans (le_of_eq ?_)))
  have hsum : ∑ a, |w a| * centEnv γ (h n) a (WithLp.ofLp y) =
      PcLower.envBar (fun a => centEnv γ (h n) a) (fun a => centDelta Dd L x₀ h n a) (WithLp.ofLp u) y := by
    unfold PcLower.envBar
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w, PiLp.toLp_apply, abs_mul, abs_of_pos (hΔ n a)]
    ring
  rw [hsum]; ring

end CentU

end MLEJets.Bridge
