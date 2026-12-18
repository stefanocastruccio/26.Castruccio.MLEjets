import MLEJets.AssFGrad
import MLEJets.Bridge.P3CentModel
import MLEJets.GridEnvLambda

/-!
# The centred score symbols of `thm:infoS` and their `lem:symS` bounds

Paper: `supp/part3.tex`, Section `sec:unknown` (centred coordinates, `s_τ ≡ 1`, `s_j = (∂_{θ_j}f)_h/f_h`,
`s_β = (κ_hf)_h/f_h`, envelopes `M^h_τ = 1`, `M^h_j = m_{γ_j}`, `M^h_β = Λ̄_h`; Lemma `lem:symS`).
* `centSym L x₀ h a = (e^{L(ϑ₀)}∂_{A_he_a}L(ϑ₀))_h / (e^{L(ϑ₀)})_h`, the folded centred scores (the `S n a` of
  `P3_thm_info_folded_env`, matching `centModel_dF`), and `centEnv γ h a` the envelopes (indexing `jetOf`);
* `centSym_bounds`: one `K` for all `0 < h ≤ 1`: `|s_a| ≤ KM_a` everywhere and, for `0 < ‖ω‖ ≤ π/h`,
  `HasFDerivAt s_a D ω` with `‖D‖ ≤ KM_am₁` (from Assumptions E, F and the log-scale structure);
* `not_mem_dualLattice_of_norm_le`: `0 < ‖ω‖ ≤ π/h` avoids `Λ_h^*`.
-/

namespace MLEJets.Bridge

open Real MLEJets.Partials19b GaussianLean

variable {p d : ℕ}

/-- The centred folded score symbols `s_a = (e^{L(ϑ₀)}∂_{A_he_a}L(ϑ₀))_h / (e^{L(ϑ₀)})_h`. -/
noncomputable def centSym (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (h : ℝ) (a : Fin (p + 2))
    (ω : Fin d → ℝ) : ℝ :=
  foldSum h (fun η => Real.exp (L x₀ η) * pd L x₀ (centLin h (EuclideanSpace.single a 1)) η) ω /
    foldSum h (fun η => Real.exp (L x₀ η)) ω

/-- The envelopes `M^h_τ = 1`, `M^h_{θ_j} = m_{γ_j}`, `M^h_β = Λ̄_h`. -/
noncomputable def centEnv (γ : Fin p → ℝ) (h : ℝ) (a : Fin (p + 2)) (ω : Fin d → ℝ) : ℝ :=
  Fin.cases 1 (fun b => Fin.lastCases (motive := fun _ => ℝ) (LambdaBar h (dualLattice h) ω)
    (fun j => mEnv h (γ j) ω) b) a

@[simp] lemma centEnv_tau (γ : Fin p → ℝ) (h : ℝ) (ω : Fin d → ℝ) : centEnv γ h 0 ω = 1 := rfl

@[simp] lemma centEnv_theta (γ : Fin p → ℝ) (h : ℝ) (j : Fin p) (ω : Fin d → ℝ) :
    centEnv γ h (Fin.succ (Fin.castSucc j)) ω = mEnv h (γ j) ω := by
  simp [centEnv]

@[simp] lemma centEnv_beta (γ : Fin p → ℝ) (h : ℝ) (ω : Fin d → ℝ) :
    centEnv γ h (Fin.succ (Fin.last p)) ω = LambdaBar h (dualLattice h) ω := by
  simp only [centEnv, Fin.cases_succ, Fin.lastCases_last]

lemma centEnv_nonneg {γ : Fin p → ℝ} (h : ℝ) (a : Fin (p + 2)) (ω : Fin d → ℝ) : 0 ≤ centEnv γ h a ω := by
  induction a using Fin.cases with
  | zero => simp
  | succ b =>
    induction b using Fin.lastCases with
    | last => rw [centEnv_beta]; exact (zero_le_one.trans (one_le_LambdaBar _ _ _))
    | cast j => rw [centEnv_theta]; exact mEnv_nonneg _ _ _

lemma continuous_centEnv {γ : Fin p → ℝ} {h : ℝ} (hh : 0 < h) (a : Fin (p + 2)) :
    Continuous (centEnv (d := d) γ h a) := by
  induction a using Fin.cases with
  | zero => exact continuous_const
  | succ b =>
    induction b using Fin.lastCases with
    | last => exact (continuous_LambdaBar hh _).congr fun ω => (centEnv_beta γ h ω).symm
    | cast j => exact (continuous_mEnv _ _).congr fun ω => (centEnv_theta γ h j ω).symm

lemma centEnv_bdd {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ B, ∀ a ω, centEnv (d := d) γ h a ω ≤ B := by
  obtain ⟨B, hB⟩ := MLEJets.LambdaBar_bdd (d := d) hh hh1
  refine ⟨max 1 B, fun a ω => ?_⟩
  induction a using Fin.cases with
  | zero => simp
  | succ b =>
    induction b using Fin.lastCases with
    | last => rw [centEnv_beta]; exact (hB ω).trans (le_max_right _ _)
    | cast j => rw [centEnv_theta]; exact (mEnv_le_one (hγ j) ω).trans (le_max_left _ _)

/-- `0 < ‖ω‖ ≤ π/h` avoids the dual lattice `Λ_h^* = (2π/h)ℤ^d`. -/
lemma not_mem_dualLattice_of_norm_le {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) (h0 : ω ≠ 0) :
    ω ∉ dualLattice h := by
  rintro ⟨q, rfl⟩
  apply h0
  have hq : q = 0 := by
    funext i
    have hi := (norm_le_pi_norm _ i).trans hω
    simp only [Pi.smul_apply, intVec, smul_eq_mul, Real.norm_eq_abs, abs_mul] at hi
    rw [abs_of_pos (by positivity : 0 < 2 * π / h)] at hi
    have hq1 : |(q i : ℝ)| ≤ 1 / 2 := by
      have : 2 * π / h * |(q i : ℝ)| ≤ 2 * π / h * (1 / 2) := by
        calc _ ≤ π / h := hi
          _ = _ := by ring
      exact le_of_mul_le_mul_left this (by positivity)
    have : |q i| < 1 := by
      have : (|q i| : ℝ) < 1 := by linarith
      exact_mod_cast this
    simpa using Int.abs_lt_one_iff.1 this
  simp [hq]

/-- **`lem:symS` for the centred scores at the truth**, from Assumptions E, F and the log-scale structure. -/
theorem centSym_bounds {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ a ω,
      |centSym L x₀ h a ω| ≤ K * centEnv γ h a ω ∧
      (‖ω‖ ≤ π / h → ω ≠ 0 → ∃ D : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (centSym L x₀ h a) D ω ∧ ‖D‖ ≤ K * centEnv γ h a ω * mEnv h 1 ω) := by
  have hdiff : ∀ ω, DifferentiableAt ℝ (fun y => L y ω) x₀ := fun ω =>
    ((hF.smooth ω).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)
  obtain ⟨c, C, hc, hC, hb⟩ := assE_sup hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  have hfpos : ∀ h, 0 < h → ∀ ω, 0 < foldSum h (fun η => Real.exp (L x₀ η)) ω := fun h hh ω =>
    foldSum_pos_of_pos (fun η => Real.exp_pos _) (fun η => (hb η).2) hs hh ω
  -- `θ_j` and `β` constants
  choose Kθ hKθ hθv using fun j => symS_theta_value hc (fun η => (hb η).1) (fun η => (hb η).2) hs
    (assF_theta_sup hF).choose_spec.1 (hF.order j).1 (fun η => (assF_theta_sup hF).choose_spec.2 x₀ hx₀ j η)
  choose Kθ' hKθ' hθd using fun j => assEF_symS_theta hE hF hx₀ j
  obtain ⟨Kβ, hKβ, hβv⟩ := symS_beta_value hc (fun η => (hb η).1) (fun η => (hb η).2) hs
    (assF_beta_sup hF).choose_spec.1 (fun η => (assF_beta_sup hF).choose_spec.2 x₀ hx₀ η)
  obtain ⟨Kβ', hKβ', hβd⟩ := assEF_symS_beta hE hF hx₀
  set K := 1 + Kβ + Kβ' + ∑ j, (Kθ j + Kθ' j) with hKdef
  have hS0 : ∀ j, 0 ≤ Kθ j + Kθ' j := fun j => add_nonneg (hKθ j) (hKθ' j)
  have hsum : ∀ j, Kθ j + Kθ' j ≤ ∑ j, (Kθ j + Kθ' j) :=
    fun j => Finset.single_le_sum (fun j _ => hS0 j) (Finset.mem_univ j)
  have hsum0 : 0 ≤ ∑ j, (Kθ j + Kθ' j) := Finset.sum_nonneg fun j _ => hS0 j
  refine ⟨K, by positivity, fun h hh hh1 a ω => ?_⟩
  have hm1 : 0 ≤ mEnv h 1 ω := mEnv_nonneg _ _ _
  induction a using Fin.cases with
  | zero =>
    have e : centSym L x₀ h 0 = fun _ => 1 := by
      funext y
      unfold centSym
      simp_rw [pd_centLin_tau (hdiff _) hLS, mul_one]
      exact div_self (hfpos h hh y).ne'
    rw [e, centEnv_tau]
    refine ⟨by simp; linarith, fun _ _ => ⟨0, hasFDerivAt_const _ _, by simp; positivity⟩⟩
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      have e : centSym L x₀ h (Fin.succ (Fin.last p)) = fun y =>
          foldSum h (fun η => (pd L x₀ eBe η + 2 * Real.log (1 / h)) * Real.exp (L x₀ η)) y /
            foldSum h (fun η => Real.exp (L x₀ η)) y := by
        funext y
        unfold centSym
        simp_rw [pd_centLin_beta (hdiff _) hLS, mul_comm (Real.exp _)]
      rw [e, centEnv_beta]
      have hΛ := one_le_LambdaBar h (dualLattice h) ω
      have hK1 : Kβ ≤ K := by linarith
      have hK2 : Kβ' ≤ K := by linarith
      refine ⟨(hβv h hh hh1 ω).trans (mul_le_mul_of_nonneg_right hK1 (by linarith)), fun hω h0 => ?_⟩
      obtain ⟨-, D, hD, hDb⟩ := hβd h hh hh1 ω (not_mem_dualLattice_of_norm_le hh hω h0)
      exact ⟨D, hD, hDb.trans (by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hK2 (mul_nonneg (by linarith) hm1))⟩
    | cast j =>
      have e : centSym L x₀ h (Fin.succ (Fin.castSucc j)) = fun y =>
          foldSum h (fun η => pd L x₀ (eTh j) η * Real.exp (L x₀ η)) y /
            foldSum h (fun η => Real.exp (L x₀ η)) y := by
        funext y
        unfold centSym
        simp_rw [pd_centLin_theta (hdiff _) hLS, mul_comm (Real.exp _)]
      rw [e, centEnv_theta]
      have hmj := mEnv_nonneg (d := d) h (γ j) ω
      have hK1 : Kθ j ≤ K := by linarith [hsum j, hKθ' j]
      have hK2 : Kθ' j ≤ K := by linarith [hsum j, hKθ j]
      refine ⟨(hθv j h hh hh1 ω).trans (mul_le_mul_of_nonneg_right hK1 hmj), fun hω h0 => ?_⟩
      obtain ⟨-, D, hD, hDb⟩ := hθd j h hh hh1 ω (not_mem_dualLattice_of_norm_le hh hω h0)
      exact ⟨D, hD, hDb.trans (by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hK2 (mul_nonneg hmj hm1))⟩

end MLEJets.Bridge
