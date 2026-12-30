import MLEJets.Bridge.PcSymbEF_56a

/-!
# `lem:symS`, paper form under Assumptions E-F

Paper: `supp/tool_trace.tex`, Lemma `lem:symS`; Assumptions E, F and the model in `supp/part3.tex`, Section `sec:unknown`:
`f_ϑ = exp(L ϑ ·)`, `ϑ = (τ,θ,β)`, `f_ϑ = e^τg_{θ,β}` (`hLS`), `AssE`, `AssF` the two assumptions, `ϑ₀ = x₀` the truth, `f = f_{ϑ₀}`,
`g_h` = `foldSum h g` the folding. `∂_{θ_j}f`, `∂_βf` are derivatives of `ϑ ↦ f_ϑ(ω)` at `ϑ₀` (`dirD_56a`).
`s_j = (∂_{θ_j}f)_h/f_h`, `s_β = (∂_βf)_h/f_h + 2log(1/h) = (κ_hf)_h/f_h`, `κ_h = ∂_βlog f + 2log(1/h)` (`sTh_58g`, `sBe_58g`), as functions on
Euclidean `ℝ^d`; `|∇·|` is the operator norm of the derivative there, i.e. the Euclidean norm of the gradient.
Envelopes with the Euclidean distance to `Λ_h^* = (2π/h)ℤ^d`: `mE_58g h γ = (1+dist)^{-γ}`, `LamE_58g h = 1 + |log{h(1+dist)}|`.
`lem_symS_paper_58g`: all claims for every `h ∈ (0,1]`, every `ω, ξ ∈ ℝ^d`, one constant. The bounds on `κ_h` are derived from F(i), (iii).
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {p d : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

/-- `Λ_h^* = (2π/h)ℤ^d` in `ℝ^d` (Euclidean). -/
def dualE_58g (d : ℕ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := Set.range fun q : Fin d → ℤ => latticePt d (2 * π / h) q

/-- `m_γ(ω) = (1+dist(ω,Λ_h^*))^{-γ}`. -/
def mE_58g (h γ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + Metric.infDist ω (dualE_58g d h)) ^ (-γ)

/-- `Λ̄_h(ω) = 1 + |log{h(1+dist(ω,Λ_h^*))}|`. -/
def LamE_58g (h : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := 1 + |Real.log (h * (1 + Metric.infDist ω (dualE_58g d h)))|

/-- `s_j = (∂_{θ_j}f)_h/f_h`. -/
def sTh_58g (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (h : ℝ) (j : Fin p) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  foldSum h (fun η => dirD_56a (fun y => Real.exp (L y η)) x₀ (eTh j)) (WithLp.ofLp ω) /
    foldSum h (fun η => Real.exp (L x₀ η)) (WithLp.ofLp ω)

/-- `s_β = (∂_βf)_h/f_h + 2log(1/h)`. -/
def sBe_58g (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (h : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  foldSum h (fun η => dirD_56a (fun y => Real.exp (L y η)) x₀ eBe) (WithLp.ofLp ω) /
    foldSum h (fun η => Real.exp (L x₀ η)) (WithLp.ofLp ω) + 2 * Real.log (1 / h)

section Dist

variable {h : ℝ}

lemma infDist_le_58g (ω : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist (WithLp.ofLp ω) (dualLattice (d := d) h) ≤ Metric.infDist ω (dualE_58g d h) := by
  have hne : (dualE_58g d h).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  refine (Metric.le_infDist hne).2 ?_
  rintro _ ⟨q, rfl⟩
  have hm : (WithLp.ofLp (latticePt d (2 * π / h) q) : Fin d → ℝ) ∈ dualLattice (d := d) h :=
    ⟨q, by funext i; simp [latticePt, intVec]⟩
  refine (Metric.infDist_le_dist_of_mem hm).trans ?_
  rw [dist_eq_norm, dist_eq_norm, ← WithLp.ofLp_sub]
  exact MLEJets.PcLower.norm_ofLp_le _

lemma infDistE_le_58g (ω : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist ω (dualE_58g d h) ≤ max 1 √d * Metric.infDist (WithLp.ofLp ω) (dualLattice (d := d) h) := by
  refine le_trans ?_ (distH_le_infDist h ω)
  refine le_ciInf fun q => ?_
  have hm : latticePt d (2 * π / h) (-q) ∈ dualE_58g d h := ⟨-q, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hm).trans (le_of_eq ?_)
  rw [dist_eq_norm]; congr 1
  ext i; simp [latticePt]

lemma env_58g : ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (h : ℝ), 0 < h → ∀ ω : EuclideanSpace ℝ (Fin d),
    (∀ g : ℝ, 0 ≤ g → g ≤ d / 2 ∨ g = 1 → mEnv h g (WithLp.ofLp ω) ≤ Q * mE_58g h g ω) ∧
    LambdaBar h (dualLattice h) (WithLp.ofLp ω) ≤ Q * LamE_58g h ω := by
  set K := max 1 √(d : ℝ)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hKd : 0 ≤ K ^ ((d : ℝ) / 2) := by positivity
  refine ⟨K ^ ((d : ℝ) / 2) + K + Real.log K, by linarith, fun h hh ω => ?_⟩
  set D := Metric.infDist (WithLp.ofLp ω) (dualLattice (d := d) h)
  set DE := Metric.infDist ω (dualE_58g d h)
  have hD : 0 ≤ D := Metric.infDist_nonneg
  have h1 : D ≤ DE := infDist_le_58g ω
  have h2 : 1 + DE ≤ K * (1 + D) := by have := infDistE_le_58g (h := h) ω; nlinarith
  have hDE : 0 < 1 + DE := by linarith
  constructor
  · intro g hg0 hg
    have e : mEnv h g (WithLp.ofLp ω) ≤ K ^ g * mE_58g h g ω := by
      unfold mEnv mE_58g
      have h3 : (K * (1 + D)) ^ (-g) ≤ (1 + DE) ^ (-g) := Real.rpow_le_rpow_of_nonpos hDE h2 (by linarith)
      rw [Real.mul_rpow hK0.le (by linarith)] at h3
      calc (1 + D) ^ (-g) = K ^ g * (K ^ (-g) * (1 + D) ^ (-g)) := by
            rw [← mul_assoc, ← Real.rpow_add hK0, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    refine e.trans (mul_le_mul_of_nonneg_right ?_ (by unfold mE_58g; positivity))
    rcases hg with hg | hg
    · have := Real.rpow_le_rpow_of_exponent_le hK1 hg; linarith
    · rw [hg, Real.rpow_one]; linarith
  · unfold LambdaBar LamE_58g
    have h3 : Real.log (h * (1 + D)) = Real.log (h * (1 + DE)) - Real.log ((1 + DE) / (1 + D)) := by
      rw [Real.log_mul hh.ne' (by linarith), Real.log_mul hh.ne' hDE.ne', Real.log_div hDE.ne' (by linarith)]; ring
    have h4 : 0 ≤ Real.log ((1 + DE) / (1 + D)) := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have h5 : Real.log ((1 + DE) / (1 + D)) ≤ Real.log K :=
      Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; exact h2)
    have h6 : |Real.log (h * (1 + D))| ≤ |Real.log (h * (1 + DE))| + Real.log K := by
      rw [h3]; refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg h4]; linarith
    have h7 := abs_nonneg (Real.log (h * (1 + DE)))
    change 1 + |Real.log (h * (1 + D))| ≤ _ * (1 + |Real.log (h * (1 + DE))|)
    nlinarith [mul_nonneg hKd h7, mul_nonneg hlK h7, mul_nonneg (by linarith : 0 ≤ K - 1) h7]

end Dist

set_option maxHeartbeats 1600000 in
/-- The bounds in the sup-norm envelopes, all centred coordinates at once. -/
lemma symS_core_58g (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ω : Fin d → ℝ,
      let fh := foldSum h (fun η => Real.exp (L x₀ η))
      0 < fh ω ∧
      (∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => Real.log (fh y)) D ω ∧ ‖D‖ ≤ C * mEnv h 1 ω) ∧
      ∀ a : Fin (p + 2), let G := fun η => Real.exp (L x₀ η) * pd L x₀ (centLin h (EuclideanSpace.single a 1)) η
        Summable (fun q : Fin d → ℤ => G (ω + (2 * π / h) • intVec q)) ∧
        |foldSum h G ω / fh ω| ≤ C * centEnv γ h a ω ∧
        ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => foldSum h G y / fh y) D ω ∧ ‖D‖ ≤ C * (centEnv γ h a ω * mEnv h 1 ω) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb⟩ := assE_sup hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  obtain ⟨K, e₀, hK, he₀, hcore⟩ := fold_core_56a (d := d) (C₀ := 0) (K := 0) hc₁ hC₁.le hs le_rfl
  obtain ⟨A₁, hA₁, hp1⟩ := abs_pd_centLin_le hF hU hLS
  have hγ := fun j => (hF.order j).1
  obtain ⟨Cg, hCg⟩ := hF.grad
  have hG : GradF_56a L γ Cg x₀ := ⟨⟨hF.regular.1, hF.regular.2.2.1, hF.regular.2.2.2⟩, hCg⟩
  set A₃ := √(d : ℝ) * (|Cg| + 8)
  have hA₃ : 0 ≤ A₃ := by positivity
  set A := A₁ + (A₁ * A₃ + A₃) + 1
  have hA : 0 ≤ A := by positivity
  have hA13 := mul_nonneg hA₁ hA₃
  refine ⟨K * A + K * A * (K * A) + 1, by positivity, fun h hh hh1 ω => ?_⟩
  intro fh
  have hbase : NearBase_56a (fun η => Real.exp (L x₀ η)) (fun η => Real.exp (L x₀ η)) c₁ C₁ (2 * x₀.2.2) 0 0 h 0 :=
    ⟨hh, hh1, le_rfl, by simp, fun η => (hb η).1, fun η => (hb η).2, fun η => Real.exp_pos _, fun η => by
      rw [div_self (Real.exp_pos _).ne']; simp⟩
  have hdiff : ∀ η, DifferentiableAt ℝ (fun y => L y η) x₀ := fun η =>
    ((hF.smooth η).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)
  obtain ⟨⟨r0, -, -⟩, hv, hg⟩ := hcore _ _ h 0 hbase he₀.le ω
  have hW := fun (t : ℝ) (η : Fin d → ℝ) => GaussianLean.wEnv_nonneg t η
  have hΛ := fun (η : Fin d → ℝ) => one_le_lamH h η
  have hg0 := fun a => cgam_nonneg hγ a
  have hLd : ∀ η, HasFDerivAt (L x₀) (fderiv ℝ (L x₀) η) η := fun η => (hG.1.1.differentiable one_ne_zero η).hasFDerivAt
  have hm1 : 0 ≤ mEnv h 1 ω := mEnv_nonneg _ _ _
  have hKA : 0 ≤ K * A := by positivity
  -- gradient of `f_h`
  obtain ⟨Df, hDf, hDfb⟩ := hg (fun η => Real.exp (L x₀ η)) (fun η => Real.exp (L x₀ η) • fderiv ℝ (L x₀) η) 0 0 A
      (by norm_num) le_rfl hA (fun η => (hLd η).exp) (fun η => by
        rw [pow_zero, mul_one, wEnv_zero_56a, mul_one, abs_of_pos (Real.exp_pos _)]
        exact le_mul_of_one_le_left (Real.exp_pos _).le (by simp only [A]; linarith)) (fun η => by
        rw [pow_zero, mul_one, wEnv_zero_56a, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        refine mul_le_mul_of_nonneg_right ((hG.fderiv_le hγ η).1.trans ?_) (Real.exp_pos _).le
        refine mul_le_mul_of_nonneg_right ?_ (hW _ _)
        simp only [A]; linarith)
  rw [pow_zero, mul_one, mEnv_zero_56a, one_mul] at hDfb
  have hDfb' : ‖(fh ω)⁻¹ • Df‖ ≤ K * A * mEnv h 1 ω := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0]
    exact hDfb.trans (le_of_eq (mul_comm _ _))
  refine ⟨r0, ⟨(fh ω)⁻¹ • Df, hDf.log r0.ne', hDfb'.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [mul_nonneg hKA hKA]) hm1)⟩, fun a => ?_⟩
  intro G
  have hM : 0 ≤ centEnv γ h a ω := centEnv_nonneg h a ω
  have hb1 : ∀ η, |G η| ≤ A * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a * Real.exp (L x₀ η) := fun η => by
    simp only [G]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ((hp1 h hh x₀ hx₀ a η).trans ?_) (Real.exp_pos _).le
    have : 0 ≤ lamH h η ^ ck a := pow_nonneg (by linarith [hΛ η]) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hW _ _)) this
    simp only [A]; linarith
  obtain ⟨hsum, hval⟩ := hv ℝ G (ck a) (cgam γ a) A ((ck_le_one a).trans (by norm_num)) (hg0 a) hA hb1
  rw [← centEnv_eq] at hval
  choose D hD hDb using fun η => hG.centScore hγ hdiff hLS h a η
  obtain ⟨D', hD', hDb'⟩ := hg G
      (fun η => Real.exp (L x₀ η) • D η + pd L x₀ (centLin h (EuclideanSpace.single a 1)) η • Real.exp (L x₀ η) • fderiv ℝ (L x₀) η)
      (ck a) (cgam γ a) A ((ck_le_one a).trans (by norm_num)) (hg0 a) hA (fun η => (hLd η).exp.mul (hD η)) hb1 (fun η => by
        have hE0 := Real.exp_pos (L x₀ η)
        have b1 := hp1 h hh x₀ hx₀ a η
        have b2 := (hG.fderiv_le hγ η).1
        have hl1 : 1 ≤ lamH h η ^ ck a := one_le_pow₀ (hΛ η)
        have hw := mul_nonneg (hW (cgam γ a) η) (hW 1 η)
        have n1 : ‖Real.exp (L x₀ η) • D η‖ ≤ A₃ * (GaussianLean.wEnv (cgam γ a) η * GaussianLean.wEnv 1 η) *
            lamH h η ^ ck a * Real.exp (L x₀ η) := by
          rw [norm_smul, Real.norm_of_nonneg hE0.le, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hDb η).trans (le_mul_of_one_le_right (mul_nonneg hA₃ hw) hl1)) hE0.le
        have n2 : ‖pd L x₀ (centLin h (EuclideanSpace.single a 1)) η • Real.exp (L x₀ η) • fderiv ℝ (L x₀) η‖ ≤ A₁ * A₃ *
            (GaussianLean.wEnv (cgam γ a) η * GaussianLean.wEnv 1 η) * lamH h η ^ ck a * Real.exp (L x₀ η) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hE0.le, Real.norm_eq_abs]
          refine (mul_le_mul b1 (mul_le_mul_of_nonneg_left b2 hE0.le) (by positivity) ((abs_nonneg _).trans b1)).trans
            (le_of_eq ?_)
          ring
        refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans ?_)
        rw [← add_mul, ← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hw)
          (by linarith)) hE0.le
        simp only [A]; linarith)
  have hDb'' : ‖D'‖ ≤ K * A * (centEnv γ h a ω * mEnv h 1 ω) * fh ω := by
    rw [centEnv_eq]; exact hDb'
  have hq : |foldSum h G ω / fh ω| ≤ K * A * centEnv γ h a ω := by
    rw [abs_div, abs_of_pos r0, div_le_iff₀ r0]; exact hval
  refine ⟨hsum.of_norm, hq.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hKA hKA]) hM), ?_⟩
  refine ⟨(fh ω)⁻¹ • D' - (foldSum h G ω / fh ω) • ((fh ω)⁻¹ • Df), ?_, ?_⟩
  · have h1 := hD'.mul ((hasDerivAt_inv r0.ne').comp_hasFDerivAt ω hDf)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => div_eq_mul_inv _ _)
    ext v
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    have := r0.ne'
    change foldSum h G ω * (-((fh ω) ^ 2)⁻¹ * Df v) + (fh ω)⁻¹ * D' v = (fh ω)⁻¹ * D' v - foldSum h G ω / fh ω * ((fh ω)⁻¹ * Df v)
    field_simp; ring
  · have n1 : ‖(fh ω)⁻¹ • D'‖ ≤ K * A * (centEnv γ h a ω * mEnv h 1 ω) := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0]
      exact hDb''.trans (le_of_eq (mul_comm _ _))
    have n2 : ‖(foldSum h G ω / fh ω) • ((fh ω)⁻¹ • Df)‖ ≤ (K * A * centEnv γ h a ω) * (K * A * mEnv h 1 ω) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hq hDfb' (norm_nonneg _) (mul_nonneg hKA hM)
    refine (norm_sub_le _ _).trans ((add_le_add n1 n2).trans ?_)
    nlinarith [mul_nonneg hM hm1]

/-- **`lem:symS`.** Under Assumptions E–F, for all `h ∈ (0,1]`, `ω, ξ ∈ ℝ^d`, with one constant `C`. -/
theorem lem_symS_paper_58g (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    (∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ω : EuclideanSpace ℝ (Fin d),
      -- `|s_j| ≤ Cm_{γ_j}`, `|∇s_j| ≤ Cm_{γ_j}m₁`
      (∀ j, |sTh_58g L x₀ h j ω| ≤ C * mE_58g h (γ j) ω ∧ DifferentiableAt ℝ (sTh_58g L x₀ h j) ω ∧
        ‖fderiv ℝ (sTh_58g L x₀ h j) ω‖ ≤ C * (mE_58g h (γ j) ω * mE_58g h 1 ω)) ∧
      -- `s_β = (κ_hf)_h/f_h`, `|s_β| ≤ CΛ̄_h`, `|∇s_β| ≤ CΛ̄_hm₁`
      sBe_58g L x₀ h ω = foldSum h (fun η => (pd L x₀ eBe η + 2 * Real.log (1 / h)) * Real.exp (L x₀ η)) (WithLp.ofLp ω) /
        foldSum h (fun η => Real.exp (L x₀ η)) (WithLp.ofLp ω) ∧
      |sBe_58g L x₀ h ω| ≤ C * LamE_58g h ω ∧ DifferentiableAt ℝ (sBe_58g L x₀ h) ω ∧
      ‖fderiv ℝ (sBe_58g L x₀ h) ω‖ ≤ C * (LamE_58g h ω * mE_58g h 1 ω) ∧
      -- `|∇log f_h| ≤ Cm₁`
      0 < foldE h (fun η => Real.exp (L x₀ η)) ω ∧
      DifferentiableAt ℝ (fun ω => Real.log (foldE h (fun η => Real.exp (L x₀ η)) ω)) ω ∧
      ‖fderiv ℝ (fun ω => Real.log (foldE h (fun η => Real.exp (L x₀ η)) ω)) ω‖ ≤ C * mE_58g h 1 ω) ∧
    -- `Λ̄_h(ω+ξ) ≤ {1+log(1+|ξ|)}Λ̄_h(ω) ≤ 2(1+|ξ|)^{1/2}Λ̄_h(ω)`
    ∀ h : ℝ, 0 < h → ∀ ω ξ : EuclideanSpace ℝ (Fin d),
      LamE_58g h (ω + ξ) ≤ (1 + Real.log (1 + ‖ξ‖)) * LamE_58g h ω ∧
      (1 + Real.log (1 + ‖ξ‖)) * LamE_58g h ω ≤ 2 * (1 + ‖ξ‖) ^ (1 / 2 : ℝ) * LamE_58g h ω := by
  constructor
  swap
  · intro h hh ω ξ
    rw [← Real.sqrt_eq_rpow]
    exact symS_envelope hh (dualE_58g d h) ω ξ
  obtain ⟨C, hC, hcore⟩ := symS_core_58g hE hF hU hx₀ hLS
  obtain ⟨Q, hQ, henv⟩ := env_58g (d := d)
  refine ⟨C * (Q * Q), by positivity, fun h hh hh1 ω => ?_⟩
  obtain ⟨r0, ⟨Dl, hDl, hDlb⟩, hall⟩ := hcore h hh hh1 (WithLp.ofLp ω)
  obtain ⟨hm, hΛ⟩ := henv h hh ω
  have hdiff : ∀ η, DifferentiableAt ℝ (fun y => L y η) x₀ := fun η =>
    ((hF.smooth η).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)
  have hm1 := hm 1 zero_le_one (Or.inr rfl)
  have hE0 : ∀ g : ℝ, 0 ≤ mE_58g h g ω := fun g => by
    unfold mE_58g; have := Metric.infDist_nonneg (x := ω) (s := dualE_58g d h); positivity
  have hΛ0 : 0 ≤ LamE_58g h ω := by unfold LamE_58g; positivity
  have hQ0 : 0 ≤ Q := by linarith
  have hQQ : Q ≤ Q * Q := by nlinarith
  -- passage from `Fin d → ℝ` to the Euclidean space
  have hpass : ∀ {u : (Fin d → ℝ) → ℝ} {D : (Fin d → ℝ) →L[ℝ] ℝ} {B : ℝ}, HasFDerivAt u D (WithLp.ofLp ω) → ‖D‖ ≤ B →
      DifferentiableAt ℝ (fun ω : EuclideanSpace ℝ (Fin d) => u (WithLp.ofLp ω)) ω ∧
      ‖fderiv ℝ (fun ω : EuclideanSpace ℝ (Fin d) => u (WithLp.ofLp ω)) ω‖ ≤ B := by
    intro u D B hu hB
    have h1 : HasFDerivAt (fun ω : EuclideanSpace ℝ (Fin d) => u (WithLp.ofLp ω)) (D.comp ofLpCLM) ω :=
      HasFDerivAt.comp ω (g := u) (f := fun ω : EuclideanSpace ℝ (Fin d) => (WithLp.ofLp ω : Fin d → ℝ)) hu
        (ofLpCLM (d := d)).hasFDerivAt
    refine ⟨h1.differentiableAt, ?_⟩
    rw [h1.fderiv]
    refine (D.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _) norm_ofLpCLM_le).trans hB)
  have hexp : ∀ v η, dirD_56a (fun y => Real.exp (L y η)) x₀ v = Real.exp (L x₀ η) * pd L x₀ v η := fun v η =>
    dirD_exp_56a (hdiff η) v
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨-, h2, D, hD, hDb⟩ := hall (Fin.succ (Fin.castSucc j))
    simp only [centEnv_theta, pd_centLin_theta (hdiff _) hLS] at h2 hD hDb
    have hmj := hm (γ j) (hF.order j).1 (Or.inl (hF.order j).2)
    have e : sTh_58g L x₀ h j = fun ω => foldSum h (fun η => Real.exp (L x₀ η) * pd L x₀ (eTh j) η) (WithLp.ofLp ω) /
        foldSum h (fun η => Real.exp (L x₀ η)) (WithLp.ofLp ω) := by
      funext ω; simp only [sTh_58g, hexp]
    obtain ⟨k1, k2⟩ := hpass hD hDb
    rw [e]
    refine ⟨h2.trans ?_, k1, k2.trans ?_⟩
    · calc C * mEnv h (γ j) (WithLp.ofLp ω) ≤ C * (Q * mE_58g h (γ j) ω) := mul_le_mul_of_nonneg_left hmj hC.le
        _ ≤ C * (Q * Q * mE_58g h (γ j) ω) := by gcongr; exact hE0 _
        _ = _ := by ring
    · calc C * (mEnv h (γ j) (WithLp.ofLp ω) * mEnv h 1 (WithLp.ofLp ω)) ≤
            C * ((Q * mE_58g h (γ j) ω) * (Q * mE_58g h 1 ω)) := by
              gcongr
              · exact mEnv_nonneg _ _ _
              · exact mul_nonneg hQ0 (hE0 _)
        _ = _ := by ring
  · obtain ⟨-, h2, D, hD, hDb⟩ := hall (Fin.succ (Fin.last p))
    simp only [centEnv_beta, pd_centLin_beta (hdiff _) hLS] at h2 hD hDb
    have e : sBe_58g L x₀ h = fun ω => foldSum h (fun η => Real.exp (L x₀ η) * (pd L x₀ eBe η + 2 * Real.log (1 / h))) (WithLp.ofLp ω) /
        foldSum h (fun η => Real.exp (L x₀ η)) (WithLp.ofLp ω) := by
      funext ω'
      obtain ⟨r0', -, hall'⟩ := hcore h hh hh1 (WithLp.ofLp ω')
      have s1 := (hall' (Fin.succ (Fin.last p))).1
      have s0 := (hall' 0).1
      simp only [pd_centLin_beta (hdiff _) hLS] at s1
      simp only [pd_centLin_tau (hdiff _) hLS, mul_one] at s0
      simp only [sBe_58g, hexp]
      rw [div_add' _ _ _ r0'.ne']
      congr 1
      simp only [foldSum]
      rw [← tsum_mul_left, ← Summable.tsum_add ?_ (s0.mul_left _)]
      · exact tsum_congr fun q => by ring
      · refine (s1.sub (s0.mul_left (2 * Real.log (1 / h)))).congr fun q => ?_
        ring
    obtain ⟨k1, k2⟩ := hpass hD hDb
    obtain ⟨l1, l2⟩ := hpass hDl hDlb
    refine ⟨?_, ?_, ?_, ?_, r0, l1, l2.trans ?_⟩
    · rw [e]; simp only [mul_comm]
    · rw [e]
      refine h2.trans ?_
      calc C * LambdaBar h (dualLattice h) (WithLp.ofLp ω) ≤ C * (Q * LamE_58g h ω) := mul_le_mul_of_nonneg_left hΛ hC.le
        _ ≤ C * (Q * Q * LamE_58g h ω) := by gcongr
        _ = _ := by ring
    · rw [e]; exact k1
    · rw [e]
      refine k2.trans ?_
      calc C * (LambdaBar h (dualLattice h) (WithLp.ofLp ω) * mEnv h 1 (WithLp.ofLp ω)) ≤
            C * ((Q * LamE_58g h ω) * (Q * mE_58g h 1 ω)) := by
              gcongr
              exact mEnv_nonneg _ _ _
        _ = _ := by ring
    · calc C * mEnv h 1 (WithLp.ofLp ω) ≤ C * (Q * mE_58g h 1 ω) := mul_le_mul_of_nonneg_left hm1 hC.le
        _ ≤ C * (Q * Q * mE_58g h 1 ω) := by gcongr; exact hE0 _
        _ = _ := by ring

end MLEJets.Bridge
