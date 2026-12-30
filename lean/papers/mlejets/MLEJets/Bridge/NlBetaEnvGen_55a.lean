import MLEJets.Bridge.NlBetaNoisyTB_53c
import MLEJets.Bridge.NlBetaPowUpper_53g
import MLEJets.Bridge.MaternNlBetaInfo_53d

/-!
# the envelope system of the score symbol of a GENERAL jet, and the norms of `phiK`

Paper: `supp/part2.tex`, `ass:nlbeta`(i)–(ii) (l.541–550), proof of `prop:nlbeta`(a) (l.577–593). For any
`NlBetaFamily` with the package `NlBetaAss_52m` and `ass:F`(iii) at the truth (`QuNearF3w`; `ass:nlbeta`(i):
"Assumption `ass:F` holds on `Θ'`, part (iii) at every point with constants not depending on it", l.545–546), the
coordinates other than `τ, β` are power coordinates of order `γ_j ∈ [0, d/2]`:

* `powS_55a = univ \ {τ, β}`; `svL_powS_55a`: the logarithmic part of a jet direction is `|v_β|`;
* **`envGen_55a`**: the mixed envelope system `g' = v_β(s_β + 2log K') + Σ_{b ≠ τ,β}v_bs_b`,
  `m = M(Σ_b|v_b|w_{γ_b} + |v_β|Λ_{K'})`, `o = M(Σ_b|v_b|w_{γ_b+1} + |v_β|(1+|ω|)⁻¹)` (`envSys_mixed`), in the form of
  the inputs `henv`, `hcg`, `hmlow`, `hmA`, `hoA` of `nlbeta_infoConcl_paper_53d`;
* **`phiK_low_gen_55a`**: `∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φwt_b(K)` for every coordinate, from `score_β` and the field
  `nondeg_b` of the package (`ass:nlnondeg`: `b_a(K)² ≥ c∫w_{γ_a}²`);
* `pow_score_55a`: `|s_b| ≤ Cw_{γ_b}` (`ass:F`(i)).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wQ" => GaussianLean.R1.wP

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The power coordinates of the jet: all but `τ`, `β`. -/
def powS_55a : Finset (Fin q) := (Finset.univ.erase P.iτ).erase P.iβ

lemma mem_powS_55a {b : Fin q} : b ∈ P.powS_55a ↔ b ≠ P.iτ ∧ b ≠ P.iβ := by
  simp [powS_55a, and_comm]

lemma tau_powS_55a : P.iτ ∉ P.powS_55a := fun h => (P.mem_powS_55a.1 h).1 rfl
lemma beta_powS_55a : P.iβ ∉ P.powS_55a := fun h => (P.mem_powS_55a.1 h).2 rfl

lemma svL_powS_55a (vj : Fin q → ℝ) : P.svL_53d P.powS_55a vj = |vj P.iβ| := by
  have e : Finset.univ.erase P.iτ \ P.powS_55a = {P.iβ} := by
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, P.mem_powS_55a, Finset.mem_singleton,
      not_and, not_not]
    constructor
    · rintro ⟨h1, h2⟩; exact h2 h1
    · rintro rfl; exact ⟨P.τβ.symm, fun _ => rfl⟩
  rw [svL_53d, e, Finset.sum_singleton]

/-- `Σ_{b≠τ} f b = f β + Σ_{b∈powS} f b`. -/
lemma sum_erase_powS_55a (f : Fin q → ℝ) :
    ∑ b ∈ Finset.univ.erase P.iτ, f b = f P.iβ + ∑ b ∈ P.powS_55a, f b :=
  (Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨P.τβ.symm, Finset.mem_univ _⟩)).symm

/-- `Σ_b 1_{b∈powS}|v_b|w(b) = Σ_{b∈powS}|v_b|w(b)`. -/
lemma sum_ite_powS_55a (vj w : Fin q → ℝ) :
    ∑ b, (if b ∈ P.powS_55a then |vj b| else 0) * w b = ∑ b ∈ P.powS_55a, |vj b| * w b := by
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

section Pkg
variable {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- `|s_b| ≤ Cw_{γ_b}` at the truth for the power coordinates (`ass:F`(i)). -/
theorem NlBetaAss_52m.pow_score_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∀ b ∈ P.powS_55a, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ C * (1 + ‖ω‖) ^ (-γ b) := by
  intro b hb ω
  obtain ⟨h1, h2⟩ := P.mem_powS_55a.1 hb
  obtain ⟨Cη, RH, hn⟩ := h.nuis
  exact h.Fj P.ϑ0 h.ϑ0_mem_52m P.η0 (hn.sub h.η0mem) b h1 h2 ω

/-- `0 ≤ γ_b`, `2γ_b ≤ d`. -/
lemma NlBetaAss_52m.gam_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (b : Fin q) :
    0 ≤ γ b ∧ 2 * γ b ≤ d := ⟨h.γ_nonneg b, by linarith [h.γ_le b]⟩

set_option maxHeartbeats 4000000 in
/-- **The mixed envelope system of the score symbol of a general jet** (see the module docstring). -/
theorem NlBetaAss_52m.envGen_55a (hd : 1 ≤ d) (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF : P.QuNearF3w Θ' γ CG) (L : ℕ → ℝ) (Kp : ℕ → ℝ) (hKp : ∀ n, 0 < Kp n) :
    ∃ (M : ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ), 0 < M ∧
    (∀ n v, Measurable (g' n v)) ∧ (∀ n v, Measurable (mm n v)) ∧ (∀ n v, Measurable (o n v)) ∧
    (∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) ((2 : ℝ) ^ ((d : ℝ) / 2 + 1))) ∧
    (∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω) ∧
    (∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      M * (P.svL_53d P.powS_55a (fun b => v (Fin.castSucc b)) +
        powEnv_53d P.powS_55a γ (fun b => v (Fin.castSucc b)) ω) ≤ mm n v ω) ∧
    (∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ M * P.svL_53d P.powS_55a (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        M * powEnv_53d P.powS_55a γ (fun b => v (Fin.castSucc b)) ω) ∧
    (∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (M * P.svL_53d P.powS_55a (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        M * powEnv_53d P.powS_55a γ (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹) := by
  classical
  have h0 := h.ϑ0_mem_52m
  have hCG := hF.nonneg
  have hC := h.C_nonneg_52m
  have hpow := NlBetaAss_52m.pow_score_55a P h
  set T : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 + 1)
  have hT2 : 2 ≤ T := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) / 2 + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
    simpa [T] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
  set Cm : ℝ := max (max P.Cβ 2) C
  have hCm2 : 2 ≤ Cm := (le_max_right _ _).trans (le_max_left _ _)
  have hCm : 0 ≤ Cm := by linarith
  set Co : ℝ := T * CG
  have hCo : 0 ≤ Co := by positivity
  set M : ℝ := 4 * Cm + Co
  have hM : 0 < M := by simp only [M]; linarith
  set s : Fin q → E → ℝ := fun b ω => P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)
  set Bv : (Fin (q + 1) → ℝ) → Fin q → ℝ := fun v b => if b ∈ P.powS_55a then |v (Fin.castSucc b)| else 0
  have hBv : ∀ v b, 0 ≤ Bv v b := fun v b => by simp only [Bv]; split_ifs <;> positivity
  set g' : ℕ → (Fin (q + 1) → ℝ) → E → ℝ := fun n v ω =>
    v (Fin.castSucc P.iβ) * (s P.iβ ω + 2 * Real.log (Kp n)) + ∑ b ∈ P.powS_55a, v (Fin.castSucc b) * s b ω
  set mm : ℕ → (Fin (q + 1) → ℝ) → E → ℝ := fun n v ω =>
    M * (∑ b, Bv v b * wQ (γ b) ω + |v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω)
  set o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ := fun n v ω =>
    M * (∑ b, Bv v b * wQ (γ b + 1) ω + |v (Fin.castSucc P.iβ)| * (1 + ‖ω‖)⁻¹)
  have hsm : ∀ b, Measurable (s b) := fun b => P.measurable_Dℓ _ _ _
  have hwm : ∀ g : ℝ, Measurable (fun ω : E => wQ g ω) := fun g => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hlm : ∀ x : ℝ, Measurable (fun ω : E => lamE x ω) := fun x => by unfold lamE; fun_prop
  -- `Σ B_b w = Σ_{powS}|v_b|w`
  have hsB : ∀ v (w : Fin q → ℝ), ∑ b, Bv v b * w b = ∑ b ∈ P.powS_55a, |v (Fin.castSucc b)| * w b :=
    fun v w => P.sum_ite_powS_55a (fun b => v (Fin.castSucc b)) w
  have hpe : ∀ v (ω : E), ∑ b, Bv v b * wQ (γ b) ω =
      powEnv_53d P.powS_55a γ (fun b => v (Fin.castSucc b)) ω := fun v ω => hsB v (fun b => wQ (γ b) ω)
  have hpe1 : ∀ v (ω : E), ∑ b, Bv v b * wQ (γ b + 1) ω =
      powEnv_53d P.powS_55a γ (fun b => v (Fin.castSucc b)) ω * (1 + ‖ω‖)⁻¹ := fun v ω => by
    rw [← hpe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : wQ (γ b + 1) ω = wQ (γ b) ω * (1 + ‖ω‖)⁻¹ := by
      unfold GaussianLean.R1.wP
      rw [neg_add, Real.rpow_add (by positivity), Real.rpow_neg_one]
    rw [this]; ring
  refine ⟨M, g', mm, o, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n v
    exact (((hsm _).add_const _).const_mul _).add (Finset.measurable_sum _ fun b _ => (hsm b).const_mul _)
  · intro n v
    exact ((Finset.measurable_sum _ fun b _ => (hwm _).const_mul _).add ((hlm _).const_mul _)).const_mul _
  · intro n v
    exact ((Finset.measurable_sum _ fun b _ => (hwm _).const_mul _).add
      ((measurable_const.add measurable_norm).inv.const_mul _)).const_mul _
  · intro n v S
    refine envSys_mixed (d := d) hd (hKp n) γ (fun b => h.gam_55a P b) (Bv v) (hBv v) (abs_nonneg _) hCm hCo S
      (g' n v) ?_ ?_
    · intro ω
      have h1 : |v (Fin.castSucc P.iβ) * (s P.iβ ω + 2 * Real.log (Kp n))| ≤
          Cm * (|v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω) := by
        have hl := one_le_lamE (Kp n)⁻¹ ω
        rw [abs_mul]
        calc |v (Fin.castSucc P.iβ)| * |s P.iβ ω + 2 * Real.log (Kp n)|
            ≤ |v (Fin.castSucc P.iβ)| * (max P.Cβ 2 * lamE (Kp n)⁻¹ ω) :=
              mul_le_mul_of_nonneg_left (centredScore_env (hKp n) P.score_β ω) (abs_nonneg _)
          _ ≤ |v (Fin.castSucc P.iβ)| * (Cm * lamE (Kp n)⁻¹ ω) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (abs_nonneg _)
          _ = _ := by ring
      have h2 : |∑ b ∈ P.powS_55a, v (Fin.castSucc b) * s b ω| ≤ Cm * ∑ b, Bv v b * wQ (γ b) ω := by
        rw [hsB v (fun b => wQ (γ b) ω), Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        rw [abs_mul]
        have hw : 0 ≤ wQ (γ b) ω := by unfold GaussianLean.R1.wP; positivity
        calc |v (Fin.castSucc b)| * |s b ω| ≤ |v (Fin.castSucc b)| * (C * wQ (γ b) ω) :=
              mul_le_mul_of_nonneg_left (hpow b hb ω) (abs_nonneg _)
          _ ≤ |v (Fin.castSucc b)| * (Cm * wQ (γ b) ω) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hw) (abs_nonneg _)
          _ = _ := by ring
      have := abs_add_le (v (Fin.castSucc P.iβ) * (s P.iβ ω + 2 * Real.log (Kp n)))
        (∑ b ∈ P.powS_55a, v (Fin.castSucc b) * s b ω)
      simp only [g']
      linarith
    · intro k _ ω hω
      by_cases hk : k = 0
      · subst hk
        have : ω = 0 := by
          have : ‖ω - 0‖ ≤ 0 := by simpa using hω
          simpa using this
        subst this; simp
      have hβ : |s P.iβ ω - s P.iβ k| ≤ Co * (1 + ‖k‖)⁻¹ * ‖ω - k‖ := by
        refine mvt_seg (g' := fun ξ => fderiv ℝ (s P.iβ) ξ) (fun ξ hξ => ?_) (fun ξ hξ => ?_)
        · obtain ⟨hξ0, -, -⟩ := seg_facts hk hω hξ
          exact (hF.diffs P.ϑ0 h0 P.iβ ξ hξ0).hasFDerivAt
        · obtain ⟨hξ0, hξh, -⟩ := seg_facts hk hω hξ
          calc ‖fderiv ℝ (s P.iβ) ξ‖ ≤ CG * (1 + ‖ξ‖)⁻¹ := hF.gradβ P.ϑ0 h0 ξ hξ0
            _ ≤ CG * (2 * (1 + ‖k‖)⁻¹) := mul_le_mul_of_nonneg_left (inv_le_of_half hξh) hCG
            _ ≤ CG * (T * (1 + ‖k‖)⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT2 (by positivity)) hCG
            _ = Co * (1 + ‖k‖)⁻¹ := by simp only [Co]; ring
      have hj : ∀ b ∈ P.powS_55a, |s b ω - s b k| ≤ Co * wQ (γ b + 1) k * ‖ω - k‖ := fun b hb => by
        obtain ⟨hbτ, hbβ⟩ := P.mem_powS_55a.1 hb
        have hw : 0 ≤ wQ (γ b + 1) k := by unfold GaussianLean.R1.wP; positivity
        have hTb : (2 : ℝ) ^ (γ b + 1) ≤ T :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h.γ_le b])
        refine mvt_seg (g' := fun ξ => fderiv ℝ (s b) ξ) (fun ξ hξ => ?_) (fun ξ hξ => ?_)
        · obtain ⟨hξ0, -, -⟩ := seg_facts hk hω hξ
          exact (hF.diffs P.ϑ0 h0 b ξ hξ0).hasFDerivAt
        · obtain ⟨hξ0, hξh, -⟩ := seg_facts hk hω hξ
          calc ‖fderiv ℝ (s b) ξ‖ ≤ CG * wQ (γ b + 1) ξ := hF.gradj P.ϑ0 h0 b hbτ hbβ ξ hξ0
            _ ≤ CG * ((2 : ℝ) ^ (γ b + 1) * wQ (γ b + 1) k) :=
                mul_le_mul_of_nonneg_left (wP_le_of_half (h.γ_nonneg b) hξh) hCG
            _ ≤ CG * (T * wQ (γ b + 1) k) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTb hw) hCG
            _ = Co * wQ (γ b + 1) k := by simp only [Co]; ring
      have e : g' n v ω - g' n v k = v (Fin.castSucc P.iβ) * (s P.iβ ω - s P.iβ k) +
          ∑ b ∈ P.powS_55a, v (Fin.castSucc b) * (s b ω - s b k) := by
        simp only [g', mul_sub, Finset.sum_sub_distrib]; ring
      have h1 : |v (Fin.castSucc P.iβ) * (s P.iβ ω - s P.iβ k)| ≤
          ‖ω - k‖ * (Co * (|v (Fin.castSucc P.iβ)| * (1 + ‖k‖)⁻¹)) := by
        rw [abs_mul]
        calc _ ≤ |v (Fin.castSucc P.iβ)| * (Co * (1 + ‖k‖)⁻¹ * ‖ω - k‖) :=
              mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
          _ = _ := by ring
      have h2 : |∑ b ∈ P.powS_55a, v (Fin.castSucc b) * (s b ω - s b k)| ≤
          ‖ω - k‖ * (Co * ∑ b, Bv v b * wQ (γ b + 1) k) := by
        rw [hsB v (fun b => wQ (γ b + 1) k), Finset.mul_sum, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        rw [abs_mul]
        calc _ ≤ |v (Fin.castSucc b)| * (Co * wQ (γ b + 1) k * ‖ω - k‖) :=
              mul_le_mul_of_nonneg_left (hj b hb) (abs_nonneg _)
          _ = _ := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      ring
  · intro n v ω
    rw [P.symb_eq_split L n, P.sum_erase_powS_55a]
    simp only [yK, ite_true, g', s]
    ring
  · intro n v ω _
    rw [P.svL_powS_55a, ← hpe]
    have hl := one_le_lamE (Kp n)⁻¹ ω
    have : |v (Fin.castSucc P.iβ)| ≤ |v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω :=
      le_mul_of_one_le_right (abs_nonneg _) hl
    simp only [mm]
    exact mul_le_mul_of_nonneg_left (by linarith) hM.le
  · intro n v ω _
    rw [P.svL_powS_55a, ← hpe]
    simp only [mm]
    exact le_of_eq (by ring)
  · intro n v ω _
    rw [P.svL_powS_55a]
    simp only [o]
    rw [hpe1]
    have hl := one_le_lamE (Kp n)⁻¹ ω
    have hi : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
    have h1 : |v (Fin.castSucc P.iβ)| * (1 + ‖ω‖)⁻¹ ≤ |v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hl) hi
    have := mul_le_mul_of_nonneg_left h1 hM.le
    calc _ = M * (powEnv_53d P.powS_55a γ (fun b => v (Fin.castSucc b)) ω * (1 + ‖ω‖)⁻¹) +
          M * (|v (Fin.castSucc P.iβ)| * (1 + ‖ω‖)⁻¹) := by ring
      _ ≤ M * (powEnv_53d P.powS_55a γ (fun b => v (Fin.castSucc b)) ω * (1 + ‖ω‖)⁻¹) +
          M * (|v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹) := by linarith
      _ = _ := by ring

end Pkg

set_option maxHeartbeats 4000000 in
/-- The norms of `phiK` on `τ` and `β` (`phiK_low_TB_53c` for a general jet): `∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φK^d`. -/
theorem phiK_low_tb_55a (hd : 1 ≤ d) :
    ∃ cφ : ℝ, 0 < cφ ∧ ∀ᶠ Kf in atTop, ∀ b, (b = P.iτ ∨ b = P.iβ) →
      cφ * Kf ^ d ≤ ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2 := by
  have hd0 : 0 < d := hd
  obtain ⟨c0, hc0, H0⟩ := MLEJets.Bridge.P1ScoreFamily.bSqP_ge_pow_all (d := d) hd0 (γ := 0) le_rfl (by simp)
  set Cb : ℝ := max P.Cβ 0
  set lam : ℝ := Real.exp (-(Cb + 1) / 2) / 2
  have hlam : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    have : Real.exp (-(Cb + 1) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ Cb := le_max_right _ _
      linarith)
    simp only [lam]; linarith
  have hb1 : ∀ x : ℝ, 0 ≤ x → bSqP d 0 x = ∫ ω in (closedAnnulus 1 x : Set E), (1 : ℝ) := fun x _ => by
    unfold bSqP
    refine setIntegral_congr_fun (closedAnnulus_measurableSet _ _) fun ω _ => ?_
    simp only [wP_zero_53c, one_pow]
  refine ⟨c0 * lam ^ d, by positivity, ?_⟩
  have Hl : ∀ᶠ Kf : ℝ in atTop, c0 * (lam * Kf) ^ ((d : ℝ) - 2 * 0) ≤ bSqP d 0 (lam * Kf) :=
    (tendsto_id.const_mul_atTop hlam).eventually H0
  filter_upwards [H0, Hl, eventually_ge_atTop (2 / lam), eventually_ge_atTop 1] with Kf h0 hl hK2 hK1 b h2b
  have hKf0 : 0 < Kf := by linarith
  have hlK : 1 ≤ lam * Kf := by
    have := mul_le_mul_of_nonneg_left hK2 hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at this; linarith
  simp only [sub_zero, mul_zero, Real.rpow_natCast] at h0 hl
  rcases h2b with rfl | rfl
  · have hφ : ∀ ω : E, P.phiK Kf P.iτ ω ^ 2 = 1 := fun ω => by simp [phiK]
    simp_rw [hφ]
    rw [← hb1 Kf hKf0.le]
    have : c0 * lam ^ d * Kf ^ d ≤ c0 * Kf ^ d := by
      have : lam ^ d ≤ 1 := pow_le_one₀ hlam.le hlam1
      have : 0 ≤ c0 * Kf ^ d := by positivity
      nlinarith
    linarith
  · -- the `β` part
    set φ := fun ω : E => P.phiK Kf P.iβ ω
    have hφeq : ∀ ω : E, φ ω = P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log Kf := fun ω => by
      simp only [φ, phiK, if_neg P.τβ.symm, ite_true]
    have hφm : Measurable fun ω => φ ω ^ 2 := by
      have : Measurable φ := by
        simp_rw [show φ = fun ω => P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log Kf from funext hφeq]
        exact (P.measD _ _ _).add_const _
      exact this.pow_const 2
    -- `φ ≥ 1` on `1 ≤ |ω| ≤ λK`
    have hge : ∀ ω ∈ (closedAnnulus 1 (lam * Kf) : Set E), 1 ≤ φ ω ^ 2 := fun ω hω => by
      have h1 : 1 ≤ ‖ω‖ := hω.1
      have h2' : ‖ω‖ ≤ lam * Kf := hω.2
      have hs := P.score_β ω
      have hpos : 0 < 1 + ‖ω‖ := by linarith
      have hle : 1 + ‖ω‖ ≤ Real.exp (-(Cb + 1) / 2) * Kf := by simp only [lam] at h2'; linarith
      have hlog : (Cb + 1) / 2 ≤ Real.log Kf - Real.log (1 + ‖ω‖) := by
        have := Real.log_le_log hpos hle
        rw [Real.log_mul (Real.exp_pos _).ne' hKf0.ne', Real.log_exp] at this
        linarith
      have hCb : P.Cβ ≤ Cb := le_max_left _ _
      have hφ1 : 1 ≤ φ ω := by
        rw [hφeq]
        have := (abs_le.1 hs).1
        linarith
      nlinarith
    -- integrability on the big annulus
    have hbd : ∀ ω ∈ (closedAnnulus 1 Kf : Set E), φ ω ^ 2 ≤
        (max P.Cβ 2 * (1 + Real.log 2 + Real.log Kf)) ^ 2 := fun ω hω => by
      have h1 := centredScore_env hKf0 P.score_β ω
      rw [← hφeq] at h1
      have hlK0 : 0 ≤ Real.log Kf := Real.log_nonneg hK1
      have hl : lamE Kf⁻¹ ω ≤ 1 + Real.log 2 + Real.log Kf := by
        rw [lamE_inv_eq]
        have hω1 : 1 ≤ ‖ω‖ := hω.1
        have hω2 : ‖ω‖ ≤ Kf := hω.2
        have hpos : 0 < (1 + ‖ω‖) / Kf := by positivity
        have hhi : Real.log ((1 + ‖ω‖) / Kf) ≤ Real.log 2 := Real.log_le_log hpos (by
          rw [div_le_iff₀ hKf0]; nlinarith)
        have hlo : -Real.log Kf ≤ Real.log ((1 + ‖ω‖) / Kf) := by
          rw [Real.log_div (by positivity) hKf0.ne']
          have : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith)
          linarith
        have := abs_le.2 ⟨show -(Real.log 2 + Real.log Kf) ≤ Real.log ((1 + ‖ω‖) / Kf) by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          linarith, show Real.log ((1 + ‖ω‖) / Kf) ≤ Real.log 2 + Real.log Kf by linarith⟩
        linarith
      have hC : 0 ≤ max P.Cβ 2 := le_trans (by norm_num) (le_max_right _ _)
      have h3 : |φ ω| ≤ max P.Cβ 2 * (1 + Real.log 2 + Real.log Kf) := h1.trans (mul_le_mul_of_nonneg_left hl hC)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hint : IntegrableOn (fun ω => φ ω ^ 2) (closedAnnulus 1 Kf : Set E) := by
      refine Measure.integrableOn_of_bounded (M := (max P.Cβ 2 * (1 + Real.log 2 + Real.log Kf)) ^ 2) ?_
        hφm.aestronglyMeasurable ?_
      · exact (measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 Kf : Set E)) => by
          rw [mem_closedBall, dist_zero_right]; exact hω.2)).trans_lt measure_closedBall_lt_top |>.ne
      · rw [ae_restrict_iff' (closedAnnulus_measurableSet _ _)]
        exact Eventually.of_forall fun ω hω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd ω hω
    have hsub : (closedAnnulus 1 (lam * Kf) : Set E) ⊆ closedAnnulus 1 Kf := fun ω hω =>
      ⟨hω.1, hω.2.trans (by nlinarith)⟩
    have hA : ∫ ω in (closedAnnulus 1 (lam * Kf) : Set E), (1 : ℝ) ≤
        ∫ ω in (closedAnnulus 1 (lam * Kf) : Set E), φ ω ^ 2 :=
      setIntegral_mono_on (integrableOn_const ((measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 (lam * Kf) : Set E)) => by
          rw [mem_closedBall, dist_zero_right]; exact hω.2)).trans_lt measure_closedBall_lt_top |>.ne))
        (hint.mono_set hsub) (closedAnnulus_measurableSet _ _) hge
    have hB : ∫ ω in (closedAnnulus 1 (lam * Kf) : Set E), φ ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 Kf : Set E), φ ω ^ 2 :=
      setIntegral_mono_set hint (Eventually.of_forall fun ω => sq_nonneg _) (Eventually.of_forall hsub)
    rw [← hb1 _ (by linarith)] at hA
    have e : c0 * lam ^ d * Kf ^ d = c0 * (lam * Kf) ^ d := by ring
    show c0 * lam ^ d * Kf ^ d ≤ ∫ ω in (closedAnnulus 1 Kf : Set E), φ ω ^ 2
    linarith

section Pkg2
variable {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- **The norms of `phiK` with per-coordinate weights, general jet**: `∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φwt_b(K)`. -/
theorem NlBetaAss_52m.phiK_low_gen_55a (hd : 1 ≤ d) (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∃ cφ : ℝ, 0 < cφ ∧ ∀ᶠ Kf in atTop, ∀ b, cφ * wtK_53d d P.powS_55a γ Kf b ≤
      ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2 := by
  obtain ⟨c1, hc1, hev1⟩ := P.phiK_low_tb_55a hd
  have hc := h.c_pos
  have hbT : ∀ b : Fin q, ∀ᶠ Kf in atTop, powW_53d d (γ b) 1 ≤ bSqP d (γ b) Kf := fun b =>
    (Part1Lower.bSqP_tendsto_atTop (d := d) hd (h.gam_55a P b).1 (h.gam_55a P b).2).eventually_ge_atTop _
  refine ⟨min c1 (c / 2), lt_min hc1 (by positivity), ?_⟩
  filter_upwards [hev1, h.nondeg_b, Filter.eventually_all.2 hbT, eventually_ge_atTop 1] with Kf h1 h2 h3 hK1 b
  by_cases hb : b ∈ P.powS_55a
  · obtain ⟨hbτ, hbβ⟩ := P.mem_powS_55a.1 hb
    have hφ : ∀ ω : E, P.phiK Kf b ω = P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) := fun ω => by
      simp only [phiK, if_neg hbτ, if_neg hbβ]
    simp only [hφ, wtK_53d, if_pos hb]
    have h4 : c * bSqP d (γ b) Kf ≤ ∫ ω in (closedAnnulus 1 Kf : Set E), P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) ^ 2 :=
      h2 b hbτ hbβ
    have h5 := powW_le_bSqP_53d (d := d) (γ b) hK1
    have h6 := h3 b
    have h7 := powW_nonneg_53d (d := d) (γ b) Kf
    calc min c1 (c / 2) * powW_53d d (γ b) Kf ≤ c / 2 * powW_53d d (γ b) Kf :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h7
      _ ≤ c / 2 * (2 * bSqP d (γ b) Kf) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c * bSqP d (γ b) Kf := by ring
      _ ≤ _ := h4
  · have h2b : b = P.iτ ∨ b = P.iβ := by
      by_contra hne
      push Not at hne
      exact hb (P.mem_powS_55a.2 hne)
    simp only [wtK_53d, if_neg hb]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h1 b h2b)

end Pkg2

end NlBetaFamily

end MLEJets.NlBeta
