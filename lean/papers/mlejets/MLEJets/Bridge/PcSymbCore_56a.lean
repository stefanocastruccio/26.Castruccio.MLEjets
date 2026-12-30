import GaussianLean.Lattice.FoldingGeneral

/-!
# Folding relative to a base density (`lem:fold`(2), `lem:foldS`), with uniform constants

`f₀` has two-sided power bounds of order `s > d`; `F > 0` satisfies `|log(F/f₀)| ≤ C₀ + eΛ_h` with `e` small and
`e log(1/h) ≤ K` (`e = 0`: comparable densities). Then `F_h/f_{0,h} ∈ [1/C',C']`, and `‖G‖ ≤ A w_γΛ_h^kF`, `k ≤ 2`, gives
`‖G_h‖ ≤ C'A m_γΛ̄_h^k f_{0,h}`, also for `ω`-gradients, at every `ω ∈ ℝ^d`; `C'` depends on `c, C, s, d, C₀, K` only.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology GaussianLean

variable {d : ℕ}

/-- `‖g_h(ω)‖ ≤ B`, `g_h(ω) = ∑_q g(ω + 2πq/h)`, the series converging absolutely. -/
def FoldLe_56a {V : Type*} [NormedAddCommGroup V] (h : ℝ) (g : (Fin d → ℝ) → V) (ω : Fin d → ℝ) (B : ℝ) : Prop :=
  Summable (fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec q)‖) ∧
    ‖∑' q : Fin d → ℤ, g (ω + (2 * π / h) • intVec q)‖ ≤ B

theorem FoldLe_56a.mono {V : Type*} [NormedAddCommGroup V] {h : ℝ} {g : (Fin d → ℝ) → V} {ω : Fin d → ℝ} {B B' : ℝ}
    (H : FoldLe_56a h g ω B) (hB : B ≤ B') : FoldLe_56a h g ω B' := ⟨H.1, H.2.trans hB⟩

set_option maxHeartbeats 800000 in
/-- Termwise differentiation of the folded series at every point, for `g` differentiable everywhere. -/
theorem hasFDerivAt_foldSum_all_56a {g : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {C s h : ℝ}
    (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1) (hC : 0 ≤ C) (hg : ∀ η, HasFDerivAt g (g' η) η)
    (hgb : ∀ η, |g η| ≤ C * (1 + ‖η‖) ^ (-s)) (hg'b : ∀ η, ‖g' η‖ ≤ C * (1 + ‖η‖) ^ (-s)) (ω : Fin d → ℝ) :
    HasFDerivAt (foldSum h g) (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) ω := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  -- the majorant
  have hsum : Summable fun q : Fin d → ℤ => (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) := by
    have h1 := (foldgen (E := ℝ) (g := fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-s)) (f := fun η => (1 + ‖η‖) ^ (-s))
      (W := fun _ => 1) (Wh := fun _ => 1) (c := 1) (C := 1) (s := s) (a := 0) (CW := 1) one_pos (fun η => by simp)
      (fun η => by simp) le_rfl (by simpa using hs) hh hh1 (foldAdmissible_one (d := d) (h := h))
      (fun η => by rw [one_mul, Real.norm_of_nonneg (by positivity)]) ω).1
    exact h1.congr fun q => Real.norm_of_nonneg (by positivity)
  have hu : Summable fun q : Fin d → ℤ => C * (2 ^ s * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s)) :=
    (hsum.mul_left _).mul_left _
  have hball : ∀ y ∈ Metric.ball ω 1, ∀ q : Fin d → ℤ, (1 + ‖y + (2 * π / h) • intVec q‖) ^ (-s) ≤
      2 ^ s * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) := by
    intro y hy q
    rw [Metric.mem_ball, dist_eq_norm] at hy
    set a := ω + (2 * π / h) • intVec q
    have h1 : ‖a‖ ≤ ‖y + (2 * π / h) • intVec q‖ + 1 := by
      have e : a = (y + (2 * π / h) • intVec q) - (y - ω) := by simp only [a]; abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    have h2 : (1 + ‖a‖) / 2 ≤ 1 + ‖y + (2 * π / h) • intVec q‖ := by
      linarith [norm_nonneg (y + (2 * π / h) • intVec q)]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  have h0 : Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q) :=
    Summable.of_norm_bounded (hsum.mul_left C) fun q => by rw [Real.norm_eq_abs]; exact hgb _
  have hd : ∀ (q : Fin d → ℤ) (x : Fin d → ℝ), x ∈ Metric.ball ω 1 →
      HasFDerivAt (fun x => g (x + (2 * π / h) • intVec q)) (g' (x + (2 * π / h) • intVec q)) x :=
    fun q x _ => (hasFDerivAt_comp_add_right _).2 (hg _)
  have hb : ∀ (q : Fin d → ℤ) (x : Fin d → ℝ), x ∈ Metric.ball ω 1 →
      ‖g' (x + (2 * π / h) • intVec q)‖ ≤ C * (2 ^ s * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s)) :=
    fun q x hx => (hg'b _).trans (mul_le_mul_of_nonneg_left (hball x hx q) hC)
  have hm : ω ∈ Metric.ball ω (1 : ℝ) := Metric.mem_ball_self one_pos
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball ω 1).isPreconnected hd hb hm h0 hm

/-- `Λ_h^ke^{eΛ_h}(1+|η|)^{-s}` is dominated by `B_h(1+|η|)^{-s'}`, `s' > d`. -/
theorem lam_dom_56a {s ε e h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 < ε) (he : 0 ≤ e) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ η : Fin d → ℝ, lamH h η ^ k * Real.exp (e * lamH h η) * (1 + ‖η‖) ^ (-s) ≤
      B * (1 + ‖η‖) ^ (-(s - (k * ε + e))) := by
  set M := 1 + Real.log (1 / h) + 1 / ε
  have hl : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hM : 0 ≤ M := by positivity
  refine ⟨M ^ k * Real.exp (e * (1 + Real.log (1 / h))), by positivity, fun η => ?_⟩
  have hb : 0 < 1 + ‖η‖ := by positivity
  have h0 := one_le_lamH h η
  have h1 : lamH h η ^ k ≤ M ^ k * (1 + ‖η‖) ^ (k * ε) := by
    have := pow_le_pow_left₀ (by linarith) (lamH_le_rpow hh hh1 hε η) k
    rwa [mul_pow, ← Real.rpow_natCast ((1 + ‖η‖) ^ ε), ← Real.rpow_mul hb.le, mul_comm ε] at this
  have h2 : lamH h η ≤ 1 + Real.log (1 / h) + Real.log (1 + ‖η‖) := by
    unfold lamH
    have hl1 : 0 ≤ Real.log (1 + ‖η‖) := Real.log_nonneg (by linarith [norm_nonneg η])
    rw [Real.log_mul hh.ne' hb.ne']
    have hlh : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
    have : |Real.log h + Real.log (1 + ‖η‖)| ≤ Real.log (1 / h) + Real.log (1 + ‖η‖) := by
      rw [hlh] at hl ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have h3 : Real.exp (e * lamH h η) ≤ Real.exp (e * (1 + Real.log (1 / h))) * (1 + ‖η‖) ^ e := by
    rw [Real.rpow_def_of_pos hb, ← Real.exp_add, Real.exp_le_exp]
    calc e * lamH h η ≤ e * (1 + Real.log (1 / h) + Real.log (1 + ‖η‖)) := mul_le_mul_of_nonneg_left h2 he
      _ = _ := by ring
  have e1 : (1 + ‖η‖) ^ (-(s - (k * ε + e))) = (1 + ‖η‖) ^ (k * ε) * (1 + ‖η‖) ^ e * (1 + ‖η‖) ^ (-s) := by
    rw [← Real.rpow_add hb, ← Real.rpow_add hb]; congr 1; ring
  rw [e1]
  calc _ ≤ (M ^ k * (1 + ‖η‖) ^ (k * ε)) * (Real.exp (e * (1 + Real.log (1 / h))) * (1 + ‖η‖) ^ e) * (1 + ‖η‖) ^ (-s) := by
        gcongr
    _ = _ := by ring

/-- The hypotheses on a density `F` relative to the base `f₀`. -/
structure NearBase_56a (f₀ F : (Fin d → ℝ) → ℝ) (c C s C₀ K h e : ℝ) : Prop where
  h_pos : 0 < h
  h_le : h ≤ 1
  e_nonneg : 0 ≤ e
  e_log : e * Real.log (1 / h) ≤ K
  lo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f₀ η
  hi : ∀ η, f₀ η ≤ C * (1 + ‖η‖) ^ (-s)
  pos : ∀ η, 0 < F η
  ratio : ∀ η, |Real.log (F η / f₀ η)| ≤ C₀ + e * lamH h η

set_option maxHeartbeats 1600000 in
theorem fold_core_56a {c C s C₀ K : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs : (d : ℝ) < s) (hK : 0 ≤ K) :
    ∃ C' e₀ : ℝ, 0 < C' ∧ 0 < e₀ ∧ ∀ (f₀ F : (Fin d → ℝ) → ℝ) (h e : ℝ), NearBase_56a f₀ F c C s C₀ K h e → e ≤ e₀ →
      ∀ ω : Fin d → ℝ,
      (0 < foldSum h f₀ ω ∧ C'⁻¹ ≤ foldSum h F ω / foldSum h f₀ ω ∧ foldSum h F ω / foldSum h f₀ ω ≤ C') ∧
      (∀ (V : Type) [NormedAddCommGroup V] (G : (Fin d → ℝ) → V) (k : ℕ) (γ A : ℝ), k ≤ 2 → 0 ≤ γ → 0 ≤ A →
        (∀ η, ‖G η‖ ≤ A * GaussianLean.wEnv γ η * lamH h η ^ k * F η) →
        Summable (fun q : Fin d → ℤ => ‖G (ω + (2 * π / h) • intVec q)‖) ∧
        ‖∑' q : Fin d → ℤ, G (ω + (2 * π / h) • intVec q)‖ ≤
          C' * A * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h f₀ ω) ∧
      (∀ (g : (Fin d → ℝ) → ℝ) (g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (k : ℕ) (γ A : ℝ), k ≤ 2 → 0 ≤ γ → 0 ≤ A →
        (∀ η, HasFDerivAt g (g' η) η) → (∀ η, |g η| ≤ A * GaussianLean.wEnv γ η * lamH h η ^ k * F η) →
        (∀ η, ‖g' η‖ ≤ A * (GaussianLean.wEnv γ η * GaussianLean.wEnv 1 η) * lamH h η ^ k * F η) →
        ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (foldSum h g) D ω ∧
          ‖D‖ ≤ C' * A * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * mEnv h 1 ω) * foldSum h f₀ ω) := by
  set ε := (s - d) / 4
  have hε : 0 < ε := by simp only [ε]; linarith
  have hsd : ∀ k : ℕ, k ≤ 2 → (d : ℝ) < s - (k * ε + ε) := fun k hk => by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have : (k : ℝ) * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right this hε.le
    simp only [ε] at *; linarith
  set cst : ℕ → ℝ := fun k => |foldGenConst c C s (k * ε + ε) ((1 + Real.log (1 + 2 * π) + 1 / ε) ^ k *
    Real.exp (ε * (1 + Real.log (1 + 2 * π)) + K)) d|
  set C1 := (cst 0 + cst 1 + cst 2) * Real.exp C₀
  set C2 := |foldOneConst C s d| / c * Real.exp (C₀ + ε * (1 + Real.log (1 + π)) + K)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hcst : ∀ k ≤ 2, cst k ≤ cst 0 + cst 1 + cst 2 := fun k hk => by
    have h0 : 0 ≤ cst 0 := abs_nonneg _
    have h1 : 0 ≤ cst 1 := abs_nonneg _
    have h2 : 0 ≤ cst 2 := abs_nonneg _
    interval_cases k <;> linarith
  refine ⟨C1 + C2 + 1, ε, by positivity, hε, fun f₀ F h e H hee ω => ?_⟩
  obtain ⟨hh, hh1, he, heK, hlo, hhi, hF, hrat⟩ := H
  have hf0 : ∀ η, 0 < f₀ η := fun η => lt_of_lt_of_le (by positivity) (hlo η)
  -- the general value bound
  have hval : ∀ (V : Type) [NormedAddCommGroup V] (G : (Fin d → ℝ) → V) (k : ℕ) (γ A : ℝ), k ≤ 2 → 0 ≤ γ → 0 ≤ A →
      (∀ η, ‖G η‖ ≤ A * GaussianLean.wEnv γ η * lamH h η ^ k * F η) →
      (∀ η, ‖G η‖ ≤ A * Real.exp C₀ * GaussianLean.wEnv γ η * lamH h η ^ k * Real.exp (e * lamH h η) * f₀ η) ∧
      Summable (fun q : Fin d → ℤ => ‖G (ω + (2 * π / h) • intVec q)‖) ∧
      ‖∑' q : Fin d → ℤ, G (ω + (2 * π / h) • intVec q)‖ ≤
        C1 * A * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h f₀ ω := by
    intro V _ G k γ A hk hγ hA hG
    have hG' : ∀ η, ‖G η‖ ≤ A * Real.exp C₀ * GaussianLean.wEnv γ η * lamH h η ^ k * Real.exp (e * lamH h η) * f₀ η :=
      fun η => by
        have hw : 0 ≤ GaussianLean.wEnv γ η * lamH h η ^ k :=
          mul_nonneg (GaussianLean.wEnv_nonneg _ _) (pow_nonneg (by linarith [one_le_lamH h η]) _)
        have := foldS_hyp_of_logRatio (hF η) (hf0 η) hw hA (hrat η) ((hG η).trans_eq (by ring))
        exact this.trans_eq (by ring)
    obtain ⟨h1, h2⟩ := foldS k hc hlo hhi hγ he hee hε hK (by positivity : 0 ≤ A * Real.exp C₀) (hsd k hk) hh hh1 heK hG' ω
    refine ⟨hG', h1, h2.trans ?_⟩
    have hf0h : 0 ≤ foldSum h f₀ ω := tsum_nonneg fun q => (hf0 _).le
    have hm := mEnv_nonneg h γ ω
    have hL : 0 ≤ LambdaBar h (dualLattice h) ω ^ k := pow_nonneg (by linarith [one_le_LambdaBar h (dualLattice (d := d) h) ω]) _
    have h3 := (le_abs_self _).trans (hcst k hk)
    calc _ ≤ (cst 0 + cst 1 + cst 2) * (A * Real.exp C₀) * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * foldSum h f₀ ω := by
          gcongr
      _ = _ := by simp only [C1]; ring
  obtain ⟨hl1, hu1⟩ := fold_one hc hlo hhi (by linarith : (d : ℝ) < s) hh hh1 ω
  have hf0h : 0 < foldSum h f₀ ω := lt_of_lt_of_le (mul_pos hc (mEnv_pos h s ω)) hl1
  have hbig : ∀ x : ℝ, 0 ≤ x → C1 * x ≤ (C1 + C2 + 1) * x := fun x hx => mul_le_mul_of_nonneg_right (by linarith) hx
  refine ⟨⟨hf0h, ?_, ?_⟩, fun V _ G k γ A hk hγ hA hG => ?_, fun g g' k γ A hk hγ hA hg hgb hg'b => ?_⟩
  · -- lower bound
    obtain ⟨-, hsF, -⟩ := hval ℝ F 0 0 1 (by norm_num) le_rfl zero_le_one
      (fun η => by simp [GaussianLean.wEnv, abs_of_pos (hF η)])
    obtain ⟨p, hp⟩ := exists_rep_cell hh ω
    set ω' := ω - (2 * π / h) • intVec p
    have h1 : F ω' ≤ foldSum h F ω := by
      have hs' : Summable fun q : Fin d → ℤ => F (ω + (2 * π / h) • intVec q) :=
        hsF.congr fun q => Real.norm_of_nonneg (hF _).le
      have h2 := hs'.le_tsum (-p) fun q _ => (hF _).le
      have e1 : ω + (2 * π / h) • intVec (-p) = ω' := by rw [intVec_neg, smul_neg, ← sub_eq_add_neg]
      rwa [e1] at h2
    have h2 : f₀ ω' ≤ Real.exp (C₀ + ε * (1 + Real.log (1 + π)) + K) * F ω' := by
      have h3 := (neg_abs_le _).trans' (neg_le_neg (hrat ω'))
      have h4 : e * lamH h ω' ≤ ε * (1 + Real.log (1 + π)) + K := by
        have h5 := lamH_le_cell hh hh1 hp
        have h6 : 0 ≤ Real.log (1 + π) := Real.log_nonneg (by linarith [pi_pos])
        calc e * lamH h ω' ≤ e * (1 + Real.log (1 + π) + Real.log (1 / h)) := mul_le_mul_of_nonneg_left h5 he
          _ = e * (1 + Real.log (1 + π)) + e * Real.log (1 / h) := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hee (by positivity)) heK
      rw [Real.log_div (hF _).ne' (hf0 _).ne'] at h3
      have h5 : Real.exp (Real.log (f₀ ω')) ≤ Real.exp (C₀ + ε * (1 + Real.log (1 + π)) + K) * Real.exp (Real.log (F ω')) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      rwa [Real.exp_log (hf0 ω'), Real.exp_log (hF ω')] at h5
    have h3 : foldSum h f₀ ω ≤ C2 * foldSum h F ω := by
      have h4 : c * mEnv h s ω ≤ f₀ ω' := by
        rw [mEnv_eq_wEnv_rep hh ω p hp]; exact hlo ω'
      calc foldSum h f₀ ω ≤ |foldOneConst C s d| * mEnv h s ω :=
            hu1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (mEnv_nonneg _ _ _))
        _ = |foldOneConst C s d| / c * (c * mEnv h s ω) := by field_simp
        _ ≤ |foldOneConst C s d| / c * (Real.exp (C₀ + ε * (1 + Real.log (1 + π)) + K) * foldSum h F ω) := by
            exact mul_le_mul_of_nonneg_left (h4.trans (h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)))
              (by positivity)
        _ = _ := by simp only [C2]; ring
    have hFh : 0 < foldSum h F ω := (hF ω').trans_le h1
    rw [inv_le_comm₀ (by positivity) (div_pos hFh hf0h), inv_div, div_le_iff₀ hFh]
    refine h3.trans (mul_le_mul_of_nonneg_right (by linarith) hFh.le)
  · obtain ⟨-, -, h1⟩ := hval ℝ F 0 0 1 (by norm_num) le_rfl zero_le_one
      (fun η => by simp [GaussianLean.wEnv, abs_of_pos (hF η)])
    rw [div_le_iff₀ hf0h]
    have h2 := (le_abs_self _).trans h1
    have h3 : mEnv h 0 ω = 1 := by simp [mEnv]
    rw [h3, pow_zero, mul_one, mul_one, mul_one] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hf0h.le)
  · obtain ⟨-, h1, h2⟩ := hval V G k γ A hk hγ hA hG
    refine ⟨h1, h2.trans ?_⟩
    have hx : 0 ≤ A * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h f₀ ω :=
      mul_nonneg (mul_nonneg hA (mul_nonneg (mEnv_nonneg _ _ _)
        (pow_nonneg (by linarith [one_le_LambdaBar h (dualLattice (d := d) h) ω]) _))) hf0h.le
    have := hbig _ hx
    calc _ = C1 * (A * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h f₀ ω) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · have hw : ∀ η : Fin d → ℝ, GaussianLean.wEnv γ η * GaussianLean.wEnv 1 η = GaussianLean.wEnv (γ + 1) η :=
      fun η => (GaussianLean.wEnv_add γ 1 η).symm
    obtain ⟨hb1, -, -⟩ := hval ℝ g k γ A hk hγ hA hgb
    obtain ⟨hb2, -, hb3⟩ := hval ((Fin d → ℝ) →L[ℝ] ℝ) g' k (γ + 1) A hk (by linarith) hA (fun η => by
      rw [← hw]; exact hg'b η)
    obtain ⟨M, hM, hdom⟩ := lam_dom_56a (d := d) (s := s) hh hh1 hε he k
    have hs' : (d : ℝ) < s - (k * ε + e) := by have := hsd k hk; linarith
    have key : ∀ (γ₁ : ℝ), 0 ≤ γ₁ → ∀ η : Fin d → ℝ, A * Real.exp C₀ * GaussianLean.wEnv γ₁ η * lamH h η ^ k *
        Real.exp (e * lamH h η) * f₀ η ≤ A * Real.exp C₀ * C * M * (1 + ‖η‖) ^ (-(s - (k * ε + e))) := by
      intro γ₁ hγ₁ η
      have h1 : GaussianLean.wEnv γ₁ η ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg η]) (by linarith)
      have h2 : 0 ≤ lamH h η ^ k * Real.exp (e * lamH h η) :=
        mul_nonneg (pow_nonneg (by linarith [one_le_lamH h η]) _) (Real.exp_pos _).le
      calc _ = A * Real.exp C₀ * GaussianLean.wEnv γ₁ η * (lamH h η ^ k * Real.exp (e * lamH h η)) * f₀ η := by ring
        _ ≤ A * Real.exp C₀ * 1 * (lamH h η ^ k * Real.exp (e * lamH h η)) * (C * (1 + ‖η‖) ^ (-s)) := by
            gcongr
            · exact (hf0 η).le
            · exact hhi η
        _ = A * Real.exp C₀ * C * (lamH h η ^ k * Real.exp (e * lamH h η) * (1 + ‖η‖) ^ (-s)) := by ring
        _ ≤ A * Real.exp C₀ * C * (M * (1 + ‖η‖) ^ (-(s - (k * ε + e)))) :=
            mul_le_mul_of_nonneg_left (hdom η) (by positivity)
        _ = _ := by ring
    refine ⟨_, hasFDerivAt_foldSum_all_56a hs' hh hh1 (by positivity) hg (fun η => (hb1 η).trans (key γ hγ η))
      (fun η => (hb2 η).trans (key (γ + 1) (by linarith) η)) ω, hb3.trans ?_⟩
    rw [GaussianLean.mEnv_add]
    have hx : 0 ≤ A * (mEnv h γ ω * mEnv h 1 ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h f₀ ω :=
      mul_nonneg (mul_nonneg hA (mul_nonneg (mul_nonneg (mEnv_nonneg _ _ _) (mEnv_nonneg _ _ _))
        (pow_nonneg (by linarith [one_le_LambdaBar h (dualLattice (d := d) h) ω]) _))) hf0h.le
    have := hbig _ hx
    calc _ = C1 * (A * (mEnv h γ ω * mEnv h 1 ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h f₀ ω) := by ring
      _ ≤ _ := this
      _ = _ := by ring

end MLEJets.Bridge
