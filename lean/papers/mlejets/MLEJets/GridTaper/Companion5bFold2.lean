import MLEJets.GridTaper.Companion5bTaper2
/-!
# Companion Theorem 5(b): the folded leading basis function with an explicit rate

(companion paper: `supplement_aos_flat.tex`, proof of Lemma `gridpilot`:
`v^h_k = ‖χ̂‖²|k|^{-2β}{c_0(k̂) + |u|^{2β}Ψ^c_0(u)}{1 + O(|k|^{-min(γ_1,2)})}`.)

* `fold_b_approx_of`: `fold_b_approx` with the jet remainder rate `δ` given (any `δ > 0` with
  `|b_j - e_j(ω̂)|ω|^{-2β-γ_j}| ≤ C|ω|^{-2β-γ_j-δ}`), so the rate of the fold is that `δ`.
-/

open MeasureTheory Filter GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson Metric
open scoped Real Topology RealInnerProductSpace

noncomputable section
set_option linter.unusedSectionVars false

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **The folded basis function, with the rate of the jet remainder** (`fold_b_approx` with explicit `δ`):
`|b_{j,h}(k) - |k|^{-2β-γ_j}(e_j(k̂) + |hk|^{2β+γ_j}Ψ_j(hk))| ≤ C|k|^{-2β-γ_j-δ}` on `𝒦_N`, `|k| ≥ 1`. -/
theorem fold_b_approx_of (j : Fin (J + 1)) {δ Cr : ℝ} (hδ : 0 < δ) (hCr : 0 ≤ Cr)
    (hr : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |D.b j ω - jetTerm (e j) (2 * β + γ j) ω| ≤ Cr * ‖ω‖ ^ (-(2 * β + γ j) - δ)) :
    ∃ C, ∃ h2 > 0, ∀ N, D.h N ≤ h2 → ∀ k ∈ D.K N,
    1 ≤ ‖freqPt D.L k‖ →
    |foldE (D.h N) (gE (D.b j)) (freqPt D.L k) -
      ‖freqPt D.L k‖ ^ (-(2 * β + γ j)) * gNum e β γ j (D.h N • freqPt D.L k)| ≤
      C * ‖freqPt D.L k‖ ^ (-(2 * β + γ j) - δ) := by
  set s := 2 * β + γ j
  have hs0 : 0 ≤ s := by linarith [M.beta_nonneg, M.gamma_nonneg j]
  have hsd : (d : ℝ) < s := by linarith [M.two_beta, M.gamma_nonneg j]
  obtain ⟨E, hE⟩ := M.e_bdd
  have hc := M.design.c_pos
  have hc1 := M.design.c_lt_one
  set κ := (2 - D.c) * π
  have hκ : 0 < κ := mul_pos (by linarith) Real.pi_pos
  set t := s + δ
  have ht : (d : ℝ) < t := by linarith
  refine ⟨Cr + Cr * κ ^ (-t) * latticeZeta d t * (D.c * π) ^ t, κ, hκ, fun N hN k hk hk1 => ?_⟩
  set h := D.h N
  have hh : 0 < h := M.design.h_pos N
  set k' := freqPt D.L k
  have hk0 : 0 < ‖k'‖ := by linarith
  have hkh : ‖k'‖ ≤ D.c * π / h := M.norm_freq_le hk
  have hsep : ∀ p, p ≠ 0 → κ * ‖latticePt d 1 p‖ / h ≤ ‖k' + latticePt d (2 * π / h) p‖ :=
    fun p hp => sep_ball hh hkh hp
  set L := fun q : Fin d → ℤ => latticePt d (2 * π / h) q
  -- the jet and remainder tails
  have hjet : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖jetTerm (e j) s ξ‖ ≤ |E| * ‖ξ‖ ^ (-s) := by
    intro ξ hξ
    have hξ0 : 0 < ‖ξ‖ := by linarith
    rw [Real.norm_eq_abs, jetTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    exact mul_le_mul_of_nonneg_right ((hE j _ (normalize_mem_sphere (norm_pos_iff.1 hξ0))).trans
      (le_abs_self _)) (Real.rpow_nonneg hξ0.le _)
  have hrem : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖D.b j ξ - jetTerm (e j) s ξ‖ ≤ Cr * ‖ξ‖ ^ (-t) := by
    intro ξ hξ; rw [Real.norm_eq_abs, show -t = -s - δ by ring]; exact hr ξ hξ
  obtain ⟨hGs, -⟩ := alias_tail_le (E := ℝ) hsd (abs_nonneg E) hjet hκ hh hN k' hsep
  obtain ⟨hHs, hHb⟩ := alias_tail_le (E := ℝ) ht hCr hrem hκ hh hN k' hsep
  set G := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else jetTerm (e j) s (k' + L q)
  set H := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else D.b j (k' + L q) - jetTerm (e j) s (k' + L q)
  have hGs' : Summable G := hGs.of_norm
  have hHs' : Summable H := hHs.of_norm
  have hI : Summable fun q : Fin d → ℤ => if q = 0 then D.b j k' else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq]
  have hterm : ∀ q, gE (D.b j) (WithLp.ofLp k' + (2 * π / h) • intVec q) =
      (if q = 0 then D.b j k' else 0) + G q + H q := by
    intro q
    rw [gE_of_even (M.basis.even j), toLp_fold]
    by_cases hq : q = 0
    · subst hq
      have : latticePt d (2 * π / h) (0 : Fin d → ℤ) = 0 := by ext i; simp
      simp [G, H, L, this]
    · simp only [G, H, ite_eq_right hq]; ring
  have hfold : foldE h (gE (D.b j)) k' = D.b j k' + ∑' q, G q + ∑' q, H q := by
    simp only [foldE, foldSum]
    rw [tsum_congr hterm, (hI.add hGs').tsum_add hHs', hI.tsum_add hGs', tsum_ite_eq]
  -- the jet aliases are `h^s Ψ_j(hk)`
  have hGΨ : ∑' q, G q = h ^ s * aliasSum (e j) s (h • k') := by
    have e1 : ∀ q, G q = h ^ s * (if q = 0 then 0 else jetTerm (e j) s (h • k' + latticePt d (2 * π) q)) := by
      intro q
      by_cases hq : q = 0
      · simp [G, hq]
      · simp only [G, ite_eq_right hq]
        have : k' + L q = h⁻¹ • (h • k' + latticePt d (2 * π) q) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
          congr 1
          simp only [L]
          rw [show 2 * π / h = h⁻¹ * (2 * π) by ring, latticePt_mul_smul]
        rw [this, jetTerm_inv_smul s hh]
    rw [tsum_congr e1, tsum_mul_left]
    congr 1
    unfold aliasSum
    have := tsum_subtype ({p : Fin d → ℤ | p ≠ 0})
      (fun p => jetTerm (e j) s (h • k' + latticePt d (2 * π) p))
    simp only [jetTerm] at this ⊢
    refine Eq.trans ?_ this.symm
    congr 1; funext q
    by_cases hq : q = 0 <;> simp [hq, Set.indicator_apply]
  -- the model term
  have hmodel : ‖k'‖ ^ (-s) * gNum e β γ j (h • k') = jetTerm (e j) s k' + h ^ s * aliasSum (e j) s (h • k') := by
    have hn : ‖h • k'‖ = h * ‖k'‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
    have hdir : ‖h • k'‖⁻¹ • (h • k') = ‖k'‖⁻¹ • k' := by
      rw [hn, smul_smul, mul_inv, mul_comm h⁻¹ ‖k'‖⁻¹, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one]
    have hpow : ‖k'‖ ^ (-s) * (h * ‖k'‖) ^ s = h ^ s := by
      rw [Real.mul_rpow hh.le hk0.le, Real.rpow_neg hk0.le]
      field_simp
    simp only [gNum, jetTerm]
    rw [hdir, hn, mul_add, ← mul_assoc, hpow]
    ring
  rw [hmodel, hfold]
  have hhs : h ^ t ≤ (D.c * π) ^ t * ‖k'‖ ^ (-t) := by
    have h1 : h ≤ D.c * π / ‖k'‖ := by rw [le_div_iff₀ hk0]; rwa [le_div_iff₀ hh, mul_comm] at hkh
    calc h ^ t ≤ (D.c * π / ‖k'‖) ^ t := Real.rpow_le_rpow hh.le h1 (by linarith)
      _ = _ := by rw [Real.div_rpow (by positivity) hk0.le, Real.rpow_neg hk0.le, div_eq_mul_inv]
  have hrk := hr k' hk1
  have hHb' : |∑' q, H q| ≤ Cr * κ ^ (-t) * latticeZeta d t * h ^ t := by
    rw [← Real.norm_eq_abs]; exact hHb
  have e2 : D.b j k' + ∑' q, G q + ∑' q, H q - (jetTerm (e j) s k' + h ^ s * aliasSum (e j) s (h • k')) =
      (D.b j k' - jetTerm (e j) s k') + ∑' q, H q := by rw [hGΨ]; ring
  rw [e2, show -s - δ = -t by ring]
  rw [show -s - δ = -t by ring] at hrk
  have hz := latticeZeta_nonneg (d := d) t
  calc _ ≤ |D.b j k' - jetTerm (e j) s k'| + |∑' q, H q| := abs_add_le _ _
    _ ≤ Cr * ‖k'‖ ^ (-t) + Cr * κ ^ (-t) * latticeZeta d t * ((D.c * π) ^ t * ‖k'‖ ^ (-t)) :=
        add_le_add hrk (hHb'.trans (mul_le_mul_of_nonneg_left hhs (by positivity)))
    _ = _ := by ring

/-- **The basis functions are their leading jet up to a given order** (`b_sub_jet` with the order `δ` given:
any `δ > 0` with `γ_j + δ ≤ γ_i` for `i > j` and `δ ≤ γ_{J+1} - γ_j`). -/
theorem b_sub_jet_of (j : Fin (J + 1)) {δ : ℝ} (hδ : 0 < δ) (hδ1i : ∀ i, j < i → γ j + δ ≤ γ i)
    (hδR : δ ≤ γR - γ j) : ∃ C ≥ 0, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    |D.b j ω - jetTerm (e j) (2 * β + γ j) ω| ≤ C * ‖ω‖ ^ (-(2 * β + γ j) - δ) := by
  classical
  obtain ⟨T, C, hTd, hTlow, hexp⟩ := M.basis.expansion
  obtain ⟨E, hE⟩ := M.e_bdd
  refine ⟨|C| + ∑ i, |T j i| * |E|, by positivity, fun ω hω => ?_⟩
  have h0 : 0 < ‖ω‖ := by linarith
  have hsph := normalize_mem_sphere (norm_pos_iff.1 h0)
  have hrem := hexp j 0 (by norm_num) ω hω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at hrem
  set P : Fin (J + 1) → ℝ := fun i => T j i * jetTerm (e i) (2 * β + γ i) ω
  have hsplit : ∀ i, P i = (if i = j then jetTerm (e j) (2 * β + γ j) ω else 0) + (if i = j then 0 else P i) := by
    intro i; split_ifs with h
    · subst h; simp only [P, hTd]; ring
    · ring
  have hsum : ∑ i, P i = jetTerm (e j) (2 * β + γ j) ω + ∑ i, (if i = j then 0 else P i) := by
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
      ite_eq_left (Finset.mem_univ _)]
  have hX : 0 ≤ ‖ω‖ ^ (-(2 * β + γ j) - δ) := Real.rpow_nonneg h0.le _
  have hoff : |∑ i, (if i = j then 0 else P i)| ≤ (∑ i, |T j i| * |E|) * ‖ω‖ ^ (-(2 * β + γ j) - δ) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs with hij
    · simp only [abs_zero]; positivity
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [P, hTlow i j hlt, zero_mul, abs_zero]; positivity
    simp only [P, jetTerm]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((hE i _ hsph).trans (le_abs_self _))
      (Real.rpow_le_rpow_of_exponent_le hω ?_) (Real.rpow_nonneg h0.le _) (abs_nonneg _)) (abs_nonneg _)
    have := hδ1i i hgt
    linarith
  have hr2 : |C| * ‖ω‖ ^ (-(2 * β + γR)) ≤ |C| * ‖ω‖ ^ (-(2 * β + γ j) - δ) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hω ?_) (abs_nonneg _)
    have : δ ≤ γR - γ j := hδR
    linarith
  have e1 : D.b j ω - jetTerm (e j) (2 * β + γ j) ω =
      (D.b j ω - ∑ i, P i) + ∑ i, (if i = j then 0 else P i) := by rw [hsum]; ring
  rw [e1]
  calc _ ≤ |D.b j ω - ∑ i, P i| + |∑ i, (if i = j then 0 else P i)| := abs_add_le _ _
    _ ≤ |C| * ‖ω‖ ^ (-(2 * β + γ j) - δ) + (∑ i, |T j i| * |E|) * ‖ω‖ ^ (-(2 * β + γ j) - δ) := by
        refine add_le_add (le_trans ?_ hr2) hoff
        exact hrem.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg h0.le _))
    _ = _ := by ring

end Microergodic.GridModelPaper
