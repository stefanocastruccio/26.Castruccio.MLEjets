import MLEJets.GridTaper.Companion5bGec
/-!
# Companion Theorem 5(b): the folded log-weighted basis function (Lemma `gridlambda`, deterministic step)

(companion paper: `supplement_aos_flat.tex`, Section `app:gridbeta`, proof of Lemma `gridlambda`: "folding
`∂_β b_0 = {-2 log|ω| + ℓ_0(ω̂)} b_0 + e_{0,1}` and using `log|k + 2πp/h| = log|k| + log(|u+2πp|/|u|)`, `u = hk`,
the folded symbol is `|k|^{-2β}[-2 log|k|{e_0(û) + |u|^{2β}Ψ_0(u)} + ℓ_0(û)e_0(û) + |u|^{2β}Ψ^L_0(u)]` up to
`O(|k|^{-2β-δ}(1 + log|k|))`".)

Only value-level information is used (the `k = 0` bound of the jet expansion), so the rate is available under the formal
hypotheses.

* `logWeight ℓ0 ω = -2 log|ω| + ℓ_0(ω̂)`; `LNum e0 ℓ0 β u = ℓ_0(û)e_0(û) + |u|^{2β}Ψ^L_0(u)`.
* **`GridModelPaper.fold_logb_approx`**: `|(φ b_0)_h(k) - |k|^{-2β}{-2 log|k| g^{num}_0(hk) + LNum(hk)}| ≤
  C|k|^{-2β-δ}(1 + log|k|)` on `𝒦_N`, `|k| ≥ 1`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d : ℕ}

/-- `φ(ω) = -2 log|ω| + ℓ_0(ω̂)`. -/
def logWeight (ℓ0 : Freq d → ℝ) (ω : Freq d) : ℝ := -2 * Real.log ‖ω‖ + ℓ0 (‖ω‖⁻¹ • ω)

/-- `LNum(u) = ℓ_0(û)e_0(û) + |u|^{2β}Ψ^L_0(u)`. -/
def LNum (e0 ℓ0 : Freq d → ℝ) (β : ℝ) (u : Freq d) : ℝ :=
  ℓ0 (‖u‖⁻¹ • u) * e0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSumL e0 ℓ0 β u

end Microergodic.C5b

namespace Microergodic.GridModelPaper

open CompanionLoc Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

set_option maxHeartbeats 1000000 in
/-- **The folded log-weighted basis function** (value-level jets, with rate). -/
theorem fold_logb_approx {ℓ0 : Freq d → ℝ} {Cℓ : ℝ} (hℓe : ∀ y, ℓ0 (-y) = ℓ0 y)
    (hℓb : ∀ y ∈ sphere (0 : Freq d) 1, |ℓ0 y| ≤ Cℓ) :
    ∃ δ > 0, ∃ C, ∃ h2 > 0, ∀ N, D.h N ≤ h2 → ∀ k ∈ D.K N, 1 ≤ ‖freqPt D.L k‖ →
      |foldE (D.h N) (gE fun ω => logWeight ℓ0 ω * D.b 0 ω) (freqPt D.L k) -
        ‖freqPt D.L k‖ ^ (-(2 * β)) * (-2 * Real.log ‖freqPt D.L k‖ * gNum e β γ 0 (D.h N • freqPt D.L k) +
          LNum (e 0) ℓ0 β (D.h N • freqPt D.L k))| ≤
        C * ‖freqPt D.L k‖ ^ (-(2 * β) - δ) * (1 + Real.log ‖freqPt D.L k‖) := by
  set s := 2 * β
  have hs0 : 0 ≤ s := by linarith [M.beta_nonneg]
  have hsd : (d : ℝ) < s := M.two_beta
  obtain ⟨δ, hδ, Cr, hCr, hr⟩ := M.b_sub_jet 0
  rw [M.gamma_zero, add_zero] at hr
  obtain ⟨E, hE⟩ := M.e_bdd
  set Cl := max Cℓ 0
  have hCl : 0 ≤ Cl := le_max_right _ _
  have hℓb' : ∀ y ∈ sphere (0 : Freq d) 1, |ℓ0 y| ≤ Cl := fun y hy => (hℓb y hy).trans (le_max_left _ _)
  have hc := M.design.c_pos
  have hc1 := M.design.c_lt_one
  set κ := (2 - D.c) * π
  have hκ : 0 < κ := mul_pos (by linarith) Real.pi_pos
  set δ' := δ / 2
  have hδ' : 0 < δ' := by positivity
  set t := s + δ'
  have ht : (d : ℝ) < t := by linarith
  set ε := (s - d) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set t' := s - ε
  have ht' : (d : ℝ) < t' := by simp only [t', ε]; linarith
  -- the weight
  have hφ : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → |logWeight ℓ0 ξ| ≤ 2 * Real.log ‖ξ‖ + Cl := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hl := Real.log_nonneg hξ
    have := hℓb' _ (normalize_mem_sphere hξ0)
    unfold logWeight
    calc |-2 * Real.log ‖ξ‖ + ℓ0 (‖ξ‖⁻¹ • ξ)| ≤ |-2 * Real.log ‖ξ‖| + |ℓ0 (‖ξ‖⁻¹ • ξ)| := abs_add_le _ _
      _ ≤ 2 * Real.log ‖ξ‖ + Cl := by rw [abs_mul, abs_neg, abs_two, abs_of_nonneg hl]; linarith
  have hlogp : ∀ x : ℝ, 1 ≤ x → ∀ a : ℝ, 0 < a → 2 * Real.log x + Cl ≤ (2 / a + Cl) * x ^ a := by
    intro x hx a ha
    have h1 := Real.log_le_rpow_div (by linarith : (0:ℝ) ≤ x) ha
    have h2 : 1 ≤ x ^ a := Real.one_le_rpow hx ha.le
    have : 2 * Real.log x ≤ 2 / a * x ^ a := by
      calc 2 * Real.log x ≤ 2 * (x ^ a / a) := by linarith
        _ = 2 / a * x ^ a := by ring
    nlinarith
  set CH := Cr * (2 / δ' + Cl)
  have hCH : 0 ≤ CH := by positivity
  set CG := |E| * (2 / ε + Cl)
  have hCG : 0 ≤ CG := by positivity
  refine ⟨δ', hδ', Cr * (2 + Cl) + CH * κ ^ (-t) * latticeZeta d t * (D.c * π) ^ t, κ, hκ,
    fun N hN k hk hk1 => ?_⟩
  set h := D.h N
  have hh : 0 < h := M.design.h_pos N
  set k' := freqPt D.L k
  have hk0 : 0 < ‖k'‖ := by linarith
  have hkh : ‖k'‖ ≤ D.c * π / h := M.norm_freq_le hk
  have hsep : ∀ p, p ≠ 0 → κ * ‖latticePt d 1 p‖ / h ≤ ‖k' + latticePt d (2 * π / h) p‖ :=
    fun p hp => sep_ball hh hkh hp
  set L := fun q : Fin d → ℤ => latticePt d (2 * π / h) q
  set u := h • k'
  have hu : ‖u‖ = h * ‖k'‖ := by simp only [u]; rw [norm_smul, Real.norm_of_nonneg hh.le]
  have hu0 : 0 < ‖u‖ := by rw [hu]; positivity
  -- the symbol and its pieces
  set g : Freq d → ℝ := fun ω => logWeight ℓ0 ω * D.b 0 ω
  have hge : ∀ ω, g (-ω) = g ω := by
    intro ω
    simp only [g, logWeight, norm_neg, smul_neg, hℓe, M.basis.even 0]
  have hjet : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖jetTerm (e 0) s ξ‖ ≤ |E| * ‖ξ‖ ^ (-s) := by
    intro ξ hξ
    have hξ0 : 0 < ‖ξ‖ := by linarith
    rw [Real.norm_eq_abs, jetTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    exact mul_le_mul_of_nonneg_right ((hE 0 _ (normalize_mem_sphere (norm_pos_iff.1 hξ0))).trans
      (le_abs_self _)) (Real.rpow_nonneg hξ0.le _)
  have hGb : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖logWeight ℓ0 ξ * jetTerm (e 0) s ξ‖ ≤ CG * ‖ξ‖ ^ (-t') := by
    intro ξ hξ
    have hξ0 : 0 < ‖ξ‖ := by linarith
    rw [norm_mul, Real.norm_eq_abs]
    calc |logWeight ℓ0 ξ| * ‖jetTerm (e 0) s ξ‖ ≤ ((2 / ε + Cl) * ‖ξ‖ ^ ε) * (|E| * ‖ξ‖ ^ (-s)) :=
          mul_le_mul ((hφ ξ hξ).trans (hlogp _ hξ ε hε)) (hjet ξ hξ) (norm_nonneg _) (by positivity)
      _ = CG * (‖ξ‖ ^ ε * ‖ξ‖ ^ (-s)) := by simp only [CG]; ring
      _ = CG * ‖ξ‖ ^ (-t') := by rw [← Real.rpow_add hξ0]; simp only [t', ε]; ring_nf
  have hHb : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ →
      ‖logWeight ℓ0 ξ * (D.b 0 ξ - jetTerm (e 0) s ξ)‖ ≤ CH * ‖ξ‖ ^ (-t) := by
    intro ξ hξ
    have hξ0 : 0 < ‖ξ‖ := by linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |logWeight ℓ0 ξ| * |D.b 0 ξ - jetTerm (e 0) s ξ| ≤ ((2 / δ' + Cl) * ‖ξ‖ ^ δ') * (Cr * ‖ξ‖ ^ (-s - δ)) :=
          mul_le_mul ((hφ ξ hξ).trans (hlogp _ hξ δ' hδ')) (hr ξ hξ) (abs_nonneg _) (by positivity)
      _ = CH * (‖ξ‖ ^ δ' * ‖ξ‖ ^ (-s - δ)) := by simp only [CH]; ring
      _ = CH * ‖ξ‖ ^ (-t) := by rw [← Real.rpow_add hξ0]; simp only [t, δ']; ring_nf
  obtain ⟨hJs, -⟩ := alias_tail_le (E := ℝ) hsd (abs_nonneg E) hjet hκ hh hN k' hsep
  obtain ⟨hGs, -⟩ := alias_tail_le (E := ℝ) ht' hCG hGb hκ hh hN k' hsep
  obtain ⟨hHs, hHbd⟩ := alias_tail_le (E := ℝ) ht hCH hHb hκ hh hN k' hsep
  set Jq := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else jetTerm (e 0) s (k' + L q)
  set G := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else logWeight ℓ0 (k' + L q) * jetTerm (e 0) s (k' + L q)
  set H := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else
    logWeight ℓ0 (k' + L q) * (D.b 0 (k' + L q) - jetTerm (e 0) s (k' + L q))
  have hJs' : Summable Jq := hJs.of_norm
  have hGs' : Summable G := hGs.of_norm
  have hHs' : Summable H := hHs.of_norm
  have hI : Summable fun q : Fin d → ℤ => if q = 0 then g k' else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq]
  have hterm : ∀ q, gE g (WithLp.ofLp k' + (2 * π / h) • intVec q) =
      (if q = 0 then g k' else 0) + G q + H q := by
    intro q
    rw [gE_of_even hge, toLp_fold]
    by_cases hq : q = 0
    · subst hq
      have : latticePt d (2 * π / h) (0 : Fin d → ℤ) = 0 := by ext i; simp
      simp [G, H, L, this]
    · simp only [G, H, g, ite_eq_right hq]; ring
  have hfold : foldE h (gE g) k' = g k' + ∑' q, G q + ∑' q, H q := by
    simp only [foldE, foldSum]
    rw [tsum_congr hterm, (hI.add hGs').tsum_add hHs', hI.tsum_add hGs', tsum_ite_eq]
  -- the aliases in the `u`-variable
  set v : (Fin d → ℤ) → Freq d := fun q => u + latticePt d (2 * π) q
  have hkv : ∀ q, k' + L q = h⁻¹ • v q := by
    intro q
    simp only [v, u, L]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
      show 2 * π / h = h⁻¹ * (2 * π) by ring, latticePt_mul_smul]
  have hv0 : ∀ q, q ≠ 0 → 0 < ‖v q‖ := by
    intro q hq
    have := hsep q hq
    rw [hkv q, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)] at this
    have h1 : 0 < κ * ‖latticePt d 1 q‖ / h := by
      have := one_le_norm_latticePt hq; positivity
    have h2 : 0 < h⁻¹ * ‖v q‖ := lt_of_lt_of_le h1 this
    exact pos_of_mul_pos_right h2 (inv_nonneg.2 hh.le)
  set T := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else e 0 (‖v q‖⁻¹ • v q) * ‖v q‖ ^ (-s)
  set TL := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else
    (ℓ0 (‖v q‖⁻¹ • v q) - 2 * Real.log (‖v q‖ / ‖u‖)) * e 0 (‖v q‖⁻¹ • v q) * ‖v q‖ ^ (-s)
  have hJT : ∀ q, Jq q = h ^ s * T q := by
    intro q
    by_cases hq : q = 0
    · simp [Jq, T, hq]
    · simp only [Jq, T, ite_eq_right hq]; rw [hkv q, jetTerm_inv_smul s hh]; rfl
  have hGT : ∀ q, G q = h ^ s * TL q - 2 * Real.log ‖k'‖ * (h ^ s * T q) := by
    intro q
    by_cases hq : q = 0
    · simp [G, TL, T, hq]
    · simp only [G, TL, T, ite_eq_right hq]
      have hvq := hv0 q hq
      have hn : ‖h⁻¹ • v q‖ = h⁻¹ * ‖v q‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
      have hdir : ‖h⁻¹ • v q‖⁻¹ • (h⁻¹ • v q) = ‖v q‖⁻¹ • v q := by
        rw [hn, smul_smul]; congr 1; field_simp
      have hlog : Real.log (h⁻¹ * ‖v q‖) = Real.log (‖v q‖ / ‖u‖) + Real.log ‖k'‖ := by
        rw [← Real.log_mul (by positivity) hk0.ne', hu]; congr 1; field_simp
      rw [hkv q, jetTerm_inv_smul s hh]
      unfold logWeight jetTerm
      rw [hdir, hn, hlog]
      ring
  have hTs : Summable T := by
    have := hJs'.mul_left (h ^ s)⁻¹
    refine this.congr fun q => ?_
    rw [hJT q, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hh s).ne', one_mul]
  have hTLs : Summable TL := by
    have := (hGs'.add ((hTs.mul_left (h ^ s)).mul_left (2 * Real.log ‖k'‖))).mul_left (h ^ s)⁻¹
    refine this.congr fun q => ?_
    rw [hGT q]; field_simp; ring
  have hsumG : ∑' q, G q = h ^ s * ∑' q, TL q - 2 * Real.log ‖k'‖ * (h ^ s * ∑' q, T q) := by
    rw [tsum_congr hGT, (hTLs.mul_left _).tsum_sub ((hTs.mul_left _).mul_left _), tsum_mul_left,
      tsum_mul_left, tsum_mul_left]
  have hTsum : ∑' q, T q = aliasSum (e 0) s u := by
    unfold aliasSum
    have := tsum_subtype ({p : Fin d → ℤ | p ≠ 0})
      (fun p => e 0 (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) *
        ‖u + latticePt d (2 * π) p‖ ^ (-s))
    refine Eq.trans ?_ this.symm
    congr 1; funext q
    by_cases hq : q = 0 <;> simp [T, v, hq, Set.indicator_apply]
  have hTLsum : ∑' q, TL q = aliasSumL (e 0) ℓ0 β u := by
    unfold aliasSumL yP
    have := tsum_subtype ({p : Fin d → ℤ | p ≠ 0})
      (fun p => (ℓ0 (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) -
        2 * Real.log (‖u + latticePt d (2 * π) p‖ / ‖u‖)) *
        e 0 (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) *
        ‖u + latticePt d (2 * π) p‖ ^ (-(2 * β)))
    refine Eq.trans ?_ this.symm
    congr 1; funext q
    by_cases hq : q = 0 <;> simp [TL, v, hq, Set.indicator_apply, s]
  -- the model term
  have hdir0 : ‖u‖⁻¹ • u = ‖k'‖⁻¹ • k' := by
    simp only [u]; rw [hu, smul_smul, mul_inv, mul_comm h⁻¹ ‖k'‖⁻¹, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one]
  have hpow : ‖k'‖ ^ (-s) * ‖u‖ ^ s = h ^ s := by
    rw [hu, Real.mul_rpow hh.le hk0.le, Real.rpow_neg hk0.le]
    field_simp
  have hgNum : gNum e β γ 0 u = e 0 (‖k'‖⁻¹ • k') + ‖u‖ ^ s * aliasSum (e 0) s u := by
    simp only [gNum, M.gamma_zero, add_zero, hdir0]; rfl
  have hmodel : ‖k'‖ ^ (-s) * (-2 * Real.log ‖k'‖ * gNum e β γ 0 u + LNum (e 0) ℓ0 β u) =
      logWeight ℓ0 k' * jetTerm (e 0) s k' +
        (h ^ s * aliasSumL (e 0) ℓ0 β u - 2 * Real.log ‖k'‖ * (h ^ s * aliasSum (e 0) s u)) := by
    rw [hgNum]
    simp only [LNum, logWeight, jetTerm, hdir0]
    rw [← hpow]; ring
  change |foldE h (gE g) k' - ‖k'‖ ^ (-s) * (-2 * Real.log ‖k'‖ * gNum e β γ 0 u + LNum (e 0) ℓ0 β u)| ≤ _
  rw [hmodel, hfold, hsumG, hTsum, hTLsum]
  have e2 : g k' + (h ^ s * aliasSumL (e 0) ℓ0 β u - 2 * Real.log ‖k'‖ * (h ^ s * aliasSum (e 0) s u)) +
      ∑' q, H q - (logWeight ℓ0 k' * jetTerm (e 0) s k' +
        (h ^ s * aliasSumL (e 0) ℓ0 β u - 2 * Real.log ‖k'‖ * (h ^ s * aliasSum (e 0) s u))) =
      logWeight ℓ0 k' * (D.b 0 k' - jetTerm (e 0) s k') + ∑' q, H q := by simp only [g]; ring
  rw [e2]
  have hhs : h ^ t ≤ (D.c * π) ^ t * ‖k'‖ ^ (-t) := by
    have h1 : h ≤ D.c * π / ‖k'‖ := by rw [le_div_iff₀ hk0]; rwa [le_div_iff₀ hh, mul_comm] at hkh
    calc h ^ t ≤ (D.c * π / ‖k'‖) ^ t := Real.rpow_le_rpow hh.le h1 (by linarith)
      _ = _ := by rw [Real.div_rpow (by positivity) hk0.le, Real.rpow_neg hk0.le, div_eq_mul_inv]
  have hHb' : |∑' q, H q| ≤ CH * κ ^ (-t) * latticeZeta d t * h ^ t := by
    rw [← Real.norm_eq_abs]; exact hHbd
  have hz := latticeZeta_nonneg (d := d) t
  have hl0 : 0 ≤ Real.log ‖k'‖ := Real.log_nonneg hk1
  have hxt : ‖k'‖ ^ (-t) = ‖k'‖ ^ (-s - δ') := by congr 1; simp only [t]; ring
  have hxδ : ‖k'‖ ^ (-s - δ) ≤ ‖k'‖ ^ (-s - δ') :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by simp only [δ']; linarith)
  have hp0 : 0 ≤ ‖k'‖ ^ (-s - δ') := Real.rpow_nonneg hk0.le _
  have hA1 : |logWeight ℓ0 k' * (D.b 0 k' - jetTerm (e 0) s k')| ≤
      Cr * (2 + Cl) * ‖k'‖ ^ (-s - δ') * (1 + Real.log ‖k'‖) := by
    rw [abs_mul]
    have hφk := hφ k' hk1
    have hrk := hr k' hk1
    have h1 : 2 * Real.log ‖k'‖ + Cl ≤ (2 + Cl) * (1 + Real.log ‖k'‖) := by nlinarith
    calc |logWeight ℓ0 k'| * |D.b 0 k' - jetTerm (e 0) s k'| ≤
          ((2 + Cl) * (1 + Real.log ‖k'‖)) * (Cr * ‖k'‖ ^ (-s - δ')) :=
          mul_le_mul (hφk.trans h1) (hrk.trans (mul_le_mul_of_nonneg_left hxδ hCr)) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hA2 : |∑' q, H q| ≤ CH * κ ^ (-t) * latticeZeta d t * (D.c * π) ^ t * ‖k'‖ ^ (-s - δ') *
      (1 + Real.log ‖k'‖) := by
    refine hHb'.trans ?_
    have hK : 0 ≤ CH * κ ^ (-t) * latticeZeta d t := by positivity
    calc CH * κ ^ (-t) * latticeZeta d t * h ^ t ≤ CH * κ ^ (-t) * latticeZeta d t * ((D.c * π) ^ t * ‖k'‖ ^ (-t)) :=
          mul_le_mul_of_nonneg_left hhs hK
      _ = CH * κ ^ (-t) * latticeZeta d t * (D.c * π) ^ t * ‖k'‖ ^ (-s - δ') * 1 := by rw [hxt]; ring
      _ ≤ _ := by
          have : 0 ≤ CH * κ ^ (-t) * latticeZeta d t * (D.c * π) ^ t * ‖k'‖ ^ (-s - δ') := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) this
  calc _ ≤ |logWeight ℓ0 k' * (D.b 0 k' - jetTerm (e 0) s k')| + |∑' q, H q| := abs_add_le _ _
    _ ≤ _ := by
        have := add_le_add hA1 hA2
        refine this.trans (le_of_eq ?_)
        ring

/-- **The folded log-ratio**: `(φb_0)_h(k)/(b_0)_h(k) = -2 log|k| + L_c(hk) + O(|k|^{-δ}(1 + log|k|))` for `|k| ≥ ρ₀`. -/
theorem foldRatio_approx {ℓ0 : Freq d → ℝ} (hℓe : ∀ y, ℓ0 (-y) = ℓ0 y) (hℓc : ContinuousOn ℓ0 (sphere 0 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C ρ₀ : ℝ, ∃ h2 > 0, ∀ N, D.h N ≤ h2 → ∀ k ∈ D.K N, ρ₀ ≤ ‖freqPt D.L k‖ →
      |foldE (D.h N) (gE fun ω => logWeight ℓ0 ω * D.b 0 ω) (freqPt D.L k) /
          foldE (D.h N) (gE (D.b 0)) (freqPt D.L k) -
        (-2 * Real.log ‖freqPt D.L k‖ + Lc (e 0) ℓ0 β (D.h N • freqPt D.L k))| ≤
        C * ‖freqPt D.L k‖ ^ (-δ) * (1 + Real.log ‖freqPt D.L k‖) := by
  obtain ⟨Kℓ, hKℓ⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn hℓc
  obtain ⟨δ₁, hδ₁, C₁, h₁, hh₁, H1⟩ := M.fold_logb_approx (Cℓ := Kℓ) hℓe (fun y hy => by
    have := hKℓ y hy; rwa [Real.norm_eq_abs] at this)
  obtain ⟨δ₂, hδ₂, C₂, h₂, hh₂, H2⟩ := M.fold_b_approx 0
  have H := M.gcHyp
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  obtain ⟨CL, hCL⟩ := GcHyp'.Lc_bdd H hℓc
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set C₂' := |C₂|
  obtain ⟨ρ₁, hρ₁, Hρ⟩ := exists_rpow_neg_le hδ₂ (by positivity : 0 < m / (2 * (C₂' + 1)))
  refine ⟨δ, hδ, 2 / m * (|C₁| + (2 + |CL|) * C₂'), ρ₁, min h₁ h₂, lt_min hh₁ hh₂,
    fun N hN k hk hkρ => ?_⟩
  set h := D.h N
  have hh : 0 < h := M.design.h_pos N
  set k' := freqPt D.L k
  set x := ‖k'‖
  have hx1 : 1 ≤ x := hρ₁.trans hkρ
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  set u := h • k'
  have hu : ‖u‖ = h * x := by simp only [u, x]; rw [norm_smul, Real.norm_of_nonneg hh.le]
  have hupunc : u ∈ puncBall d (D.c * π) := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hu]
      have := M.norm_freq_le hk
      rw [le_div_iff₀ hh] at this; linarith
    · simp only [Set.mem_singleton_iff, u]
      exact smul_ne_zero hh.ne' (norm_pos_iff.1 hx0)
  set X0 := gNum e β γ 0 u
  have hX0 : X0 = e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u := by
    simp only [X0, gNum, M.gamma_zero, add_zero]
  have hmX : m ≤ X0 := by rw [hX0]; exact hden u hupunc
  have hLc : Lc (e 0) ℓ0 β u = LNum (e 0) ℓ0 β u / X0 := by
    rw [hX0]; rfl
  set Y0 := -2 * Real.log x * X0 + LNum (e 0) ℓ0 β u
  set F1 := foldE h (gE fun ω => logWeight ℓ0 ω * D.b 0 ω) k'
  set F0 := foldE h (gE (D.b 0)) k'
  set P := x ^ (-(2 * β))
  have hP : 0 < P := Real.rpow_pos_of_pos hx0 _
  have A1 := H1 N (hN.trans (min_le_left _ _)) k hk hx1
  have A2 := H2 N (hN.trans (min_le_right _ _)) k hk hx1
  rw [M.gamma_zero, add_zero] at A2
  change |F1 - P * Y0| ≤ C₁ * x ^ (-(2 * β) - δ₁) * (1 + Real.log x) at A1
  change |F0 - P * X0| ≤ C₂ * x ^ (-(2 * β) - δ₂) at A2
  have hPm : ∀ a, x ^ (-(2 * β) - a) = P * x ^ (-a) := fun a => by
    simp only [P]; rw [← Real.rpow_add hx0]; ring_nf
  rw [hPm] at A1 A2
  set e₁ := F1 / P - Y0
  set e₂ := F0 / P - X0
  have hF1 : F1 = P * (Y0 + e₁) := by simp only [e₁]; field_simp; ring
  have hF0 : F0 = P * (X0 + e₂) := by simp only [e₂]; field_simp; ring
  have he₁ : |e₁| ≤ |C₁| * x ^ (-δ₁) * (1 + Real.log x) := by
    have : |e₁| = |F1 - P * Y0| / P := by
      rw [hF1]; rw [show P * (Y0 + e₁) - P * Y0 = P * e₁ by ring, abs_mul, abs_of_pos hP]; field_simp
    rw [this, div_le_iff₀ hP]
    refine A1.trans ?_
    have : 0 ≤ x ^ (-δ₁) * (1 + Real.log x) := by positivity
    calc C₁ * (P * x ^ (-δ₁)) * (1 + Real.log x) = C₁ * (x ^ (-δ₁) * (1 + Real.log x)) * P := by ring
      _ ≤ |C₁| * (x ^ (-δ₁) * (1 + Real.log x)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) this) hP.le
      _ = _ := by ring
  have he₂ : |e₂| ≤ C₂' * x ^ (-δ₂) := by
    have : |e₂| = |F0 - P * X0| / P := by
      rw [hF0]; rw [show P * (X0 + e₂) - P * X0 = P * e₂ by ring, abs_mul, abs_of_pos hP]; field_simp
    rw [this, div_le_iff₀ hP]
    refine A2.trans ?_
    calc C₂ * (P * x ^ (-δ₂)) = C₂ * x ^ (-δ₂) * P := by ring
      _ ≤ C₂' * x ^ (-δ₂) * P := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hP.le
  have he₂s : |e₂| ≤ m / 2 := by
    refine he₂.trans ?_
    have := Hρ x hkρ
    calc C₂' * x ^ (-δ₂) ≤ (C₂' + 1) * (m / (2 * (C₂' + 1))) :=
          mul_le_mul (by linarith) this (by positivity) (by positivity)
      _ = m / 2 := by have : C₂' + 1 ≠ 0 := by positivity
                      field_simp
  have hden2 : m / 2 ≤ X0 + e₂ := by have := (abs_le.1 he₂s).1; linarith
  have hT0 : |LNum (e 0) ℓ0 β u / X0| ≤ |CL| := by
    rw [← hLc]; exact (hCL u hupunc).trans (le_abs_self _)
  have hxδ₁ : x ^ (-δ₁) ≤ x ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by simp only [δ]; linarith [min_le_left δ₁ δ₂])
  have hxδ₂ : x ^ (-δ₂) ≤ x ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by simp only [δ]; linarith [min_le_right δ₁ δ₂])
  rw [hF1, hF0, mul_div_mul_left _ _ hP.ne', hLc]
  have hX0p : 0 < X0 := lt_of_lt_of_le hm hmX
  have key : (Y0 + e₁) / (X0 + e₂) - (-2 * Real.log x + LNum (e 0) ℓ0 β u / X0) =
      (e₁ - (-2 * Real.log x + LNum (e 0) ℓ0 β u / X0) * e₂) / (X0 + e₂) := by
    have : X0 + e₂ ≠ 0 := by linarith
    field_simp
    simp only [Y0]; ring
  rw [key, abs_div, abs_of_pos (by linarith : 0 < X0 + e₂), div_le_iff₀ (by linarith : 0 < X0 + e₂)]
  have hT : |-2 * Real.log x + LNum (e 0) ℓ0 β u / X0| ≤ (2 + |CL|) * (1 + Real.log x) := by
    calc _ ≤ |-2 * Real.log x| + |LNum (e 0) ℓ0 β u / X0| := abs_add_le _ _
      _ ≤ 2 * Real.log x + |CL| := by rw [abs_mul, abs_neg, abs_two, abs_of_nonneg hl0]; linarith
      _ ≤ _ := by nlinarith [abs_nonneg CL]
  have hnum : |e₁ - (-2 * Real.log x + LNum (e 0) ℓ0 β u / X0) * e₂| ≤
      (|C₁| + (2 + |CL|) * C₂') * x ^ (-δ) * (1 + Real.log x) := by
    have h1 : |e₁| ≤ |C₁| * x ^ (-δ) * (1 + Real.log x) :=
      he₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxδ₁ (abs_nonneg _)) (by linarith))
    have h2 : |(-2 * Real.log x + LNum (e 0) ℓ0 β u / X0) * e₂| ≤
        (2 + |CL|) * C₂' * x ^ (-δ) * (1 + Real.log x) := by
      rw [abs_mul]
      calc _ ≤ ((2 + |CL|) * (1 + Real.log x)) * (C₂' * x ^ (-δ)) :=
            mul_le_mul hT (he₂.trans (mul_le_mul_of_nonneg_left hxδ₂ (abs_nonneg _))) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc _ ≤ |e₁| + |(-2 * Real.log x + LNum (e 0) ℓ0 β u / X0) * e₂| := abs_sub _ _
      _ ≤ _ := by have := add_le_add h1 h2; linarith
  calc _ ≤ (|C₁| + (2 + |CL|) * C₂') * x ^ (-δ) * (1 + Real.log x) := hnum
    _ = 2 / m * (|C₁| + (2 + |CL|) * C₂') * x ^ (-δ) * (1 + Real.log x) * (m / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden2 (by positivity)

end Microergodic.GridModelPaper
