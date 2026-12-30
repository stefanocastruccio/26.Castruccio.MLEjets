import MLEJets.GridTaper.Companion5bFactorsE
import MLEJets.GridTaper.Companion5bConjW
/-!
# Companion Theorem 5(b): Step 2, completion and conjugate terms, for the extended regressors

* `diagE_last_lower`: `D^e_{N,ββ} ≥ κ h^{-d}` eventually (conclusion (2), `thm5b'_diag`);
* `lam_sq_le`: `λ^h_N(k)² ≤ C (R_N/|k|)^{d/2}` eventually on `𝒦_N` (`lamErr_eta`, `profB_props`);
* **`bad_lam_tendsto`**: `∑_{|k|<ρ or k ∈ layer} λ^h_N(k)²/D^e_{N,ββ} → 0` (Lemma `lem:noconc` with exponent `d/4`);
* `bad_uWE_tendsto`, **`step2_completeE`**, **`step2_conjE`**;
* `LamSymm'` (the symmetrization limit, the last Step-2 input) and **`thm5b'_of_symm`**.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology NNReal

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `D^e_{N,ββ} ≥ κ h^{-d}` eventually. -/
theorem diagE_last_lower (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ κ > 0, ∀ᶠ N in atTop, κ * D.h N ^ (-(d : ℝ)) ≤ gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  set I : ℝ := ∫ u in closedBall (0 : Freq d) (D.c * π),
    (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2
  have hI : 0 < I := by
    have h := integral_PhiB_sq_pos (Mo.gcHyp) (A.ell_continuousOn 0) Mo.gamma_zero
    have e : (fun u => PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2) =
        fun u => (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2 := by
      funext u; unfold PhiB; ring
    have h' : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π), PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2 := h
    rw [e] at h'; exact h'
  have hμ : μ 0 ≠ 0 := Mo.positivity.mu0_ne
  have hL : 0 < D.L := Mo.design.L_pos
  set κ : ℝ := μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π)) ^ d * I
  have hκ : 0 < κ := by positivity
  have hden : ∀ N, μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d * I = κ * D.h N ^ (-(d : ℝ)) := by
    intro N
    rw [Real.rpow_neg (hh N).le, Real.rpow_natCast, div_mul_eq_div_div, div_pow]
    simp only [κ]; field_simp
  refine ⟨κ / 2, by positivity, ?_⟩
  filter_upwards [(thm5b'_diag R Mo A).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
    with N hN
  rw [hden N] at hN
  have hpos : 0 < κ * D.h N ^ (-(d : ℝ)) := mul_pos hκ (Real.rpow_pos_of_pos (hh N) _)
  rw [lt_div_iff₀ hpos] at hN
  linarith

set_option maxHeartbeats 1000000 in
/-- `λ^h_N(k)² ≤ C |k|^{-d/2} R_N^{d/2}` eventually on `𝒦_N`, `R_N = cπ/h`. -/
theorem lam_sq_le (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k ∈ D.K N, aE D bβ N μ β k (Fin.last _) ^ 2 ≤
      C * (‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4))) * (D.c * π / D.h N) ^ ((d : ℝ) / 2)) := by
  obtain ⟨η, hη, hev⟩ := lamErr_eta R Mo A
  obtain ⟨Aβ, hAβ0, -, hAβ, -⟩ := profB_props Mo A
  obtain ⟨E, hE⟩ := (hη.abs.bddAbove_range_of_cofinite : BddAbove (Set.range fun m => |η m|))
  have hE' : ∀ m, |η m| ≤ E := fun m => hE ⟨m, rfl⟩
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE' 0)
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hc : 0 < D.c := Mo.design.c_pos
  have hL : 0 < D.L := Mo.design.L_pos
  refine ⟨(Aβ + E) ^ 2, by positivity, ?_⟩
  filter_upwards [hev] with N hN k hk
  set Rn := D.c * π / D.h N with hRn
  have hR : 0 < Rn := div_pos (mul_pos hc Real.pi_pos) (hh N)
  have hk0 : 0 < ‖freqPt D.L k‖ := Mo.norm_freq_pos hk
  have hkR : ‖freqPt D.L k‖ ≤ Rn := Mo.norm_freq_le hk
  have hKe : D.K N = GaussianLean.freqSet d D.L D.K₀ Rn := Mo.K_eq N
  have hkK : k ∈ GaussianLean.freqSet d D.L D.K₀ Rn := hKe ▸ hk
  have h1 := hN k hkK
  set x := ‖freqPt D.L k‖ ^ (-((d : ℝ) / 4)) * Rn ^ ((d : ℝ) / 4) with hx
  have hx0 : 0 ≤ x := by positivity
  have e0 : Rn⁻¹ ^ (0 : ℝ) = 1 := Real.rpow_zero _
  have e1 : Rn⁻¹ ^ ((0 : ℝ) - (d : ℝ) / 4) = Rn ^ ((d : ℝ) / 4) := by
    rw [zero_sub, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, neg_neg]
  rw [e0, one_mul, e1] at h1
  have hv : ‖Rn⁻¹ • freqPt D.L k‖ = ‖freqPt D.L k‖ / Rn := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
  have hvmem : Rn⁻¹ • freqPt D.L k ∈ closedBall (0 : Freq d) 2 \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, hv, div_le_iff₀ hR]; nlinarith
    · intro h0
      simp only [Set.mem_singleton_iff] at h0
      have : ‖Rn⁻¹ • freqPt D.L k‖ = 0 := by rw [h0, norm_zero]
      rw [hv] at this
      exact (div_pos hk0 hR).ne' this
  have h2 := hAβ _ hvmem
  rw [hv, Real.div_rpow hk0.le hR.le, Real.rpow_neg hR.le, div_inv_eq_mul] at h2
  have hpb : |profB D eβ ℓ μ β (Rn⁻¹ • freqPt D.L k)| ≤ Aβ * x := by rw [hx]; exact h2
  have her : |η k| * ‖freqPt D.L k‖ ^ (-((d : ℝ) / 4)) * Rn ^ ((d : ℝ) / 4) ≤ E * x := by
    rw [hx, mul_assoc]; exact mul_le_mul_of_nonneg_right (hE' k) hx0
  have habs : |aE D bβ N μ β k (Fin.last _)| ≤ (Aβ + E) * x := by
    have := abs_sub_abs_le_abs_sub (aE D bβ N μ β k (Fin.last _)) (profB D eβ ℓ μ β (Rn⁻¹ • freqPt D.L k))
    linarith
  have hsq : x ^ 2 = ‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4))) * Rn ^ ((d : ℝ) / 2) := by
    rw [hx, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Rn ^ ((d : ℝ) / 4)),
      ← Real.rpow_mul hk0.le, ← Real.rpow_mul hR.le]
    congr 2 <;> push_cast <;> ring
  calc aE D bβ N μ β k (Fin.last _) ^ 2 = |aE D bβ N μ β k (Fin.last _)| ^ 2 := (sq_abs _).symm
    _ ≤ ((Aβ + E) * x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = _ := by rw [mul_pow, hsq]

set_option maxHeartbeats 1000000 in
/-- **The smoothness-regressor mass on the bad frequencies vanishes**:
`∑_{|k| < ρ or k ∈ layer} λ^h_N(k)²/D^e_{N,ββ} → 0`. -/
theorem bad_lam_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (ρ r : ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, if (‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / D.L) (D.K N) r) then
      aE D bβ N μ β k (Fin.last _) ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) else 0) atTop (𝓝 0) := by
  classical
  obtain ⟨A', hA', hA's⟩ := lam_small_of R Mo A
  obtain ⟨Cl, hCl0, hlam⟩ := lam_sq_le R Mo A
  obtain ⟨κ, hκ, hDlow⟩ := diagE_last_lower R Mo A
  have hL : 0 < D.L := Mo.design.L_pos
  have hc : 0 < D.c := Mo.design.c_pos
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hdN := Mo.d_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  have hcp : 0 < D.c * π := mul_pos hc Real.pi_pos
  set Dn : ℕ → ℝ := fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) with hDn
  set Rf : ℕ → ℝ := fun N => D.c * π / D.h N with hRf
  have hRpos : ∀ N, 0 < Rf N := fun N => div_pos hcp (hh N)
  have hRt : Tendsto Rf atTop atTop := by
    have h0 : Tendsto D.h atTop (𝓝[>] 0) := Mo.h_nhdsGT
    have := tendsto_inv_nhdsGT_zero.comp h0
    simpa [Rf, div_eq_mul_inv] using this.const_mul_atTop hcp
  set D' : ℕ → ℝ := fun N => Dn N / Rf N ^ ((d : ℝ) / 2) with hD'
  have hrate : ∃ c > 0, ∀ᶠ N in atTop, c * envRate d ((d : ℝ) / 4) (Rf N) ≤ D' N := by
    refine ⟨κ / (D.c * π) ^ (d : ℝ), by positivity, ?_⟩
    filter_upwards [hDlow] with N hN
    have hlt : 2 * ((d : ℝ) / 4) < d := by linarith
    simp only [envRate, hlt, ite_true, D']
    have hRN := hRpos N
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hRN _), mul_assoc, ← Real.rpow_add hRN]
    have e : (d : ℝ) - 2 * ((d : ℝ) / 4) + (d : ℝ) / 2 = (d : ℝ) := by ring
    rw [e]
    have e2 : Rf N ^ (d : ℝ) = (D.c * π) ^ (d : ℝ) * D.h N ^ (-(d : ℝ)) := by
      simp only [Rf]
      rw [Real.div_rpow hcp.le (hh N).le, Real.rpow_neg (hh N).le, div_eq_mul_inv]
    rw [e2, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hcp _).ne']
    exact hN
  have hlay0 := layer_ratio_tendsto hdN hL Mo.design.K0_pos (γ := (d : ℝ) / 4) (by positivity)
    (by linarith) hRt hrate r
  have hlay : Tendsto (fun N => (∑ k ∈ bdryLayer (2 * π / D.L) (D.K N) r,
      ‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4)))) / D' N) atTop (𝓝 0) :=
    hlay0.congr fun N => by
      rw [show D.K N = GaussianLean.freqSet d D.L D.K₀ (Rf N) from Mo.K_eq N]; rfl
  set ρ' := max ρ 0
  set Cb := (ρ' * D.L / π + 1) ^ d
  have hsq : Tendsto (fun N => (A' N / Real.sqrt (Dn N)) ^ 2) atTop (𝓝 0) := by
    simpa using hA's.pow 2
  have hlim := (hsq.const_mul Cb).add (hlay.const_mul Cl)
  rw [mul_zero, mul_zero, add_zero] at hlim
  have hg0 : ∀ N, 0 < Dn N → ∀ k, 0 ≤ aE D bβ N μ β k (Fin.last _) ^ 2 / Dn N :=
    fun N hN k => div_nonneg (sq_nonneg _) hN.le
  have hDpos : ∀ᶠ N in atTop, 0 < Dn N := by
    filter_upwards [hDlow] with N hN
    exact lt_of_lt_of_le (mul_pos hκ (Real.rpow_pos_of_pos (hh N) _)) hN
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hDpos] with N hN
    exact Finset.sum_nonneg fun k _ => by split_ifs; exacts [hg0 N hN k, le_rfl]
  filter_upwards [hDpos, hlam] with N hDN hlN
  set g : (Fin d → ℤ) → ℝ := fun k => aE D bβ N μ β k (Fin.last _) ^ 2 / Dn N
  have hg0' : ∀ k, 0 ≤ g k := fun k => hg0 N hDN k
  have hsplit : ∀ k ∈ D.K N, (if (‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / D.L) (D.K N) r) then g k else 0) ≤
      (if ‖freqPt D.L k‖ < ρ then g k else 0) +
        (if k ∈ bdryLayer (2 * π / D.L) (D.K N) r then g k else 0) := by
    intro k _
    by_cases h1 : ‖freqPt D.L k‖ < ρ <;> by_cases h2 : k ∈ bdryLayer (2 * π / D.L) (D.K N) r <;>
      simp [h1, h2, hg0' k]
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  refine add_le_add ?_ ?_
  · have hcard : (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) ≤ Cb :=
      TaperGrid.card_lat_le_of_norm_le hL (le_max_right _ _) fun m hm =>
        ((Finset.mem_filter.1 hm).2.le.trans (le_max_left _ _))
    have hq : (A' N / Real.sqrt (Dn N)) ^ 2 = A' N ^ 2 / Dn N := by
      rw [div_pow, Real.sq_sqrt hDN.le]
    calc ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ), g k
        ≤ ∑ _k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ), A' N ^ 2 / Dn N := by
          refine Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_right ?_ hDN.le
          have := hA' N k (Finset.mem_filter.1 hk).1
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) * (A' N ^ 2 / Dn N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Cb * (A' N ^ 2 / Dn N) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Cb * (A' N / Real.sqrt (Dn N)) ^ 2 := by rw [hq]
  · have hsub : (D.K N).filter (fun k => k ∈ bdryLayer (2 * π / D.L) (D.K N) r) =
        bdryLayer (2 * π / D.L) (D.K N) r := by
      ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hk => bdryLayer_subset _ _ _ hk
    have hRd : 0 < Rf N ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (hRpos N) _
    rw [hsub, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have := hlN k (bdryLayer_subset _ _ _ hk)
    simp only [g, D']
    rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hDN]
    calc aE D bβ N μ β k (Fin.last _) ^ 2 ≤ Cl * (‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4))) *
          (D.c * π / D.h N) ^ ((d : ℝ) / 2)) := this
      _ = _ := by simp only [Rf]; ring

/-- The bad-frequency mass of every extended regressor vanishes. -/
theorem bad_aE_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (j : Fin (J + 2)) (ρ r : ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, if (‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / D.L) (D.K N) r) then
      aE D bβ N μ β k j ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j else 0) atTop (𝓝 0) := by
  classical
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact bad_lam_tendsto R Mo A ρ r
  · have hr := Mo.diagRate_of_pos (Mo.gridRegJ.toRestJ2 Mo).diag_rate_pos
    refine (Mo.bad_a_tendsto hr i ρ r).congr fun N => ?_
    simp only [aE_castSucc, gramDiag_aE_castSucc]
    rfl

/-- **The extended weight mass on the bad frequencies vanishes**: `∑_{k bad} u^e_t(k)² → 0`. -/
theorem bad_uWE_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (t : Fin (J + 2) → ℝ) (ρ r : ℝ) :
    Tendsto (fun N => ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / D.L) (D.K N) r), uW (D.K N) (aE D bβ N μ β) t k ^ 2) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC0, hev⟩ := CompanionLoc.uW_sq_le_sum (thm5b_posDef Mo A) (aE_diag_tendsto R Mo A)
    (normGramE_tendsto R Mo A) t
  have hlim : Tendsto (fun N => ∑ j, C * ∑ k ∈ D.K N, if (‖freqPt D.L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / D.L) (D.K N) r) then aE D bβ N μ β k j ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j else 0)
      atTop (𝓝 (∑ _j : Fin (J + 2), C * 0)) :=
    tendsto_finsetSum _ fun j _ => (bad_aE_tendsto R Mo A j ρ r).const_mul C
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hlim
  filter_upwards [hev] with N hN
  calc _ ≤ ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / D.L) (D.K N) r),
        C * ∑ j, aE D bβ N μ β k j ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j := Finset.sum_le_sum fun k _ => hN k
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]

/-- The extended weights have bounded square mass. -/
theorem uWE_mass (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (t : Fin (J + 2) → ℝ) : ∃ W, ∀ᶠ N in atTop, ∑ k ∈ D.K N, uW (D.K N) (aE D bβ N μ β) t k ^ 2 ≤ W := by
  have hS := tendsto_sum_uW_sq' (thm5b_posDef Mo A) (aE_diag_tendsto R Mo A) (normGramE_tendsto R Mo A) t
  exact ⟨_, (hS.eventually (gt_mem_nhds (lt_add_one _))).mono fun N h => h.le⟩

/-- **Step 2, completing the lattice, for `u^e_t`**. -/
theorem step2_completeE (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (t : Fin (J + 2) → ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (aE D bβ N μ β) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0) := by
  obtain ⟨W, hW⟩ := uWE_mass R Mo A t
  exact Mo.step2_complete_w (fun N k => uW (D.K N) (aE D bβ N μ β) t k) hW (bad_uWE_tendsto R Mo A t)

/-- **Step 2, the conjugate terms, for `u^e_t`**. -/
theorem step2_conjE (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (t : Fin (J + 2) → ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (aE D bβ N μ β) t k| *
      |uW (D.K N) (aE D bβ N μ β) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0) := by
  obtain ⟨W, hW⟩ := uWE_mass R Mo A t
  exact Mo.step2_conj_w (fun N k => uW (D.K N) (aE D bβ N μ β) t k) hW (bad_uWE_tendsto R Mo A t)

/-- **The last open Step-2 limit for `u^e_t`**: the symmetrization term. -/
structure LamSymm' (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)
    (f : Freq d → ℝ) : Prop where
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (aE D bβ N μ β) t k - uW (D.K N) (aE D bβ N μ β) t l) ^ 2) atTop (𝓝 0)

/-- `LamStep2'` from the symmetrization limit (completion and conjugate terms proved). -/
theorem LamSymm'.toStep2' (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamSymm' D bβ μ β f) : LamStep2' D bβ μ β f :=
  ⟨H.step2_symm, step2_completeE R Mo A, step2_conjE R Mo A⟩

/-- **`Thm5b'` from the symmetrization limit for `u^e_t`, measurability of `β' ↦ B^h_j(k;β')` (HB), and the
random Gram/score limits of steps (b)–(d) (HS).** -/
theorem thm5b'_of_symm
    (HL : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR → LamSymm' D bβ μ β f)
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HS : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
          (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) ∧
        IsLittleOP P atTop (fun N ω => scT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_step2' (fun R Mo A => (HL R Mo A).toStep2' R Mo A) HB HS

end Microergodic.C5b
