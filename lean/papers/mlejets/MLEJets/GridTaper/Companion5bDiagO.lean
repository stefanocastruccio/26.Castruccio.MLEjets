import MLEJets.GridTaper.Companion5bDiag
/-!
# Companion Theorem 5(b), conclusion (2), from a uniform `o(1)` form of Lemma `gridlambda`

`thm5b_diag_of_gridlambda` (Companion5bDiag) takes the first claim of Lemma `gridlambda` with a rate,
`|λ^h(k) + μ_0{2 log|k| - L_c(hk)}| ≤ C|k|^{-δ}(1 + log(1/h))`. A rate in `k` needs `C²` (or Lipschitz) direction functions
`e_j` (the paper's Assumption 3), whereas the formal `AssC` only asks `e_j` continuous (and its `iteratedFDeriv` bounds do
not force differentiability). Here conclusion (2) is derived from the weaker, uniform `o(1)` form
* `|r^h_k| ≤ ε` for `|k| ≥ ρ(ε)` (eventually in `N`), and
* `|r^h_k| ≤ C(1 + log(1/h))` for all `k ∈ 𝒦_N` (eventually),
which only uses slow variation (no rate).

* `tendsto_sum_sq_of_perturb` (general): `c_N∑x² → L`, `c_N∑(y-x)² → 0` ⇒ `c_N∑y² → L` (Cauchy–Schwarz).
* **`thm5b_diag_of_gridlambda_o`**: conclusion (2) of `Thm5b` from the `o(1)` form.
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- **Perturbation of a normalized sum of squares** (Cauchy–Schwarz). -/
theorem tendsto_sum_sq_of_perturb {ι : Type*} (s : ℕ → Finset ι) (x y : ℕ → ι → ℝ) (c : ℕ → ℝ) {L : ℝ}
    (hc : ∀ N, 0 ≤ c N)
    (hx : Tendsto (fun N => c N * ∑ m ∈ s N, x N m * x N m) atTop (𝓝 L))
    (he : Tendsto (fun N => c N * ∑ m ∈ s N, (y N m - x N m) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => c N * ∑ m ∈ s N, y N m * y N m) atTop (𝓝 L) := by
  set T : ℕ → ℝ := fun N => c N * ∑ m ∈ s N, x N m * (y N m - x N m)
  have hT2 : Tendsto (fun N => T N ^ 2) atTop (𝓝 0) := by
    have hP : Tendsto (fun N => (c N * ∑ m ∈ s N, x N m * x N m) * (c N * ∑ m ∈ s N, (y N m - x N m) ^ 2))
        atTop (𝓝 0) := by simpa using hx.mul he
    refine squeeze_zero (fun N => sq_nonneg _) (fun N => ?_) hP
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (s N) (x N) (fun m => y N m - x N m)
    have e1 : ∑ m ∈ s N, x N m ^ 2 = ∑ m ∈ s N, x N m * x N m := Finset.sum_congr rfl fun m _ => sq _
    rw [e1] at cs
    calc T N ^ 2 = c N ^ 2 * (∑ m ∈ s N, x N m * (y N m - x N m)) ^ 2 := by simp only [T]; ring
      _ ≤ c N ^ 2 * ((∑ m ∈ s N, x N m * x N m) * ∑ m ∈ s N, (y N m - x N m) ^ 2) :=
          mul_le_mul_of_nonneg_left cs (sq_nonneg _)
      _ = _ := by ring
  have hT : Tendsto T atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => Real.sqrt (T N ^ 2)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hT2
      rw [Real.sqrt_zero] at this; exact this
    simp_rw [Real.sqrt_sq_eq_abs] at h1
    exact (tendsto_zero_iff_abs_tendsto_zero T).2 h1
  have hsum := (hx.add (hT.const_mul 2)).add he
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr fun N => ?_
  simp only [T, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

section DiagO

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- The remainder of Lemma `gridlambda`: `r^h_k = λ^h(k) + μ_0{2 log|k| - L_c(hk)}`. -/
def lamErr (D : GridDesign d J) (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)
    (N : ℕ) (k : Fin d → ℤ) : ℝ :=
  lamh D bβ N μ β k + μ 0 * (2 * Real.log ‖freqPt D.L k‖ - Lc (eβ β 0) (ℓ β 0) β (D.h N • freqPt D.L k))

/-- `h^d (1 + log(1/h))² → 0` as `h → 0⁺`. -/
lemma tendsto_rpow_mul_one_add_log_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h : ℝ => h ^ a * (1 + Real.log (1 / h)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun h : ℝ => h ^ (a / 2)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (a / 2) (Or.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by positivity)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_log_mul_rpow_nhdsGT_zero (r := a / 2) (by positivity)
  have h3 : Tendsto (fun h : ℝ => (h ^ (a / 2) - Real.log h * h ^ (a / 2)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.sub h2).pow 2
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  rw [one_div, Real.log_inv]
  have : h ^ a = (h ^ (a / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; ring_nf
  rw [this]; ring

set_option maxHeartbeats 1000000 in
/-- **Conclusion (2) of Theorem 5(b)** from the uniform `o(1)` form of Lemma `gridlambda`. -/
theorem thm5b_diag_of_gridlambda_o (M : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR)
    (hsmall : ∀ ε > 0, ∃ ρ : ℝ, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ρ ≤ ‖freqPt D.L k‖ →
      |lamErr D bβ eβ ℓ μ β N k| ≤ ε)
    (hlog : ∃ C, ∀ᶠ N in atTop, ∀ k ∈ D.K N, |lamErr D bβ eβ ℓ μ β N k| ≤ C * (1 + Real.log (1 / D.h N))) :
    Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) /
        (μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d *
          ∫ u in closedBall (0 : Freq d) (D.c * π),
            (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2)) atTop (𝓝 1) := by
  have H : GcHyp (eβ β) β γ D.c := M.gcHyp
  have hℓ := A.ell_continuousOn 0
  have hd := M.d_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < D.c * π := H.r_pos
  have hL : 0 < D.L := M.design.L_pos
  have hK0 : 0 < D.K₀ := M.design.K0_pos
  set r := D.c * π with hr_def
  set R : ℕ → ℝ := fun N => r / D.h N with hR_def
  have hRp : ∀ N, 0 < R N := fun N => div_pos hr (M.design.h_pos N)
  obtain ⟨CB, hCB0, hCB⟩ := GcHyp'.PhiB_bound H hℓ
  set G : Freq d → ℝ := fun u => μ 0 * PhiB (eβ β 0) (ℓ β 0) β D.c u with hG_def
  set a : ℝ := (d : ℝ) / 4 with ha_def
  have ha : 0 < a := by positivity
  have hGc : ContinuousOn G (closedBall 0 r \ {0}) :=
    continuousOn_const.mul (GcHyp'.continuousOn_PhiB H hℓ)
  have hGb : ∀ u ∈ closedBall (0 : Freq d) r \ {0}, |G u| ≤ (|μ 0| * CB) * ‖u‖ ^ (-a) := by
    intro u hu
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCB u hu) (abs_nonneg _)
  obtain ⟨hFc, hFb⟩ := profS_props hr (mul_nonneg (abs_nonneg _) hCB0) ha.le hGc hGb
  set F := profS r G with hF_def
  have hFe : ∀ v, F (-v) = F v := profS_neg fun u => by
    simp only [G, PhiB_neg (M.basis.e_even 0) (A.ell_even β 0)]
  set S : ℕ → Finset (Fin d → ℤ) := fun N => GaussianLean.freqSet d D.L D.K₀ (R N)
  set x : ℕ → (Fin d → ℤ) → ℝ := fun N m => (R N)⁻¹ ^ (0 : ℝ) * F ((R N)⁻¹ • freqPt D.L m)
  set g : ℕ → (Fin d → ℤ) → ℝ := fun N m => aE D bβ N μ β m (Fin.last _) with hg_def
  have hA : 0 ≤ |μ 0| * CB * r ^ (-a) * 2 ^ a :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg (μ 0)) hCB0) (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg zero_le_two _)
  -- the exact profile sums
  have hη0 : Tendsto (fun _ : Fin d → ℤ => (0 : ℝ)) cofinite (𝓝 0) := tendsto_const_nhds
  have hx0 : ∀ᶠ N in atTop, ∀ m ∈ S N,
      |x N m - (R N)⁻¹ ^ (0 : ℝ) * F ((R N)⁻¹ • freqPt D.L m)| ≤
        |(fun _ : Fin d → ℤ => (0 : ℝ)) m| * ‖freqPt D.L m‖ ^ (-a) * (R N)⁻¹ ^ ((0 : ℝ) - a) :=
    Eventually.of_forall fun N m _ => by simp [x]
  have hxx := cross_tendsto_ev hd hL hK0 hRp M.R_tendsto hA hA ha.le ha.le (by rw [ha_def]; linarith)
    hFc hFc hFb hFb hFe hFe hη0 hη0 hx0 hx0
  -- the count `#𝒦_N = O(R^d)`
  have h1c : ContinuousOn (fun _ : Freq d => (1 : ℝ)) (closedBall 0 2 \ {0}) := continuousOn_const
  have h1b : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |(fun _ : Freq d => (1 : ℝ)) u| ≤ 1 * ‖u‖ ^ (-(0 : ℝ)) :=
    fun u _ => by simp
  have h1g : ∀ᶠ N in atTop, ∀ m ∈ S N,
      |(fun (_ : ℕ) (_ : Fin d → ℤ) => (1 : ℝ)) N m - (R N)⁻¹ ^ (0 : ℝ) * (fun _ : Freq d => (1 : ℝ)) ((R N)⁻¹ • freqPt D.L m)| ≤
        |(fun _ : Fin d → ℤ => (0 : ℝ)) m| * ‖freqPt D.L m‖ ^ (-(0 : ℝ)) * (R N)⁻¹ ^ ((0 : ℝ) - 0) :=
    Eventually.of_forall fun N m _ => by simp
  have hcount := cross_tendsto_ev hd hL hK0 hRp M.R_tendsto zero_le_one zero_le_one le_rfl le_rfl
    (by simpa using hdR) h1c h1c h1b h1b (fun _ => rfl) (fun _ => rfl) hη0 hη0 h1g h1g
  obtain ⟨Bc, hBc⟩ : ∃ Bc, ∀ᶠ N in atTop, (R N)⁻¹ ^ ((d : ℝ) - (0 + 0)) * ((S N).card : ℝ) ≤ Bc := by
    set Lc1 := (D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, (1 : ℝ) * 1) / 2
    have hev := hcount.eventually (gt_mem_nhds (lt_add_one Lc1))
    refine ⟨Lc1 + 1, ?_⟩
    filter_upwards [hev] with N hN
    have e : ∑ m ∈ GaussianLean.freqSet d D.L D.K₀ (R N), (1 : ℝ) * 1 = ((S N).card : ℝ) := by simp [S]
    rw [e] at hN
    exact hN.le
  -- the error sums
  have hgx : ∀ N, ∀ m ∈ S N, g N m - x N m = lamErr D bβ eβ ℓ μ β N m := by
    intro N m hm
    have hh : 0 < D.h N := M.design.h_pos N
    rw [GaussianLean.mem_freqSet hL] at hm
    have hk0 : 0 < ‖freqPt D.L m‖ := lt_of_lt_of_le hK0 hm.2.1
    have hle : ‖(R N)⁻¹ • freqPt D.L m‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hRp N)).le, inv_mul_le_iff₀ (hRp N), mul_one]
      exact hm.2.2
    have hsc : r • (R N)⁻¹ • freqPt D.L m = D.h N • freqPt D.L m := by
      rw [smul_smul]; congr 1; simp only [R]; field_simp
    simp only [x, g, Real.rpow_zero, one_mul, hF_def, profS_of_le hle, hsc, G]
    rw [aE_last_sub N m hh M.design.c_pos hk0]
    rfl
  obtain ⟨C, hC⟩ := hlog
  have hRlog : Tendsto (fun N => (R N)⁻¹ ^ (d : ℝ) * (1 + Real.log (1 / D.h N)) ^ 2) atTop (𝓝 0) := by
    have this : Tendsto (fun N => D.h N ^ (d : ℝ) * (1 + Real.log (1 / D.h N)) ^ 2) atTop (𝓝 0) :=
      (tendsto_rpow_mul_one_add_log_sq (a := (d : ℝ)) hdR).comp M.h_nhdsGT
    have e : ∀ N, (R N)⁻¹ ^ (d : ℝ) * (1 + Real.log (1 / D.h N)) ^ 2 =
        r⁻¹ ^ (d : ℝ) * (D.h N ^ (d : ℝ) * (1 + Real.log (1 / D.h N)) ^ 2) := by
      intro N
      have hh : 0 < D.h N := M.design.h_pos N
      simp only [R]
      rw [inv_div, Real.div_rpow hh.le hr.le, div_eq_mul_inv, ← Real.inv_rpow hr.le]; ring
    simp_rw [e]
    have := this.const_mul (r⁻¹ ^ (d : ℝ))
    rwa [mul_zero] at this
  have he : Tendsto (fun N => (R N)⁻¹ ^ (d : ℝ) * ∑ m ∈ S N, (g N m - x N m) ^ 2) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun N => lt_of_lt_of_le hb
      (mul_nonneg (Real.rpow_nonneg (inv_pos.2 (hRp N)).le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), ?_⟩
    intro b hb
    set ε := Real.sqrt (b / (2 * (|Bc| + 1)))
    have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
    have hε2 : ε ^ 2 = b / (2 * (|Bc| + 1)) := Real.sq_sqrt (by positivity)
    obtain ⟨ρ, hρ⟩ := hsmall ε hε
    set Tρ := GaussianLean.freqSet d D.L D.K₀ ρ
    have hsmallT : Tendsto (fun N => (R N)⁻¹ ^ (d : ℝ) * ((Tρ.card : ℝ) * (C ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2)))
        atTop (𝓝 0) := by
      have := hRlog.const_mul ((Tρ.card : ℝ) * C ^ 2)
      simp only [mul_zero] at this
      refine this.congr fun N => by ring
    filter_upwards [hρ, hC, hBc, hsmallT.eventually (gt_mem_nhds (by positivity : (0:ℝ) < b / 2)),
      M.design.h_tendsto.eventually (gt_mem_nhds one_pos)] with N hN1 hN2 hN3 hN4 hN5
    have hRd : 0 ≤ (R N)⁻¹ ^ (d : ℝ) := Real.rpow_nonneg (inv_pos.2 (hRp N)).le _
    have hhN : 0 < D.h N := M.design.h_pos N
    have hN5' : D.h N < 1 := hN5
    have hlog0 : 0 ≤ 1 + Real.log (1 / D.h N) := by
      have : 0 ≤ Real.log (1 / D.h N) :=
        Real.log_nonneg (by rw [le_div_iff₀ hhN]; linarith)
      linarith
    have hSK : S N = D.K N := (M.K_eq N).symm
    rw [← Finset.sum_filter_add_sum_filter_not (S N) (fun m => ρ ≤ ‖freqPt D.L m‖)]
    have b1 : ∑ m ∈ (S N).filter (fun m => ρ ≤ ‖freqPt D.L m‖), (g N m - x N m) ^ 2 ≤ (S N).card * ε ^ 2 := by
      calc _ ≤ ∑ m ∈ (S N).filter (fun m => ρ ≤ ‖freqPt D.L m‖), ε ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.mem_filter] at hm
            rw [hgx N m hm.1]
            have := hN1 m (hSK ▸ hm.1) hm.2
            have h0 := abs_nonneg (lamErr D bβ eβ ℓ μ β N m)
            nlinarith [sq_abs (lamErr D bβ eβ ℓ μ β N m)]
        _ ≤ (S N).card * ε ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (sq_nonneg _)
    have b2 : ∑ m ∈ (S N).filter (fun m => ¬ ρ ≤ ‖freqPt D.L m‖), (g N m - x N m) ^ 2 ≤
        (Tρ.card : ℝ) * (C ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2) := by
      have hsub : (S N).filter (fun m => ¬ ρ ≤ ‖freqPt D.L m‖) ⊆ Tρ := by
        intro m hm
        rw [Finset.mem_filter, GaussianLean.mem_freqSet hL] at hm
        rw [GaussianLean.mem_freqSet hL]
        exact ⟨hm.1.1, hm.1.2.1, (not_le.1 hm.2).le⟩
      calc _ ≤ ∑ m ∈ (S N).filter (fun m => ¬ ρ ≤ ‖freqPt D.L m‖), C ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.mem_filter] at hm
            rw [hgx N m hm.1]
            have := hN2 m (hSK ▸ hm.1)
            have h0 := abs_nonneg (lamErr D bβ eβ ℓ μ β N m)
            have : |lamErr D bβ eβ ℓ μ β N m| ^ 2 ≤ (C * (1 + Real.log (1 / D.h N))) ^ 2 :=
              pow_le_pow_left₀ h0 this 2
            rw [sq_abs] at this; nlinarith
        _ ≤ ∑ m ∈ Tρ, C ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hN3' : (R N)⁻¹ ^ (d : ℝ) * ((S N).card : ℝ) ≤ Bc := by simpa using hN3
    calc (R N)⁻¹ ^ (d : ℝ) * (∑ m ∈ (S N).filter (fun m => ρ ≤ ‖freqPt D.L m‖), (g N m - x N m) ^ 2 +
          ∑ m ∈ (S N).filter (fun m => ¬ ρ ≤ ‖freqPt D.L m‖), (g N m - x N m) ^ 2)
        ≤ (R N)⁻¹ ^ (d : ℝ) * ((S N).card * ε ^ 2 +
          (Tρ.card : ℝ) * (C ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add b1 b2) hRd
      _ = ((R N)⁻¹ ^ (d : ℝ) * (S N).card) * ε ^ 2 +
          (R N)⁻¹ ^ (d : ℝ) * ((Tρ.card : ℝ) * (C ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2)) := by ring
      _ < (|Bc| + 1) * ε ^ 2 + b / 2 := by
          refine add_lt_add_of_le_of_lt ?_ hN4
          exact mul_le_mul_of_nonneg_right (hN3'.trans (by linarith [le_abs_self Bc])) (sq_nonneg _)
      _ = b := by rw [hε2]; field_simp; ring
  have hcross := tendsto_sum_sq_of_perturb S x g (fun N => (R N)⁻¹ ^ ((d : ℝ) - (0 + 0)))
    (fun N => Real.rpow_nonneg (inv_pos.2 (hRp N)).le _) hxx (by simpa using he)
  -- the limit integral (as in `thm5b_diag_of_gridlambda`)
  set I := ∫ u in closedBall (0 : Freq d) r, (2 * Real.log (‖u‖ / r) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2 with hI_def
  have hI : 0 < I := by
    have := integral_PhiB_sq_pos H hℓ M.gamma_zero
    refine this.trans_eq (integral_congr_ae (Eventually.of_forall fun u => ?_))
    simp only [PhiB, neg_sq, hr_def]
  have hint : ∫ u in closedBall (0 : Freq d) 1, F u * F u = (r ^ d)⁻¹ * (μ 0 ^ 2 * I) := by
    have e1 : ∫ u in closedBall (0 : Freq d) 1, F u * F u =
        ∫ u in closedBall (0 : Freq d) 1, (fun w => G w * G w) (r • u) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun u hu => ?_
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      simp only [F, profS_of_le hu1]
    have e2 : ∫ u in closedBall (0 : Freq d) r, G u * G u = μ 0 ^ 2 * I := by
      rw [hI_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [G, PhiB]; ring
    rw [e1, Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
      (fun w => G w * G w) _ hr, smul_closedBall _ _ zero_le_one, smul_zero, finrank_euclideanSpace_fin,
      Real.norm_of_nonneg hr.le, mul_one, smul_eq_mul, e2]
  rw [hint] at hcross
  have hκ : 0 < (D.L / (2 * π)) ^ d := pow_pos (div_pos hL (by positivity)) _
  set Lim := (D.L / (2 * π)) ^ d * ((r ^ d)⁻¹ * (μ 0 ^ 2 * I)) / 2 with hLim
  have hμ := M.density.mu0_pos
  have hLim0 : 0 < Lim := by positivity
  have hfin := hcross.div_const Lim
  rw [div_self hLim0.ne'] at hfin
  refine hfin.congr fun N => ?_
  have hh : 0 < D.h N := M.design.h_pos N
  have hS : ∑ m ∈ S N, g N m * g N m = gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
    rw [gramDiag, show D.K N = _ from M.K_eq N]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g]; ring
  rw [hS, add_zero, sub_zero, Real.rpow_natCast]
  simp only [R, Lim]
  have hc0 : D.c ≠ 0 := (M.design.c_pos : 0 < D.c).ne'
  rw [inv_div, div_pow, div_pow, div_pow, mul_pow]
  field_simp
  ring

end DiagO

end Microergodic.C5b
