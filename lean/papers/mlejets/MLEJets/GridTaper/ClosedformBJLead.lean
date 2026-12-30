import MLEJets.GridTaper.ClosedformBJ
import MLEJets.GridTaper.ClosedformA2WhittleLink

/-!
# `cor:closedform` (b), `J ≥ 1`: the leading Whittle entry `μ₀² Ĩ_{h,00} ∼ J_{h,ττ}`

For any `GridModelPaper` (any `J`), the leading score symbol satisfies `μ₀ s₀ = 1 + O((1+|ω|)^{-δ})` on the cell
`C_h` (`δ > 0` the smallest positive order among `γ_1, …, γ_J, γ_R`), so

  **`whMat00_tendsto`**: `μ₀² Ĩ_{h,00} / J_{h,ττ} → 1`, `J_{h,ττ} = |D|/(2(2π)^d) (2π/h)^d`.

This is the input `h00` of `closedform_b_J`; the bundles `closedform_b_J'` and `closedform_b_J_boundary'` drop it.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson
open GaussianLean.DecoupledInverse MLEJets.ClosedformA2W ProbabilityTheory AsymptoticStats

namespace MLEJets.ClosedformBJ

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- `‖x‖^{-s} ≤ 2^s (1+‖x‖)^{-s}` for `‖x‖ ≥ 1`, and `1 ≤ 2^s(1+‖x‖)^{-s}` for `‖x‖ ≤ 1` (`s ≥ 0`). -/
lemma bracket_bounds {s : ℝ} (hs : 0 ≤ s) (x : Freq d) :
    (1 ≤ ‖x‖ → ‖x‖ ^ (-s) ≤ 2 ^ s * (1 + ‖x‖) ^ (-s)) ∧ (‖x‖ ≤ 1 → 1 ≤ 2 ^ s * (1 + ‖x‖) ^ (-s)) := by
  have e2 : 2 * (s / 2) = s := by ring
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have := rpow_norm_le_bracket (β := s / 2) (by linarith) hx
    rwa [e2] at this
  · have := one_le_bracket (β := s / 2) (by linarith) hx
    rwa [e2] at this

/-- **Decay of `f - μ₀b₀`**: `|f - μ₀b₀| ≤ G(1+|x|)^{-(2β+δ)}` with `0 < δ < d`. -/
theorem f_sub_b0_decay (M : GridModelPaper D f μ e β γ γR) :
    ∃ δ : ℝ, 0 < δ ∧ δ < d ∧ ∃ G, ∀ x : Freq d, |f x - μ 0 * D.b 0 x| ≤ G * (1 + ‖x‖) ^ (-(2 * β + δ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  have hγR : 0 < γR := lt_of_le_of_lt (by positivity) M.gammaR
  have hβ : 0 < β := by have := M.two_beta; linarith
  obtain ⟨δ, hδ, hδR, hδk, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ γR ∧ (∀ k : Fin (J + 1), k ≠ 0 → δ ≤ γ k) ∧ δ < d := by
    refine ⟨min (d / 2) (Finset.univ.inf' Finset.univ_nonempty
      (fun k => if k = 0 then γR else min γR (γ k))), ?_, ?_, ?_, ?_⟩
    · refine lt_min (by positivity) ?_
      rw [Finset.lt_inf'_iff]
      intro k _
      split_ifs with hk
      · exact hγR
      · refine lt_min hγR ?_
        have := M.gamma_mono (Fin.pos_iff_ne_zero.2 hk); rw [M.gamma_zero] at this; exact this
    · exact (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by simp))
    · intro k hk
      exact (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ k)).trans (by simp [hk]))
    · exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ, hδd, ?_⟩
  set s := 2 * β + δ
  have hs : 0 ≤ s := by positivity
  obtain ⟨CR, hR⟩ := M.density.rem_symbol
  obtain ⟨MR, hMR⟩ := M.density.rem_bdd
  choose B hB using fun k => bk_decay M k
  refine ⟨∑ i : Fin J, |μ i.succ| * |B i.succ| + (|CR| + |MR|) * 2 ^ s, fun x => ?_⟩
  set u := 1 + ‖x‖
  have hu1 : 1 ≤ u := by simp only [u]; linarith [norm_nonneg x]
  have hu : 0 < u := by linarith
  have hup : 0 ≤ u ^ (-s) := Real.rpow_nonneg hu.le _
  have hdec : f x - μ 0 * D.b 0 x =
      (∑ i : Fin J, μ i.succ * D.b i.succ x) + (f x - ∑ j, μ j * D.b j x) := by
    rw [Fin.sum_univ_succ]; ring
  rw [hdec]
  have h1 : ∀ i : Fin J, |μ i.succ * D.b i.succ x| ≤ |μ i.succ| * |B i.succ| * u ^ (-s) := by
    intro i
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hB i.succ x).trans ?_) (abs_nonneg _)
    refine mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hu1 ?_) (Real.rpow_nonneg hu.le _)
      (abs_nonneg _)
    have := hδk i.succ (Fin.succ_ne_zero i); simp only [s]; linarith
  have h2 : |f x - ∑ j, μ j * D.b j x| ≤ (|CR| + |MR|) * 2 ^ s * u ^ (-s) := by
    have h2s : (0 : ℝ) ≤ 2 ^ s := by positivity
    rcases le_total 1 ‖x‖ with hx | hx
    · have h0 : 0 < ‖x‖ := by linarith
      have := hR 0 (by norm_num) x hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      simp only [CharP.cast_eq_zero, sub_zero] at this
      have hm : ‖x‖ ^ (-(2 * β + γR)) ≤ ‖x‖ ^ (-s) :=
        Real.rpow_le_rpow_of_exponent_le hx (by simp only [s]; linarith)
      have hb := (bracket_bounds hs x).1 hx
      calc _ ≤ CR * ‖x‖ ^ (-(2 * β + γR)) := this
        _ ≤ |CR| * ‖x‖ ^ (-s) := mul_le_mul (le_abs_self _) hm (Real.rpow_nonneg h0.le _) (abs_nonneg _)
        _ ≤ |CR| * (2 ^ s * u ^ (-s)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ ≤ _ := by nlinarith [abs_nonneg CR, abs_nonneg MR, mul_nonneg h2s hup]
    · have hb := (bracket_bounds hs x).2 hx
      calc _ ≤ MR := hMR x
        _ ≤ |MR| * (2 ^ s * u ^ (-s)) := by nlinarith [le_abs_self MR, abs_nonneg MR]
        _ ≤ _ := by nlinarith [abs_nonneg CR, abs_nonneg MR, mul_nonneg h2s hup]
  calc _ ≤ |∑ i : Fin J, μ i.succ * D.b i.succ x| + |f x - ∑ j, μ j * D.b j x| := abs_add_le _ _
    _ ≤ (∑ i : Fin J, |μ i.succ| * |B i.succ| * u ^ (-s)) + (|CR| + |MR|) * 2 ^ s * u ^ (-s) :=
        add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 i)) h2
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **`μ₀ s₀ = 1 + O((1+|ω|)^{-δ})` on the cell**, `h ≤ 1`, with `0 < δ < d`. -/
theorem whSym0_close (M : GridModelPaper D f μ e β γ γR) :
    ∃ δ : ℝ, 0 < δ ∧ δ < d ∧ ∃ K, ∀ N, D.h N ≤ 1 → ∀ ω ∈ whCell (D.h N),
      |μ 0 * whSym D f 0 N ω - 1| ≤ K * (1 + ‖ω‖) ^ (-δ) := by
  obtain ⟨δ, hδ, hδd, G, hG⟩ := f_sub_b0_decay M
  obtain ⟨B, hB⟩ := bk_decay M 0
  obtain ⟨c₁, c₂, hc₁, hf⟩ := M.density.asymp
  have hd1 : 1 ≤ d := M.d_pos
  have hβ : (d : ℝ) < 2 * β := M.two_beta
  have hfb : ∀ x, |f x| ≤ c₂ * (1 + ‖x‖) ^ (-(2 * β)) := fun x => by
    rw [abs_of_pos (M.density.pos x)]; exact (hf x).2
  rw [M.gamma_zero, add_zero] at hB
  set s := 2 * β + δ
  have hs : (d : ℝ) < s := by simp only [s]; linarith
  have hG0 : 0 ≤ G := by
    have := (abs_nonneg _).trans (hG 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by simp) _)
  set B₁ := G + G * ((2 / π) ^ s * (2 * √d * π) ^ s) * zSum (d := d) s
  refine ⟨δ, hδ, hδd, B₁ / c₁, fun N hN1 ω hω => ?_⟩
  have hh := M.design.h_pos N
  set u := 1 + ‖ω‖
  have hu : 0 < u := by positivity
  set g : Freq d → ℝ := fun x => f x - μ 0 * D.b 0 x
  -- linearity of the fold
  have hlin : ClosedformA2W.foldE (D.h N) f ω - μ 0 * ClosedformA2W.foldE (D.h N) (D.b 0) ω = ClosedformA2W.foldE (D.h N) g ω := by
    have hsf := (fold_sub_le hh hβ hfb hω).1
    have hsb := (fold_sub_le hh hβ hB hω).1
    unfold ClosedformA2W.foldE
    rw [← tsum_mul_left, ← hsf.tsum_sub (hsb.mul_left (μ 0))]
  have hnum : |ClosedformA2W.foldE (D.h N) g ω| ≤ B₁ * u ^ (-s) := by
    have h1 := (fold_sub_le hh hs hG hω).2
    have h2 := h_pow_le_cell hh hN1 (by linarith) hd1 hω (s := s)
    rw [two_h_pow hh] at h1
    have hZ := zSum_nonneg (d := d) s
    have h3 : G * ((2 / π) ^ s * D.h N ^ s) * zSum (d := d) s ≤
        G * ((2 / π) ^ s * (2 * √d * π) ^ s) * zSum (d := d) s * u ^ (-s) := by
      have : (2 / π) ^ s * D.h N ^ s ≤ (2 / π) ^ s * ((2 * √d * π) ^ s * u ^ (-s)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc G * ((2 / π) ^ s * D.h N ^ s) * zSum (d := d) s
          ≤ G * ((2 / π) ^ s * ((2 * √d * π) ^ s * u ^ (-s))) * zSum (d := d) s := by gcongr
        _ = _ := by ring
    have := abs_sub_abs_le_abs_sub (ClosedformA2W.foldE (D.h N) g ω) (g ω)
    simp only [B₁]
    nlinarith [hG ω]
  have hden : c₁ * u ^ (-(2 * β)) ≤ ClosedformA2W.foldE (D.h N) f ω :=
    (hf ω).1.trans (fold_ge hh hβ hfb (fun x => (M.density.pos x).le) hω)
  have hc1u : 0 < c₁ * u ^ (-(2 * β)) := mul_pos hc₁ (Real.rpow_pos_of_pos hu _)
  have hF : 0 < ClosedformA2W.foldE (D.h N) f ω := lt_of_lt_of_le hc1u hden
  have heq : μ 0 * whSym D f 0 N ω - 1 = -(ClosedformA2W.foldE (D.h N) g ω / ClosedformA2W.foldE (D.h N) f ω) := by
    unfold whSym
    rw [← hlin]
    field_simp
    ring
  rw [heq, abs_neg, abs_div, abs_of_pos hF, div_le_iff₀ hF]
  have hB₁ : 0 ≤ B₁ := by simp only [B₁]; have := zSum_nonneg (d := d) s; positivity
  calc |ClosedformA2W.foldE (D.h N) g ω| ≤ B₁ * u ^ (-s) := hnum
    _ = B₁ / c₁ * u ^ (-δ) * (c₁ * u ^ (-(2 * β))) := by
        simp only [s]; rw [rpow_split hu]; field_simp
    _ ≤ B₁ / c₁ * u ^ (-δ) * ClosedformA2W.foldE (D.h N) f ω :=
        mul_le_mul_of_nonneg_left hden (by positivity)

lemma integral_one_whCell {h : ℝ} (hh : 0 < h) : ∫ ω in whCell (d := d) h, (1 : ℝ) = (2 * π / h) ^ d := by
  have := MLEJets.PcLower.setIntegral_ofLp (MLEJets.gridCube (d := d) h 0) (fun _ => (1 : ℝ))
  rw [← whCell_eq_preimage hh] at this
  rw [this, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, MLEJets.volume_gridCube_zero hh]

lemma volume_whCell_lt_top (h : ℝ) : volume (whCell (d := d) h) < ⊤ :=
  (measure_mono whCell_subset_closedBall).trans_lt measure_closedBall_lt_top

lemma rpow_cell_identity {h δ : ℝ} (hd : 0 < d) (hh : 0 < h) :
    (√d * π / h) ^ ((d : ℝ) - δ) / (2 * π / h) ^ d = (√d * π) ^ ((d : ℝ) - δ) / (2 * π) ^ d * h ^ δ := by
  have hp : (0 : ℝ) < √d * π := by positivity
  rw [Real.div_rpow hp.le hh.le, div_pow]
  have h1 : h ^ ((d : ℝ) - δ) * h ^ δ = h ^ d := by
    rw [← Real.rpow_add hh, sub_add_cancel, Real.rpow_natCast]
  have h2 : 0 < h ^ ((d : ℝ) - δ) := Real.rpow_pos_of_pos hh _
  have h3 : 0 < h ^ d := pow_pos hh d
  rw [← h1]
  field_simp

/-- **`μ₀² Ĩ_{h,00} / J_{h,ττ} → 1`** for any `GridModelPaper` (any `J`). -/
theorem whMat00_tendsto (M : GridModelPaper D f μ e β γ γR) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun N => μ 0 ^ 2 * whMat D f V N 0 0 / MLEJets.ClosedformBBound.jTauTau V (D.h N) d) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hδd, K, hK⟩ := whSym0_close M
  have hd : 0 < d := M.d_pos
  set I1 := ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-δ)
  have hI1 : 0 ≤ I1 := setIntegral_nonneg measurableSet_closedBall fun u _ => Real.rpow_nonneg (norm_nonneg _) _
  set A := |K| * (2 + |K|) * I1 * ((√d * π) ^ ((d : ℝ) - δ) / (2 * π) ^ d)
  have hlim0 : Tendsto (fun N => A * D.h N ^ δ) atTop (𝓝 0) := by
    have := ((Real.continuous_rpow_const hδ.le).tendsto 0).comp M.design.h_tendsto
    rw [Real.zero_rpow hδ.ne'] at this
    simpa using this.const_mul A
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
  filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
  have hh := M.design.h_pos N
  set C := whCell (d := d) (D.h N)
  set t := fun ω => μ 0 * whSym D f 0 N ω
  have : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.2 (volume_whCell_lt_top _).ne
  have hbd : ∀ ω ∈ C, |t ω - 1| ≤ |K| * (1 + ‖ω‖) ^ (-δ) := fun ω hω =>
    (hK N hN ω hω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _))
  have hu1 : ∀ ω : Freq d, (1 + ‖ω‖) ^ (-δ) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have htm : AEStronglyMeasurable t (volume.restrict C) := (whSym_aesm M 0 N).const_mul _
  have htb : ∀ᵐ ω ∂(volume.restrict C), ‖t ω ^ 2‖ ≤ (1 + |K|) ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_whCell _)] with ω hω
    have h1 := hbd ω hω
    have h2 := hu1 ω
    have h3 : |t ω| ≤ 1 + |K| := by
      have := abs_sub_abs_le_abs_sub (t ω) 1
      have : |K| * (1 + ‖ω‖) ^ (-δ) ≤ |K| := by nlinarith [abs_nonneg K]
      rw [abs_one] at *; linarith
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hti : Integrable (fun ω => t ω ^ 2) (volume.restrict C) :=
    Integrable.of_bound (htm.pow 2) _ htb
  have h1i : Integrable (fun _ : Freq d => (1 : ℝ)) (volume.restrict C) := integrable_const _
  -- the ratio minus one
  have hcell := integral_one_whCell (d := d) hh
  have hpos : (0 : ℝ) < (2 * π / D.h N) ^ d := by positivity
  have hratio : μ 0 ^ 2 * whMat D f V N 0 0 / MLEJets.ClosedformBBound.jTauTau V (D.h N) d - 1 =
      (∫ ω in C, (t ω ^ 2 - 1)) / (2 * π / D.h N) ^ d := by
    rw [integral_sub hti h1i, hcell]
    unfold MLEJets.ClosedformBBound.jTauTau whMat
    have : ∫ ω in C, t ω ^ 2 = μ 0 ^ 2 * ∫ ω in C, whSym D f 0 N ω * whSym D f 0 N ω := by
      rw [← integral_const_mul]; congr 1; ext ω; simp only [t]; ring
    rw [this]
    field_simp
    ring
  -- pointwise bound
  have hpt : ∀ᵐ ω ∂(volume.restrict C), ‖t ω ^ 2 - 1‖ ≤ |K| * (2 + |K|) * ‖ω‖ ^ (-δ) := by
    filter_upwards [ae_restrict_mem (measurableSet_whCell _), ae_restrict_of_ae (ae_ne_zero_freq' hd)]
      with ω hω hω0
    have hn : 0 < ‖ω‖ := norm_pos_iff.2 hω0
    have h1 := hbd ω hω
    have h2 := hu1 ω
    have hw : (1 + ‖ω‖) ^ (-δ) ≤ ‖ω‖ ^ (-δ) := Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith)
    have hw0 : 0 ≤ (1 + ‖ω‖) ^ (-δ) := Real.rpow_nonneg (by positivity) _
    have h4 : |t ω + 1| ≤ 2 + |K| := by
      have := abs_add_le (t ω - 1) 2
      rw [show t ω - 1 + 2 = t ω + 1 by ring, abs_two] at this
      have : |K| * (1 + ‖ω‖) ^ (-δ) ≤ |K| := by nlinarith [abs_nonneg K]
      linarith
    rw [Real.norm_eq_abs, show t ω ^ 2 - 1 = (t ω - 1) * (t ω + 1) by ring, abs_mul]
    calc |t ω - 1| * |t ω + 1| ≤ (|K| * (1 + ‖ω‖) ^ (-δ)) * (2 + |K|) :=
          mul_le_mul h1 h4 (abs_nonneg _) (by positivity)
      _ ≤ (|K| * ‖ω‖ ^ (-δ)) * (2 + |K|) := by gcongr
      _ = _ := by ring
  set R := √d * π / D.h N
  have hR : 0 < R := by positivity
  have hint : IntegrableOn (fun ω : Freq d => |K| * (2 + |K|) * ‖ω‖ ^ (-δ)) (closedBall 0 R) :=
    (integrableOn_rpow_neg_norm hd hδd R).const_mul _
  have hI := norm_integral_le_of_norm_le (hint.mono_set whCell_subset_closedBall) hpt
  have hmono : ∫ ω in C, |K| * (2 + |K|) * ‖ω‖ ^ (-δ) ≤
      ∫ ω in closedBall (0 : Freq d) R, |K| * (2 + |K|) * ‖ω‖ ^ (-δ) := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun x hx => whCell_subset_closedBall hx)
    filter_upwards with ω
    positivity
  have hball : ∫ ω in closedBall (0 : Freq d) R, |K| * (2 + |K|) * ‖ω‖ ^ (-δ) =
      |K| * (2 + |K|) * (R ^ ((d : ℝ) - δ) * I1) := by
    rw [integral_const_mul, setIntegral_rpow_neg_norm_closedBall hR]
  rw [hratio, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  rw [Real.norm_eq_abs] at hI
  calc |∫ ω in C, (t ω ^ 2 - 1)| ≤ |K| * (2 + |K|) * (R ^ ((d : ℝ) - δ) * I1) := hI.trans (hmono.trans hball.le)
    _ = A * D.h N ^ δ * (2 * π / D.h N) ^ d := by
        have := rpow_cell_identity (d := d) (δ := δ) hd hh
        simp only [A, R]
        rw [div_eq_iff hpos.ne'] at this
        rw [this]; ring

/-- **`cor:closedform` (b), leading term, any `J`, from the model and `ass:C`**: the efficiency of the spectral
moment estimator of `μ₀` (other coordinates estimated) is `eff_tap · eff_freq · (Γ⁻¹)₀₀/(G_c⁻¹)₀₀`; with the
companion CLT. -/
theorem closedform_b_J' (M : GridModelPaper D f μ e β γ γR)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hDf : volume Dd ≠ ⊤)
    (hG : WhGrowth D f γ (volume.real Dd))
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (whMat D f (volume.real Dd) N)) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' ∧
    Tendsto (fun N => (whMat D f (volume.real Dd) N)⁻¹ 0 0 /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ 0 0 / gramDiag (D.K N) (D.a N) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) *
        (Γ⁻¹ 0 0 / (gridGc e β γ D.c)⁻¹ 0 0))) := by
  obtain ⟨-, -, -, -, -, hV⟩ := MLEJets.ClosedformBMatern.taper_facts_d M.design.chi_smooth
    M.design.chi_compact hχD hχ0 hDf
  obtain ⟨hpd, hclt⟩ := thm_grid_a_J_full D f μ e β γ γR M ξ hξ hY
  exact ⟨hpd, hclt, closedform_b_J M hχD hχ0 hDf hG hΓ hΓpd (whMat00_tendsto M hV)⟩

/-- **`cor:closedform` (b), leading term, every other coordinate of the boundary order** (e.g. Matérn `d = 4`),
from the model and `ass:C`: efficiency `eff_tap · eff_freq`, as the paper states; with the companion CLT. -/
theorem closedform_b_J_boundary' (M : GridModelPaper D f μ e β γ γR)
    (hbd : ∀ b : Fin (J + 1), b ≠ 0 → γ b = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hG : WhGrowth D f γ (volume.real Dd))
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (whMat D f (volume.real Dd) N)) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' ∧
    Tendsto (fun N => (whMat D f (volume.real Dd) N)⁻¹ 0 0 /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ 0 0 / gramDiag (D.K N) (D.a N) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d))) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) < 1 := by
  obtain ⟨i2, i4, hoff, -, -, hV⟩ := MLEJets.ClosedformBMatern.taper_facts_d M.design.chi_smooth
    M.design.chi_compact hχD hχ0 hDf
  obtain ⟨hpd, hclt⟩ := thm_grid_a_J_full D f μ e β γ γR M ξ hξ hY
  refine ⟨hpd, hclt, closedform_b_J_boundary M hbd hχD hχ0 hDf hG hΓ hΓpd (whMat00_tendsto M hV), ?_⟩
  have hfreq := MLEJets.ClosedformBMatern.effFreq_lt_one M.d_pos M.design.c_pos M.design.c_lt_one
  have hle := MLEJets.TaperEff.effTap_le_one hD hDf hV i2 i4 hoff
  calc _ ≤ 1 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) := by
        have := M.design.c_pos
        gcongr
    _ < 1 := by rw [one_mul]; exact hfreq

end MLEJets.ClosedformBJ
