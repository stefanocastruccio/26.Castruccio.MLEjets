import MLEJets.GridTaper.ClosedformA2Symbol
import GaussianLean.Elementary.TsumAverage

/-!
# `cor:closedform` (a2), general linear jet model: the symbol facts, proved

For any `M : GridModelPaper D f μ e β γ γR` and boundary coordinate `j` (`γ_j = d/2`), the three facts on the
Whittle symbol `s_j = (b_j)_h/f_h` used by `ClosedformA2W.closedform_a2_whittle` hold:

* `whSym_aesm`: measurability on `C_h` (aliased series converge on the cell, `fold_sub_le`);
* `whSym_bound`: `s_j² ≤ K(1+|ω|)^{-d}` on `C_h` (`h ≤ 1`), hence `s_j² ≤ K` and `s_j² ≤ K|ω|^{-d}`;
* `whSym_window`: for every `ε > 0` there are `r ≥ 1`, `ρ ∈ (0, 1]` with
  `|s_j² − |ω|^{-d}ẽ_j(ω̂)²/μ₀²| ≤ ε|ω|^{-d}` on `C_h ∩ {r ≤ |ω| ≤ ρ/h}`: writing
  `|ω|^{2β+d/2}(b_j)_h = e_j(ω̂) + O(r^{-δ} + ρ^{2β})` and `|ω|^{2β}f_h = μ₀e₀(ω̂) + O(r^{-δ} + ρ^{2β})`
  (jets `bJ_expansion`, `f_expansion`; aliases `fold_sub_le` with `h|ω| ≤ ρ`), and `ratio_sq_close`.

Hence **`closedform_a2_general_whittle`**: `cor:closedform` (a2) for every linear jet model with only the paper's
hypotheses (`GridModelPaper`, `γ_j = d/2`, taper in `D`).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson

namespace MLEJets.ClosedformA2W

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- Ratio of squares: if `|N − a| ≤ t`, `|D − b| ≤ t`, `b ≥ b₀ > 0`, `|a| ≤ A`, `t ≤ min(b₀/2, 1)`, then
`|(N/D)² − (a/b)²| ≤ k(k + 2A/b₀) t` with `k = 2/b₀ + 2A/b₀²`. -/
lemma ratio_sq_close {N a Dn b t A b₀ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hA : |a| ≤ A) (ht0 : 0 ≤ t)
    (ht : t ≤ b₀ / 2) (ht1 : t ≤ 1) (hN : |N - a| ≤ t) (hD : |Dn - b| ≤ t) :
    |(N / Dn) ^ 2 - (a / b) ^ 2| ≤
      (2 / b₀ + 2 * A / b₀ ^ 2) * ((2 / b₀ + 2 * A / b₀ ^ 2) + 2 * A / b₀) * t := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hbpos : 0 < b := lt_of_lt_of_le hb₀ hb
  have hDl : b / 2 ≤ Dn := by have := (abs_le.1 hD).1; linarith
  have hDpos : 0 < Dn := by linarith
  set k := 2 / b₀ + 2 * A / b₀ ^ 2
  have hk0 : 0 ≤ k := by positivity
  -- `|N/D − a/b| ≤ k t`
  have h1 : |N / Dn - a / b| ≤ k * t := by
    rw [div_sub_div _ _ hDpos.ne' hbpos.ne', abs_div, abs_of_pos (mul_pos hDpos hbpos)]
    have hnum : |N * b - Dn * a| ≤ t * b + A * t := by
      have e : N * b - Dn * a = (N - a) * b - a * (Dn - b) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hbpos]
      exact add_le_add (mul_le_mul_of_nonneg_right hN hbpos.le) (mul_le_mul hA hD (abs_nonneg _) hA0)
    rw [div_le_iff₀ (mul_pos hDpos hbpos)]
    have hDb : b ^ 2 / 2 ≤ Dn * b := by nlinarith
    have hkb : (t * b + A * t) ≤ k * t * (b ^ 2 / 2) := by
      have e1 : k * t * (b ^ 2 / 2) = t * b * (b / b₀) + A * t * (b / b₀) ^ 2 := by
        simp only [k]; field_simp
      rw [e1]
      have hbb : 1 ≤ b / b₀ := (one_le_div hb₀).2 hb
      have : 1 ≤ (b / b₀) ^ 2 := one_le_pow₀ hbb
      nlinarith [mul_nonneg ht0 hbpos.le, mul_nonneg hA0 ht0]
    exact hnum.trans (hkb.trans (mul_le_mul_of_nonneg_left hDb (mul_nonneg hk0 ht0)))
  -- `|a/b| ≤ A/b₀`
  have h2 : |a / b| ≤ A / b₀ := by
    rw [abs_div, abs_of_pos hbpos]
    exact div_le_div₀ hA0 hA hb₀ hb
  rw [sq_sub_sq, abs_mul]
  have h3 : |N / Dn + a / b| ≤ k + 2 * A / b₀ := by
    have e : N / Dn + a / b = (N / Dn - a / b) + 2 * (a / b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    have : k * t ≤ k := by nlinarith
    have : 2 * |a / b| ≤ 2 * (A / b₀) := by linarith
    have e2 : 2 * A / b₀ = 2 * (A / b₀) := by ring
    linarith
  have h1' : |N / Dn - a / b| ≤ k * t := h1
  calc |N / Dn + a / b| * |N / Dn - a / b| ≤ (k + 2 * A / b₀) * (k * t) :=
        mul_le_mul h3 h1' (abs_nonneg _) (by positivity)
    _ = k * (k + 2 * A / b₀) * t := by ring

/-- Measurability of the Whittle symbol on the cell. -/
theorem whSym_aesm (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (N : ℕ) :
    AEStronglyMeasurable (whSym D f j N) (volume.restrict (whCell (D.h N))) := by
  have hh := M.design.h_pos N
  have hβ : (d : ℝ) < 2 * β := M.two_beta
  obtain ⟨c₁, c₂, hc₁, hf⟩ := M.density.asymp
  obtain ⟨B, hB⟩ := (M.basis.abs_b_le (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith)
    (fun i => by rw [← M.gamma_zero]; exact M.gamma_mono.monotone (Fin.zero_le i))
    (lt_of_le_of_lt (by positivity) M.gammaR).le)
  have hfb : ∀ x, |f x| ≤ c₂ * (1 + ‖x‖) ^ (-(2 * β)) := fun x => by
    rw [abs_of_pos (M.density.pos x)]; exact (hf x).2
  have hmeas : ∀ (g : Freq d → ℝ) (G : ℝ), Measurable g → (∀ x, |g x| ≤ G * (1 + ‖x‖) ^ (-(2 * β))) →
      AEStronglyMeasurable (foldE (D.h N) g) (volume.restrict (whCell (D.h N))) := by
    intro g G hgm hg
    refine aestronglyMeasurable_tsum (fun q => (hgm.comp (measurable_add_const _)).aestronglyMeasurable) ?_
    exact (ae_restrict_iff' (measurableSet_whCell _)).2 (Eventually.of_forall fun ω hω =>
      (fold_sub_le hh hβ hg hω).1)
  have h1 := hmeas (D.b j) B (M.basis.meas j) (hB j)
  have h2 := hmeas f c₂ M.density.meas hfb
  exact (h1.aemeasurable.div h2.aemeasurable).aestronglyMeasurable

lemma rpow_split {u a b : ℝ} (hu : 0 < u) : u ^ (-(a + b)) = u ^ (-a) * u ^ (-b) := by
  rw [show -(a + b) = -a + -b by ring, Real.rpow_add hu]

lemma two_h_pow {h s : ℝ} (hh : 0 < h) : (2 * h / π) ^ s = (2 / π) ^ s * h ^ s := by
  rw [show 2 * h / π = (2 / π) * h by ring, Real.mul_rpow (by positivity) hh.le]

lemma zSum_nonneg (s : ℝ) : 0 ≤ zSum (d := d) s :=
  tsum_nonneg fun q => Real.rpow_nonneg (by positivity) _

/-- **`s_j² ≤ K(1+|ω|)^{-d}`** on `C_h`, `h ≤ 1`. -/
theorem whSym_bound (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ∃ K, ∀ N, D.h N ≤ 1 → ∀ ω ∈ whCell (D.h N), whSym D f j N ω ^ 2 ≤ K * (1 + ‖ω‖) ^ (-(d : ℝ)) := by
  obtain ⟨B, hB⟩ := bJ_decay M j hj
  obtain ⟨c₁, c₂, hc₁, hf⟩ := M.density.asymp
  have hd1 : 1 ≤ d := M.d_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hβ : (d : ℝ) < 2 * β := M.two_beta
  set sb := 2 * β + d / 2
  have hsb : (d : ℝ) < sb := by simp only [sb]; linarith
  have hB0 : 0 ≤ B := by
    have := (abs_nonneg _).trans (hB 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by simp) _)
  have hfb : ∀ x, |f x| ≤ c₂ * (1 + ‖x‖) ^ (-(2 * β)) := fun x => by
    rw [abs_of_pos (M.density.pos x)]; exact (hf x).2
  set B₁ := B + B * ((2 / π) ^ sb * (2 * √d * π) ^ sb) * zSum (d := d) sb
  refine ⟨(B₁ / c₁) ^ 2, fun N hN1 ω hω => ?_⟩
  have hh := M.design.h_pos N
  set u := 1 + ‖ω‖
  have hu : 0 < u := by positivity
  -- numerator
  have hnum : |foldE (D.h N) (D.b j) ω| ≤ B₁ * u ^ (-sb) := by
    have h1 := (fold_sub_le hh hsb (hB) hω).2
    have h2 := h_pow_le_cell hh hN1 (by linarith) hd1 hω (s := sb)
    rw [two_h_pow hh] at h1
    have hZ := zSum_nonneg (d := d) sb
    have h3 : B * ((2 / π) ^ sb * D.h N ^ sb) * zSum (d := d) sb ≤
        B * ((2 / π) ^ sb * (2 * √d * π) ^ sb) * zSum (d := d) sb * u ^ (-sb) := by
      have : (2 / π) ^ sb * D.h N ^ sb ≤ (2 / π) ^ sb * ((2 * √d * π) ^ sb * u ^ (-sb)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc B * ((2 / π) ^ sb * D.h N ^ sb) * zSum (d := d) sb
          ≤ B * ((2 / π) ^ sb * ((2 * √d * π) ^ sb * u ^ (-sb))) * zSum (d := d) sb := by gcongr
        _ = _ := by ring
    have := abs_sub_abs_le_abs_sub (foldE (D.h N) (D.b j) ω) (D.b j ω)
    simp only [B₁]
    nlinarith [hB ω]
  -- denominator
  have hden : c₁ * u ^ (-(2 * β)) ≤ foldE (D.h N) f ω :=
    (hf ω).1.trans (fold_ge hh hβ hfb (fun x => (M.density.pos x).le) hω)
  have hc1u : 0 < c₁ * u ^ (-(2 * β)) := mul_pos hc₁ (Real.rpow_pos_of_pos hu _)
  have hs : |whSym D f j N ω| ≤ B₁ / c₁ * u ^ (-((d : ℝ) / 2)) := by
    unfold whSym
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hc1u hden), div_le_iff₀ (lt_of_lt_of_le hc1u hden)]
    have hB₁ : 0 ≤ B₁ := by simp only [B₁]; have := zSum_nonneg (d := d) sb; positivity
    calc |foldE (D.h N) (D.b j) ω| ≤ B₁ * u ^ (-sb) := hnum
      _ = B₁ / c₁ * u ^ (-((d : ℝ) / 2)) * (c₁ * u ^ (-(2 * β))) := by
          simp only [sb]; rw [rpow_split hu]; field_simp
      _ ≤ B₁ / c₁ * u ^ (-((d : ℝ) / 2)) * foldE (D.h N) f ω :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hsq : whSym D f j N ω ^ 2 ≤ (B₁ / c₁ * u ^ (-((d : ℝ) / 2))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  refine hsq.trans (le_of_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu.le]
  norm_num

/-- `hbd` of `closedform_a2_whittle`. -/
theorem whSym_hbd (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ∃ K, ∀ᶠ N in atTop, ∀ ω ∈ whCell (D.h N),
      whSym D f j N ω ^ 2 ≤ K ∧ (1 ≤ ‖ω‖ → whSym D f j N ω ^ 2 ≤ K * ‖ω‖ ^ (-(d : ℝ))) := by
  obtain ⟨K, hK⟩ := whSym_bound M j hj
  refine ⟨K, ?_⟩
  filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN ω hω
  have hb := hK N hN ω hω
  have hu : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hK0 : 0 ≤ K := by
    by_contra hneg; push Not at hneg
    have : K * (1 + ‖ω‖) ^ (-(d : ℝ)) < 0 := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos (by linarith) _)
    linarith [sq_nonneg (whSym D f j N ω)]
  refine ⟨hb.trans ?_, fun h1 => hb.trans ?_⟩
  · exact (mul_le_of_le_one_right hK0 (Real.rpow_le_one_of_one_le_of_nonpos hu (by simp)))
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by simp)) hK0

/-- **`happ` of `closedform_a2_whittle`**: the window approximation of `s_j²`. -/
theorem whSym_window (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ∀ ε > 0, ∃ r ≥ 1, ∃ ρ > 0, ∀ᶠ N in atTop, ∀ ω ∈ whCell (D.h N), r ≤ ‖ω‖ → ‖ω‖ ≤ ρ / D.h N →
      |whSym D f j N ω ^ 2 - ‖ω‖ ^ (-(d : ℝ)) * (eDir e j (‖ω‖⁻¹ • ω) ^ 2 / μ 0 ^ 2)| ≤
        ε * ‖ω‖ ^ (-(d : ℝ)) := by
  intro ε hε
  obtain ⟨E, hE0, hE⟩ := e_bound M
  obtain ⟨em, hem, hemle⟩ := e0_lower M
  obtain ⟨Cb, hCb⟩ := bJ_expansion M j hj
  obtain ⟨δf, hδf, Cf, hCf⟩ := f_expansion M
  obtain ⟨B, hB⟩ := bJ_decay M j hj
  obtain ⟨c₁, c₂, hc₁, hf⟩ := M.density.asymp
  have hμ0 := M.density.mu0_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast M.d_pos
  have hβ : (d : ℝ) < 2 * β := M.two_beta
  have hβ0 : 0 < 2 * β := by linarith
  set sb := 2 * β + d / 2 with hsbdef
  have hsb : (d : ℝ) < sb := by linarith
  have hfb : ∀ x, |f x| ≤ c₂ * (1 + ‖x‖) ^ (-(2 * β)) := fun x => by
    rw [abs_of_pos (M.density.pos x)]; exact (hf x).2
  have hB0 : 0 ≤ B := by
    have := (abs_nonneg _).trans (hB 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by simp) _)
  have hc₂ : 0 ≤ c₂ := by
    have := (abs_nonneg _).trans (hfb 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by simp) _)
  set b₀ := μ 0 * em
  have hb₀ : 0 < b₀ := mul_pos hμ0 hem
  set k := 2 / b₀ + 2 * E / b₀ ^ 2
  set Kr := k * (k + 2 * E / b₀)
  have hKr : 0 ≤ Kr := by positivity
  set t₀ := min (min (b₀ / 2) 1) (ε / (Kr + 1))
  have ht₀ : 0 < t₀ := lt_min (lt_min (by positivity) one_pos) (by positivity)
  set δ' := min (γR - d / 2) δf
  have hδ' : 0 < δ' := lt_min (by linarith [M.gammaR]) hδf
  have hZb := zSum_nonneg (d := d) sb
  have hZf := zSum_nonneg (d := d) (2 * β)
  set P := B * zSum (d := d) sb * (2 / π) ^ sb + c₂ * zSum (d := d) (2 * β) * (2 / π) ^ (2 * β)
  set Q := |Cb| + |Cf|
  have hP1 : 0 ≤ B * zSum (d := d) sb * (2 / π) ^ sb := by positivity
  have hP2 : 0 ≤ c₂ * zSum (d := d) (2 * β) * (2 / π) ^ (2 * β) := by positivity
  -- choose `ρ`
  obtain ⟨ρ, hρP, hρ0, hρ1⟩ : ∃ ρ, P * ρ ^ (2 * β) ≤ t₀ / 2 ∧ 0 < ρ ∧ ρ < 1 := by
    have hc : Tendsto (fun ρ : ℝ => P * ρ ^ (2 * β)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ρ : ℝ => ρ ^ (2 * β)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuous_rpow_const hβ0.le).tendsto 0
        rwa [Real.zero_rpow hβ0.ne'] at this
      simpa using (h0.const_mul P).mono_left nhdsWithin_le_nhds
    obtain ⟨ρ, h1, h2⟩ := ((hc.eventually (ge_mem_nhds (half_pos ht₀))).and
      (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨ρ, h1, h2.1, h2.2⟩
  -- choose `r`
  obtain ⟨r, hrQ, hr1⟩ : ∃ r, Q * r ^ (-δ') ≤ t₀ / 2 ∧ 1 ≤ r := by
    have hc : Tendsto (fun r : ℝ => Q * r ^ (-δ')) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hδ').const_mul Q
    exact ((hc.eventually (ge_mem_nhds (half_pos ht₀))).and (eventually_ge_atTop 1)).exists
  refine ⟨r, hr1, ρ, hρ0, ?_⟩
  filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
    N hN1 ω hω hrn hnρ
  have hh := M.design.h_pos N
  set n := ‖ω‖ with hndef
  have hn : 0 < n := by linarith
  have hω0 : ω ≠ 0 := norm_pos_iff.1 hn
  set y := n⁻¹ • ω
  have hy : y ∈ sphere (0 : Freq d) 1 := normalize_sphere hω0
  have hhn : D.h N * n ≤ ρ := by rw [le_div_iff₀ hh] at hnρ; linarith [mul_comm n (D.h N)]
  have hhn0 : 0 ≤ D.h N * n := by positivity
  have hrn' : ∀ s : ℝ, 0 ≤ s → n ^ (-s) ≤ r ^ (-s) := fun s hs =>
    Real.rpow_le_rpow_of_nonpos (by linarith) hrn (by linarith)
  have hrδ : ∀ s : ℝ, δ' ≤ s → r ^ (-s) ≤ r ^ (-δ') := fun s hs =>
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hρpow : ∀ s : ℝ, 2 * β ≤ s → (D.h N * n) ^ s ≤ ρ ^ (2 * β) := fun s hs =>
    (Real.rpow_le_rpow hhn0 hhn (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hs)
  -- numerator
  set bh := foldE (D.h N) (D.b j) ω
  set a := e j y
  have hjet : n ^ sb * jetTerm (e j) sb ω = a := by
    simp only [jetTerm, a, y, ← hndef]
    rw [Real.rpow_neg hn.le]; field_simp
  have hNa : |n ^ sb * bh - a| ≤ P * ρ ^ (2 * β) + Q * r ^ (-δ') := by
    have e1 : n ^ sb * bh - a = n ^ sb * (bh - D.b j ω) + n ^ sb * (D.b j ω - jetTerm (e j) sb ω) := by
      rw [← hjet]; ring
    have hnp : 0 < n ^ sb := Real.rpow_pos_of_pos hn _
    have A1 : |n ^ sb * (bh - D.b j ω)| ≤ B * zSum (d := d) sb * (2 / π) ^ sb * ρ ^ (2 * β) := by
      rw [abs_mul, abs_of_pos hnp]
      have := (fold_sub_le hh hsb hB hω).2
      rw [two_h_pow hh] at this
      calc n ^ sb * |bh - D.b j ω| ≤ n ^ sb * (B * ((2 / π) ^ sb * D.h N ^ sb) * zSum (d := d) sb) :=
            mul_le_mul_of_nonneg_left this hnp.le
        _ = B * zSum (d := d) sb * (2 / π) ^ sb * (D.h N * n) ^ sb := by
            rw [Real.mul_rpow hh.le hn.le]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hρpow sb (by linarith)) hP1
    have A2 : |n ^ sb * (D.b j ω - jetTerm (e j) sb ω)| ≤ |Cb| * r ^ (-δ') := by
      rw [abs_mul, abs_of_pos hnp]
      have := hCb ω (by linarith)
      have hpow : n ^ sb * n ^ (-(2 * β + γR)) = n ^ (-(γR - d / 2)) := by
        rw [← Real.rpow_add hn]; congr 1; simp only [sb]; ring
      calc n ^ sb * |D.b j ω - jetTerm (e j) sb ω| ≤ n ^ sb * (|Cb| * n ^ (-(2 * β + γR))) :=
            mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
              (Real.rpow_nonneg hn.le _))) hnp.le
        _ = |Cb| * n ^ (-(γR - d / 2)) := by rw [← hpow]; ring
        _ ≤ |Cb| * r ^ (-δ') := mul_le_mul_of_nonneg_left
            ((hrn' _ (by linarith [M.gammaR])).trans (hrδ _ (min_le_left _ _))) (abs_nonneg _)
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have : |Cb| * r ^ (-δ') ≤ Q * r ^ (-δ') :=
      mul_le_mul_of_nonneg_right (by simp only [Q]; linarith [abs_nonneg Cf]) (Real.rpow_nonneg (by linarith) _)
    have : B * zSum (d := d) sb * (2 / π) ^ sb * ρ ^ (2 * β) ≤ P * ρ ^ (2 * β) :=
      mul_le_mul_of_nonneg_right (by simp only [P]; linarith) (Real.rpow_nonneg hρ0.le _)
    linarith
  -- denominator
  set fh := foldE (D.h N) f ω
  set b := μ 0 * e 0 y
  have hjet0 : n ^ (2 * β) * (μ 0 * jetTerm (e 0) (2 * β) ω) = b := by
    simp only [jetTerm, b, y, ← hndef]
    rw [Real.rpow_neg hn.le]; field_simp
  have hDb : |n ^ (2 * β) * fh - b| ≤ P * ρ ^ (2 * β) + Q * r ^ (-δ') := by
    have e1 : n ^ (2 * β) * fh - b =
        n ^ (2 * β) * (fh - f ω) + n ^ (2 * β) * (f ω - μ 0 * jetTerm (e 0) (2 * β) ω) := by
      rw [← hjet0]; ring
    have hnp : 0 < n ^ (2 * β) := Real.rpow_pos_of_pos hn _
    have A1 : |n ^ (2 * β) * (fh - f ω)| ≤ c₂ * zSum (d := d) (2 * β) * (2 / π) ^ (2 * β) * ρ ^ (2 * β) := by
      rw [abs_mul, abs_of_pos hnp]
      have := (fold_sub_le hh hβ hfb hω).2
      rw [two_h_pow hh] at this
      calc n ^ (2 * β) * |fh - f ω| ≤
            n ^ (2 * β) * (c₂ * ((2 / π) ^ (2 * β) * D.h N ^ (2 * β)) * zSum (d := d) (2 * β)) :=
            mul_le_mul_of_nonneg_left this hnp.le
        _ = c₂ * zSum (d := d) (2 * β) * (2 / π) ^ (2 * β) * (D.h N * n) ^ (2 * β) := by
            rw [Real.mul_rpow hh.le hn.le]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hρpow _ le_rfl) hP2
    have A2 : |n ^ (2 * β) * (f ω - μ 0 * jetTerm (e 0) (2 * β) ω)| ≤ |Cf| * r ^ (-δ') := by
      rw [abs_mul, abs_of_pos hnp]
      have := hCf ω (by linarith)
      have hpow : n ^ (2 * β) * n ^ (-(2 * β + δf)) = n ^ (-δf) := by
        rw [← Real.rpow_add hn]; congr 1; ring
      calc n ^ (2 * β) * |f ω - μ 0 * jetTerm (e 0) (2 * β) ω| ≤
            n ^ (2 * β) * (|Cf| * n ^ (-(2 * β + δf))) :=
            mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
              (Real.rpow_nonneg hn.le _))) hnp.le
        _ = |Cf| * n ^ (-δf) := by rw [← hpow]; ring
        _ ≤ |Cf| * r ^ (-δ') := mul_le_mul_of_nonneg_left
            ((hrn' _ hδf.le).trans (hrδ _ (min_le_right _ _))) (abs_nonneg _)
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have : |Cf| * r ^ (-δ') ≤ Q * r ^ (-δ') :=
      mul_le_mul_of_nonneg_right (by simp only [Q]; linarith [abs_nonneg Cb]) (Real.rpow_nonneg (by linarith) _)
    have : c₂ * zSum (d := d) (2 * β) * (2 / π) ^ (2 * β) * ρ ^ (2 * β) ≤ P * ρ ^ (2 * β) :=
      mul_le_mul_of_nonneg_right (by simp only [P]; linarith) (Real.rpow_nonneg hρ0.le _)
    linarith
  -- the ratio
  set t := P * ρ ^ (2 * β) + Q * r ^ (-δ')
  have ht0 : 0 ≤ t := by
    have : 0 ≤ P := by simp only [P]; linarith
    have : 0 ≤ Q := by positivity
    have := Real.rpow_nonneg hρ0.le (2 * β); have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ r) (-δ')
    positivity
  have htt : t ≤ t₀ := by simp only [t]; linarith
  have hbb : b₀ ≤ b := mul_le_mul_of_nonneg_left (hemle y hy) hμ0.le
  have hR := ratio_sq_close hb₀ hbb (hE j y hy) ht0 (htt.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (htt.trans ((min_le_left _ _).trans (min_le_right _ _))) hNa hDb
  have hKt : Kr * t ≤ ε := by
    calc Kr * t ≤ Kr * (ε / (Kr + 1)) := mul_le_mul_of_nonneg_left (htt.trans (min_le_right _ _)) hKr
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  -- rewrite `s_j²` and the target
  have hfh : 0 < fh := lt_of_lt_of_le (M.density.pos ω) (fold_ge hh hβ hfb (fun x => (M.density.pos x).le) hω)
  have he0 : 0 < e 0 y := M.basis.e0_pos y hy
  have hs2 : whSym D f j N ω ^ 2 = n ^ (-(d : ℝ)) * ((n ^ sb * bh) / (n ^ (2 * β) * fh)) ^ 2 := by
    have hq : (n ^ sb * bh) / (n ^ (2 * β) * fh) = n ^ ((d : ℝ) / 2) * whSym D f j N ω := by
      show (n ^ sb * bh) / (n ^ (2 * β) * fh) = n ^ ((d : ℝ) / 2) * (bh / fh)
      rw [show sb = (d : ℝ) / 2 + 2 * β by simp only [sb]; ring, Real.rpow_add hn]
      have : 0 < n ^ (2 * β) := Real.rpow_pos_of_pos hn _
      field_simp
    rw [hq, mul_pow, ← mul_assoc, ← Real.rpow_natCast (n ^ ((d : ℝ) / 2)), ← Real.rpow_mul hn.le,
      ← Real.rpow_add hn]
    norm_num
  have hab : eDir e j y ^ 2 / μ 0 ^ 2 = (a / b) ^ 2 := by
    simp only [eDir, a, b]; field_simp
  rw [hs2, hab, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn _), mul_comm ε]
  have hk' : (2 / b₀ + 2 * E / b₀ ^ 2) * ((2 / b₀ + 2 * E / b₀ ^ 2) + 2 * E / b₀) = Kr := rfl
  rw [hk'] at hR
  exact mul_le_mul_of_nonneg_left (hR.trans hKt) (Real.rpow_nonneg hn.le _)

/-- **`cor:closedform` (a2), general linear jet model, with the paper's hypotheses only**: for any
`GridModelPaper` and boundary coordinate `j`, the Whittle bound `bnd_N = Ĩ_{h,jj}⁻¹` (`V = |D|`) satisfies
`bnd_N/var_N → eff_tap`, `eff_tap ≤ 1`, `< 1` for a non-flat taper. -/
theorem closedform_a2_general_whittle (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤) :
    Tendsto (fun N => (whInfo D f (volume.real Dd) j N)⁻¹ /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j)) atTop
        (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd)) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), D.χ x ^ 2 = (∫ y, D.χ y ^ 2) / volume.real Dd) →
      MLEJets.TaperEff.effTap volume D.χ Dd < 1) :=
  closedform_a2_whittle M j hj hχD hχ0 hD hDf (whSym_aesm M j) (whSym_hbd M j hj) (whSym_window M j hj)

end MLEJets.ClosedformA2W
