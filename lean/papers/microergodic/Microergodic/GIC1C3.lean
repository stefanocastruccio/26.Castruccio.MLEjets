import Mathlib
import Microergodic.GIPaper
import GaussianLean.Tapers.GridWindowBounds

/-!
# (C1) and (C3) on the grid, from the paper's assumptions (`GridAnalyticInputs.C1`, `.C3`)
(paper: `appendix.tex`, Section `app:grid`, "Representation"; Lemma `lem:disctaper`; Lemma `lem:alias`; item 2 of
"Uniform versions" (`v^h_k ≥ c|k|^{-2β}`); "Regressors and remainder": "`|a^h_j(k)| ≤ C|k|^{-γ_j}` uniformly in `h`",
"`ϱ^h_k = v^h_{R̃}(k)/B^h_0(k) = O(|k|^{-γ_{J+1}})`, by Lemma `lem:alias` with `s = 2β+γ_{J+1}`, together with
Lemma `lem:peetre` on `Q_k'` and item 2 off `Q_k'`")

On the paper's model (`GridModelPaper`):
* the weights of `X^h_k` are the modulated weights `h^dχ(t_i)e^{-ik·t_i}` and their trigonometric sum is the lattice
  sum `T_h` (`GridModelPaper.trigSum_eq`), so `B^h_g(k) = ∫ g Q_k` with `Q_k = ½(|T_h(·-k)|² + |T_h(·+k)|²)`;
* decay of the basis and of the remainder from Assumptions `ass:C`, `ass:A`–`ass:B`:
  `|b_j| ≤ A(1+|ω|)^{-2β-γ_j}` (`abs_b_le_gamma`, using the unit upper triangular `T` and `γ_i ≥ γ_j` for `i ≥ j`),
  `|R̃| ≤ A(1+|ω|)^{-2β-γ_{J+1}}` (`abs_rem_le`);
* the window bounds of `GaussianLean.Tapers.GridWindowBounds` give, for `h_N` small,
  `|B^h_g(k)| ≤ C(1+|k|)^{-s}` and `B^h_0(k) ≥ c(1+|k|)^{-2β}`; the finitely many remaining `N` are absorbed into the
  constant (`bound_of_eventually`), since each `𝒦_N` is finite and `B^h_0 > 0`.

Results: `GridModelPaper.C1`, `GridModelPaper.C3` (the fields `C1`, `C3` of `GridAnalyticInputs`), and
`thm_grid_a_F`: Theorem `thm:grid`(a) from the model and the remaining inputs `GridAnalyticInputsF`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **Absorbing finitely many indices into a constant.** If `|F_N(k)| ≤ C G_N(k)` for all large `N`, `G > 0`, and
each `K_N` is finite, then `|F_N(k)| ≤ C' G_N(k)` for all `N`. -/
lemma bound_of_eventually {ι : Type*} {K : ℕ → Finset ι} {F G : ℕ → ι → ℝ}
    (hG : ∀ N, ∀ k ∈ K N, 0 < G N k) {C : ℝ} (hev : ∀ᶠ N in atTop, ∀ k ∈ K N, |F N k| ≤ C * G N k) :
    ∃ C', ∀ N, ∀ k ∈ K N, |F N k| ≤ C' * G N k := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  set S := ∑ N ∈ Finset.range N₀, ∑ k ∈ K N, |F N k| / G N k
  have hS : 0 ≤ S := Finset.sum_nonneg fun N _ => Finset.sum_nonneg fun k hk =>
    div_nonneg (abs_nonneg _) (hG N k hk).le
  refine ⟨|C| + S, fun N k hk => ?_⟩
  have hGk := hG N k hk
  rcases lt_or_ge N N₀ with hN | hN
  · have h1 : |F N k| / G N k ≤ S := by
      have a1 : |F N k| / G N k ≤ ∑ k ∈ K N, |F N k| / G N k :=
        Finset.single_le_sum (f := fun k => |F N k| / G N k)
          (fun k hk => div_nonneg (abs_nonneg _) (hG N k hk).le) hk
      have a2 : ∑ k ∈ K N, |F N k| / G N k ≤ S :=
        Finset.single_le_sum (f := fun N => ∑ k ∈ K N, |F N k| / G N k)
          (fun N _ => Finset.sum_nonneg fun k hk => div_nonneg (abs_nonneg _) (hG N k hk).le)
          (Finset.mem_range.2 hN)
      exact a1.trans a2
    rw [div_le_iff₀ hGk] at h1
    nlinarith [abs_nonneg C]
  · exact (hN₀ N hN k hk).trans (by nlinarith [le_abs_self C])

/-- `(1+|k|)^{-γ} ≤ |k|^{-γ}` for `k ≠ 0`, `γ ≥ 0`. -/
lemma bracket_le_norm_rpow {x : ℝ} (hx : 0 < x) {γ : ℝ} (hγ : 0 ≤ γ) : (1 + x) ^ (-γ) ≤ x ^ (-γ) :=
  Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- The taper weights `a_i = h^dχ(t_i)`. -/
noncomputable abbrev tw (D : GridDesign d J) (N : ℕ) : Fin (D.n N) → ℝ := fun i => D.h N ^ d * D.χ (D.t N i)

/-- The trigonometric sum of the observed taper weights is the lattice sum `T_h` of Lemma `lem:disctaper`. -/
theorem trigSum_eq (N : ℕ) (ξ : Freq d) : trigSum (tw D N) (D.t N) ξ = latticeFT D.χ (D.h N) ξ :=
  trigSum_eq_latticeFT (M.design.pts_inj N) (fun q hq => M.design.pts_cover N q hq) ξ

/-- `B^h_g(k) = ∫ g Q_k`, `Q_k` the window of the modulated taper weights. -/
lemma gridB_eq (N : ℕ) {g : Freq d → ℝ} (hg : Integrable g) (k : Freq d) :
    gridB g D.χ (D.h N) (D.t N) k = ∫ ω, g ω * wQ (modW (tw D N) (D.t N) k) (D.t N) ω :=
  gridB_eq_integral hg _ _ _ _

lemma chi_ne : ∃ x, D.χ x ≠ 0 := by
  obtain ⟨m, hm⟩ := M.design.chi_hit 0
  exact ⟨_, hm⟩

/-- **Upper bound, uniformly for small `h`**: `|B^h_g(k)| ≤ A C (1+|k|)^{-s}` for `|g| ≤ A(1+|ω|)^{-s}`, `s > d`. -/
theorem gridB_upper {s : ℝ} (hsd : (d : ℝ) < s) :
    ∃ C ≥ 0, ∀ N, D.h N ≤ min 1 ((2 - D.c) * π) → ∀ (g : Freq d → ℝ) (A : ℝ), Integrable g →
      (∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s)) → ∀ k : Freq d, ‖k‖ ≤ D.c * π / D.h N →
        |gridB g D.χ (D.h N) (D.t N) k| ≤ A * C * (1 + ‖k‖) ^ (-s) := by
  obtain ⟨C, hC0, hC⟩ := window_upper M.design.chi_smooth M.design.chi_compact hsd
    (by linarith [M.design.c_lt_one] : D.c < 2)
  refine ⟨C, hC0, fun N hN g A hg hgA k hk => ?_⟩
  rw [M.gridB_eq N hg]
  refine (abs_integral_le_integral_abs).trans ?_
  have e : (fun ω => |g ω * wQ (modW (tw D N) (D.t N) k) (D.t N) ω|) =
      fun ω => |g ω| * wQ (modW (tw D N) (D.t N) k) (D.t N) ω := by
    funext ω; rw [abs_mul, abs_of_nonneg (wQ_nonneg _ _ _)]
  rw [e]
  exact hC (tw D N) (D.t N) (D.h N) (M.design.h_pos N) (hN.trans (min_le_left _ _))
    (hN.trans (min_le_right _ _)) (M.trigSum_eq N) g A hg.aestronglyMeasurable hgA k hk

/-- **Lower bound, uniformly for small `h`**: `B^h_0(k) ≥ c(1+|k|)^{-2β}` (item 2 of "Uniform versions"). -/
theorem B0_lower : ∃ c > 0, ∃ h₀ > 0, ∀ N, D.h N ≤ h₀ → ∀ k : Freq d,
    c * (1 + ‖k‖) ^ (-(2 * β)) ≤ gridB (D.b 0) D.χ (D.h N) (D.t N) k := by
  obtain ⟨c₁, c₂, hc₁, hb0⟩ := M.basis.b0_asymp
  obtain ⟨cw, hcw, h₀, hh₀, hW⟩ := window_lower M.design.chi_smooth M.design.chi_compact M.chi_ne M.two_beta
  refine ⟨c₁ * cw, mul_pos hc₁ hcw, h₀, hh₀, fun N hN k => ?_⟩
  rw [M.gridB_eq N (M.b_int 0)]
  exact hW (tw D N) (D.t N) (D.h N) (M.design.h_pos N) hN (M.trigSum_eq N) (D.b 0) c₁ hc₁.le (M.b_int 0)
    (fun ω => (hb0 ω).1) k

/-- A uniform bound for the direction functions on the sphere. -/
lemma e_bdd : ∃ E, ∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |e i y| ≤ E := by
  choose E hE using fun i => (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (M.basis.e_cont i)
  exact ⟨∑ i, |E i|, fun i y hy => by
    have := hE i y hy
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (E i))
      (Finset.mem_univ i)))⟩

lemma gammaR_ge (j : Fin (J + 1)) : γ j ≤ γR := by linarith [M.gamma_le j, M.gammaR]

/-- **Decay of the basis** (Assumption `ass:C`): `|b_j(ω)| ≤ K(1+|ω|)^{-2β-γ_j}`. -/
theorem abs_b_le_gamma (j : Fin (J + 1)) :
    ∃ K, ∀ ω, |D.b j ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ j)) := by
  obtain ⟨Mb, hMb⟩ := M.basis.bdd
  obtain ⟨T, C, -, hTlow, hexp⟩ := M.basis.expansion
  obtain ⟨E, hE⟩ := M.e_bdd
  set A : ℝ := ∑ i, |T j i| * |E|
  have hβ' : 0 ≤ (2 * β + γ j) / 2 := by linarith [M.beta_nonneg, M.gamma_nonneg j]
  have e1 : 2 * ((2 * β + γ j) / 2) = 2 * β + γ j := by ring
  have e2 : 2 * ((2 * β + γ j) / 2) + (γR - γ j) = 2 * β + γR := by ring
  have h := abs_le_bracket_of_expansion (g := D.b j)
    (P := fun ω => ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω) (M := Mb) (A := A) (C := C) (γR := γR - γ j)
    hβ' (by linarith [M.gammaR_ge j]) (hMb j) ?_ ?_
  · exact ⟨_, fun ω => by rw [← e1]; exact h ω⟩
  · intro ω hω
    rw [e1]
    have h0 : 0 < ‖ω‖ := by linarith
    have hsph := normalize_mem_sphere (norm_pos_iff.1 h0)
    calc |∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω|
        ≤ ∑ i, |T j i| * |E| * ‖ω‖ ^ (-(2 * β + γ j)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases lt_or_ge i j with hij | hij
          · rw [hTlow i j hij]; simp only [zero_mul, abs_zero]; positivity
          rw [jetTerm, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _), mul_assoc (|T j i|) (|E|)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul ((hE i _ hsph).trans (le_abs_self _))
            (Real.rpow_le_rpow_of_exponent_le hω ?_) (Real.rpow_nonneg h0.le _)
            (abs_nonneg _)) (abs_nonneg _)
          linarith [M.gamma_mono.monotone hij]
      _ = A * ‖ω‖ ^ (-(2 * β + γ j)) := by rw [Finset.sum_mul]
  · intro ω hω
    rw [e2]
    have := hexp j 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    simpa using this

/-- **Decay of the remainder** (Assumptions `ass:A`–`ass:B`): `|R̃(ω)| ≤ K(1+|ω|)^{-2β-γ_{J+1}}`. -/
theorem abs_rem_le : ∃ K, ∀ ω, |(f - ∑ j, μ j • D.b j) ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
  obtain ⟨Mr, hMr⟩ := M.density.rem_bdd
  obtain ⟨C, hC⟩ := M.density.rem_symbol
  have e : ∀ ω, (f - ∑ j, μ j • D.b j) ω = f ω - ∑ j, μ j * D.b j ω := fun ω => by
    simp [Finset.sum_apply]
  have hβ' : 0 ≤ (2 * β + γR) / 2 := by linarith [M.beta_nonneg, M.gammaR_nonneg]
  have e1 : 2 * ((2 * β + γR) / 2) = 2 * β + γR := by ring
  have h := abs_le_bracket_of_expansion (g := fun ω => f ω - ∑ j, μ j * D.b j ω) (P := fun _ => 0)
    (M := Mr) (A := 0) (C := C) (γR := 0) hβ' le_rfl hMr (fun ω _ => by simp) ?_
  · exact ⟨_, fun ω => by rw [e, ← e1]; exact h ω⟩
  · intro ω hω
    rw [e1, add_zero, sub_zero]
    have := hC 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at this
    exact this

lemma h_eventually_le {h₁ : ℝ} (hh₁ : 0 < h₁) : ∀ᶠ N in atTop, D.h N ≤ h₁ :=
  (M.design.h_tendsto.eventually (gt_mem_nhds hh₁)).mono fun _ h => h.le

lemma norm_freq_pos {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : 0 < ‖freqPt D.L k‖ :=
  M.design.K0_pos.trans_le ((mem_freqSet M.design.L_pos).1 hk).2.1

lemma norm_freq_le {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : ‖freqPt D.L k‖ ≤ D.c * π / D.h N :=
  ((mem_freqSet M.design.L_pos).1 hk).2.2

/-- **The ratio bound behind (C1) and (C3)**: if `|g| ≤ A(1+|ω|)^{-2β-γ}`, `γ ≥ 0`, then
`|B^h_g(k)/B^h_0(k)| ≤ C|k|^{-γ}` for all `N` and `k ∈ 𝒦_N`. -/
theorem ratio_bound {g : Freq d → ℝ} (hg : Integrable g) {A γ' : ℝ} (hγ' : 0 ≤ γ')
    (hgA : ∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-(2 * β + γ'))) :
    ∃ C, ∀ N, ∀ k ∈ D.K N, |gridB g D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k| ≤
      C * ‖freqPt D.L k‖ ^ (-γ') := by
  have hs : (d : ℝ) < 2 * β + γ' := by linarith [M.two_beta]
  obtain ⟨Cu, hCu0, hCu⟩ := M.gridB_upper hs
  obtain ⟨cl, hcl, h₀, hh₀, hlow⟩ := M.B0_lower
  set h₁ := min (min 1 ((2 - D.c) * π)) h₀
  have hh₁ : 0 < h₁ := lt_min (lt_min one_pos (by nlinarith [M.design.c_lt_one, Real.pi_pos])) hh₀
  refine bound_of_eventually (G := fun N k => ‖freqPt D.L k‖ ^ (-γ'))
    (fun N k hk => Real.rpow_pos_of_pos (M.norm_freq_pos hk) _) (C := A * Cu / cl) ?_
  filter_upwards [M.h_eventually_le hh₁] with N hN k hk
  have hB0 := (M.positivity.B0_pos N k)
  set x := ‖freqPt D.L k‖
  have hx := M.norm_freq_pos hk
  have hup := hCu N (hN.trans (min_le_left _ _)) g A hg hgA (freqPt D.L k) (M.norm_freq_le hk)
  have hlo := hlow N (hN.trans (min_le_right _ _)) (freqPt D.L k)
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hgA 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hp : 0 < (1 + x) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
  have hsplit : (1 + x) ^ (-(2 * β + γ')) = (1 + x) ^ (-(2 * β)) * (1 + x) ^ (-γ') := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  have hbr := bracket_le_norm_rpow hx hγ'
  rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
  calc |gridB g D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤ A * Cu * (1 + x) ^ (-(2 * β + γ')) := hup
    _ = A * Cu / cl * (1 + x) ^ (-γ') * (cl * (1 + x) ^ (-(2 * β))) := by
        rw [hsplit]; field_simp
    _ ≤ A * Cu / cl * x ^ (-γ') * D.B0 N k := by
        have h1 : 0 ≤ A * Cu / cl := div_nonneg (mul_nonneg hA hCu0) hcl.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hbr h1) hlo (by positivity)
          (mul_nonneg h1 (Real.rpow_nonneg hx.le _))

/-- **(C1)** on the grid, uniformly in `h`: `|a^h_j(k)| ≤ C|k|^{-γ_j}`. -/
theorem C1 : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ j, |D.a N k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j) := by
  have hj : ∀ j, ∃ C, ∀ N, ∀ k ∈ D.K N, |D.a N k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j) := fun j => by
    obtain ⟨K, hK⟩ := M.abs_b_le_gamma j
    exact M.ratio_bound (M.b_int j) (M.gamma_nonneg j) hK
  choose C hC using hj
  refine ⟨∑ j, |C j|, fun N k hk j => (hC j N k hk).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- **(C3)** on the grid, uniformly in `h`: `|ϱ^h_k| = |v^h_{R̃}(k)/B^h_0(k)| ≤ C|k|^{-γ_{J+1}}`. -/
theorem C3 : ∃ C, ∀ N, ∀ k ∈ D.K N,
    |gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k| ≤ C * ‖freqPt D.L k‖ ^ (-γR) := by
  obtain ⟨K, hK⟩ := M.abs_rem_le
  exact M.ratio_bound ((M.density.integrable M.two_beta).sub
    (integrable_finsetSum' _ fun j _ => (M.b_int j).smul (μ j))) M.gammaR_nonneg hK

end GridModelPaper

/-- **The analytic inputs of `app:grid` that remain** after (C1) and (C3) are derived from the model: the lower
rates of `D_N`, the Riemann-sum limit `H̃_N → G_c`, the uniform Lemma `lem:loc` row sums and weight concentration,
and the three Step-2 limits. -/
structure GridAnalyticInputsF (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) : Prop where
  diag_rate : ∀ j, ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ D.K N, locRowSum (D.S f N) (D.w N) (D.K N) k ≤ ρ
  loc_eps_decay : ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ D.K N,
    ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
      |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤ η₂ k
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

/-- The model and the remaining inputs give all of `GridAnalyticInputs` ((C1) and (C3) derived). -/
theorem GridModelPaper.toAnalytic {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsF D f μ e β γ) :
    GridAnalyticInputs D f μ e β γ γR where
  C1 := M.C1
  C3 := M.C3
  diag_rate := A.diag_rate
  normGram_tendsto := A.normGram_tendsto
  loc_rowSum := A.loc_rowSum
  loc_eps_decay := A.loc_eps_decay
  step2_symm := A.step2_symm
  step2_complete := A.step2_complete
  step2_conj := A.step2_conj

/-- **Theorem `thm:grid`(a)** for the paper's model, with (C1) and (C3) derived from Assumptions `ass:A`–`ass:C`
and the design: `D_N^{1/2}(μ̂^h_N - μ) ⇒ N(0, μ₀² κ_χ G_c⁻¹)`, `G_c = gridGc e β γ c ≻ 0`, under
`GridAnalyticInputsF`. -/
theorem thm_grid_a_F (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsF D f μ e β γ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_paper D f μ e β γ γR M (M.toAnalytic A) ξ hξ hY

end Microergodic
