import MLEJets.NlBetaQuFR2Class
import MLEJets.NlBetaQuFarBlocksS
import MLEJets.NlSparseNoiseRows
import GaussianLean.Approximation.LPRSeparated

/-!
# (FR2) of `cor:far`(b) for the noiseless model: `lem:nlsparse`(b) at `f₀` and at the smoothed brackets

Paper: `supp/tool_far.tex`, `lem:nlsparse`(b) (quasi-uniform designs without noise: `K = n^{1/d}𝓛^{-κ₁}`,
`R = ⌈𝓛²⌉`, `κ₁b₋ > 1`, `b₋ = (β₋ + d/2)/2`) as used in the proof of `cor:far`(b).

* **`quFR2S_of_paper`**: the named input `QuFR2S` of `quFar_blocksS`, with a rate `εₙ ≤ C𝓛^{-1-η}`, **proved** from:
  the fill distance `C_hn^{-1/d}` on `K₂` (`ass:quasi`, interior of `K₂` nonempty), `ass:nlbeta`(i) on `Θ_c × H`
  (`QuFarF`: two-sided power bounds; and the `ω`-gradient bound `|∇_ω log f| ≤ G(1+|ω|)^{-1}` at **every** `ω`, as
  stated in `ass:nlbeta`(i), with `ω ↦ log f` differentiable), evenness, and `κ₁b₋ > 1`. The statistic is the paper's:
  a taper `χ` in a ball inside `K₂`, the local-polynomial-reproduction weights of `gd-lem:lpr` on a separated
  sub-design (`exists_isLPRWeights_sub`), the band lattice `sℤ^d ∩ {K/2 ≤ |ω| ≤ K} ∩ H` (lexicographic half-space).
  The class of `lem:nlsparse`(b) is checked by `bracket_class`; the bound is `nlsparse_b_rows_unif`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Matrix MLEJets.QuFar MLEJets.FarBlocks
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

set_option maxHeartbeats 4000000 in
/-- **`lem:nlsparse`(b) for the noiseless model** (see the module docstring). -/
theorem quFR2S_of_paper (hd : 1 ≤ d) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) (hK1 : ∀ n, 1 ≤ Kd n)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {w₀ : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w₀ RΘ CF BH) {βm βp cP CP Mη G cb K₀ : ℝ}
    {Lω : (Fin q → ℝ) → P2Vec r → E → (E →L[ℝ] ℝ)}
    (hF : P.QuFarF Θc Θn H H₁ βm βp cP CP Mη G cb K₀ Lω)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {κ₁ : ℝ} (hκ₁ : 1 < κ₁ * ((βm + d / 2) / 2)) :
    ∃ a₀ Lχ : ℝ, 0 < a₀ ∧ 0 < Lχ ∧ ∃ ε : ℕ → ℝ, P.QuFR2S Kd x Θc H a₀ κ₁ Lχ (lexHalf d) ε ∧
      ∃ Cε η' : ℝ, 0 < η' ∧ ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ Cε * Lf d Kd n ^ (-1 - η') := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0' : 0 < d := by omega
  have hβ0 := hF.βrange _ hN.mem0
  have hβm : (d : ℝ) / 2 < βm := by have := hF.βlo; linarith
  have hβp : βm ≤ βp := hβ0.1.trans hβ0.2
  set a₀ : ℝ := min 1 (βm - d / 2) with ha₀
  have ha₀0 : 0 < a₀ := lt_min one_pos (by linarith)
  have ha₀1 : a₀ ≤ 1 := min_le_left _ _
  have ha₀2 : a₀ ≤ βm - d / 2 := min_le_right _ _
  set bm : ℝ := βm - a₀ / 2 with hbm
  set bq : ℝ := (βm + d / 2) / 2 with hbq
  have hbq_le : bq ≤ bm := by rw [hbq, hbm]; linarith
  have hbq0 : 0 < bq := div_pos (by linarith) two_pos
  have hκ₁0 : 0 < κ₁ := by
    by_contra h; push Not at h; nlinarith
  -- the taper
  obtain ⟨c0, hc0⟩ := hK₂
  obtain ⟨r0, hr0, hball0⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  set rr : ℝ := r0 / 4 with hrr
  have hrr0 : 0 < rr := by positivity
  obtain ⟨χ, hχ, hne, h1, hsupp, hvan⟩ := exists_taper_ball_cube c0 hrr0
  set Lχ : ℝ := 2 * rr with hLχ
  have hLχ0 : 0 < Lχ := by positivity
  have hK₁c : IsCompact (closedBall c0 rr) := isCompact_closedBall _ _
  have hball2 : closedBall c0 (2 * rr) ⊆ K₂ := fun y hy =>
    interior_subset (hball0 (by rw [mem_ball]; rw [mem_closedBall] at hy; linarith))
  -- the constants of `lem:nlsparse`(b)
  set m : ℕ := ⌈βp⌉₊ with hm
  have hmβ : 2 * βp < 2 * (m : ℝ) + 2 := by have := Nat.le_ceil βp; linarith
  set Mr : ℝ := 2 * βp with hMr
  set M : ℝ := d + 2 + κ₁ * bq with hM
  have hMd : (d : ℝ) < M := by have : 0 < κ₁ * bq := by positivity
                               linarith
  obtain ⟨C, x₀, hC, HB⟩ := nlsparse_b_rows_unif (lprCW d m) m hχ hne (fun i => c0 i - rr) hLχ0 h1 hsupp
    (Cr := CP * Real.exp 2 / cP) (Mr := Mr) (Cg := G + 2) (bm := bm) (bp := βp) (cf := cP)
    (Cf := CP * Real.exp 2) (M₁ := 2 * βp + d + 1) (a := Mr) (by
      have hCP : 0 < CP := by
        have h := (Real.exp_pos _).trans_le (hF.hi _ hN.mem0 _ hN.η0mem 0)
        exact pos_of_mul_pos_left h (by positivity)
      have := hF.cP_pos; positivity)
    (by rw [hbm]; linarith) hmβ hF.cP_pos (by
      have h := (Real.exp_pos _).le.trans (hF.hi _ hN.mem0 _ hN.η0mem 0)
      have hCP : 0 ≤ CP := nonneg_of_mul_nonneg_left h (by positivity)
      positivity) (by linarith) (by linarith) le_rfl hMd κ₁
  -- the scales
  set Λ : ℕ → ℝ := fun n => Lf d Kd n with hΛ
  have hΛt : Tendsto Λ atTop atTop := lf_tendsto hd hK
  set Ch' : ℝ := max Ch 1 with hCh'
  have hCh'0 : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set hs : ℕ → ℝ := fun n => Ch' * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) with hhs
  set εs : ℕ → ℝ := fun n => Ch' * Λ n ^ (-κ₁) with hεs
  set ε : ℕ → ℝ := fun n => C * (εs n ^ bq + Λ n ^ (-M)) with hε
  have hεsK : ∀ n, 1 ≤ Λ n → hs n * KF κ₁ (Λ n) = εs n := by
    intro n hn
    have hK0 : (0 : ℝ) < Kd n := by exact_mod_cast hK1 n
    have hΛ0 : 0 < Λ n := by linarith
    have he : Real.exp (Λ n) = (Kd n : ℝ) ^ (1 / (d : ℝ)) := by
      rw [Real.rpow_def_of_pos hK0]; simp only [hΛ, Lf]; ring_nf
    simp only [hhs, hεs, KF]
    rw [he, Real.rpow_neg hΛ0.le]
    have : (Kd n : ℝ) ^ (-(1 / (d : ℝ))) * (Kd n : ℝ) ^ (1 / (d : ℝ)) = 1 := by
      rw [← Real.rpow_add hK0]; simp
    calc Ch' * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) * ((Λ n ^ κ₁)⁻¹ * (Kd n : ℝ) ^ (1 / (d : ℝ)))
        = Ch' * (Λ n ^ κ₁)⁻¹ * ((Kd n : ℝ) ^ (-(1 / (d : ℝ))) * (Kd n : ℝ) ^ (1 / (d : ℝ))) := by ring
      _ = Ch' * (Λ n ^ κ₁)⁻¹ := by rw [this, mul_one]
  have hεst : Tendsto εs atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hκ₁0).comp hΛt).const_mul Ch'
    rw [mul_zero] at this; exact this
  have hhst : Tendsto hs atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hK).const_mul Ch'
    rw [mul_zero] at this; exact this
  have hM4 : 0 < 4 * markovConst d m := by have := one_le_markovConst (d := d) (m := m); linarith
  refine ⟨a₀, Lχ, ha₀0, hLχ0, ε, ?_, ?_⟩
  · -- `QuFR2S`
    filter_upwards [hfill, hΛt.eventually_ge_atTop (max 1 x₀), ((KF_tendsto κ₁).comp hΛt).eventually_ge_atTop 1,
      hεst.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hhst.eventually (Iic_mem_nhds (div_pos hrr0 hM4))] with n hfn hΛn hKn hεn hhn
    have hΛ1 : 1 ≤ Λ n := (le_max_left _ _).trans hΛn
    have hx₀ : x₀ ≤ Λ n := (le_max_right _ _).trans hΛn
    have hK0 : (0 : ℝ) < Kd n := by exact_mod_cast hK1 n
    have hh0 : 0 < hs n := mul_pos hCh'0 (Real.rpow_pos_of_pos hK0 _)
    have hεsn : hs n * KF κ₁ (Λ n) = εs n := hεsK n hΛ1
    have hhε : hs n ≤ εs n := by
      rw [← hεsn]; exact le_mul_of_one_le_right hh0.le hKn
    have hεs0 : 0 < εs n := lt_of_lt_of_le hh0 hhε
    have hεs1 : εs n ≤ 1 / 2 := hεn
    -- LPR weights on a separated sub-design
    have hfill' : ∀ y ∈ K₂, ∃ j, dist (x n j) y ≤ hs n := by
      intro y hy
      obtain ⟨j, hj⟩ := hfn y hy
      refine ⟨j, hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hK0.le _))⟩
    have hball' : ∀ z ∈ closedBall c0 rr, closedBall z (4 * markovConst d m * hs n) ⊆ K₂ := by
      intro z hz y hy
      refine hball2 ?_
      rw [mem_closedBall] at hz hy ⊢
      have h4 : 4 * markovConst d m * hs n ≤ rr := by
        have := hhn; rw [le_div_iff₀ hM4] at this; linarith
      linarith [dist_triangle y z c0]
    obtain ⟨k, e, u, he, -, hW⟩ := exists_isLPRWeights_sub m (x n) hh0 (closedBall c0 rr) K₂
      measurableSet_closedBall hfill' hball'
    set R : ℕ := ⌈Λ n ^ 2⌉₊ with hR
    have hR0 : 0 < R := Nat.ceil_pos.2 (by nlinarith)
    have hΛR : Λ n ≤ R := by
      have : Λ n ≤ Λ n ^ 2 := by nlinarith
      exact this.trans (Nat.le_ceil _)
    have hKε : (Λ n ^ κ₁)⁻¹ * Real.exp (Λ n) ≤ εs n / hs n := by
      rw [← hεsn, mul_div_cancel_left₀ _ hh0.ne']; rfl
    have hsF : sF Lχ (Λ n) = 2 * Real.pi * R / Lχ := rfl
    refine ⟨extRows e (fun k => nlRows χ u (lcPt d (sF Lχ (Λ n)) k)), tN2 χ / 2,
      by have := tN2_pos hχ hne; positivity, fun S hS => ⟨?_, fun θ hθ η hη a ha0 ha => ?_⟩⟩
    · -- at `f₀`
      have hf0eq : (fun ω => Real.exp (P.ℓ P.ϑ0 P.η0 ω) * Real.exp (0 * brS ω)) = P.f0 := by
        funext ω; simp [f0]
      have hg := (hgradAll _ hN.mem0 _ hN.η0mem)
      obtain ⟨hDR, hLG, hev, hlo, hup⟩ := bracket_class hg.1 hg.2 (fun ω => P.even _ _ ω) hF.cP_pos
        (hF.lo _ hN.mem0 _ hN.η0mem) (hF.hi _ hN.mem0 _ hN.η0mem) le_rfl zero_le_one
        (by linarith [hβ0.1]) (by rw [hMr]; linarith [hβ0.2]) (Mr := Mr)
      rw [hf0eq] at hDR hLG
      have hev' : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0, P.even]
      have hlo' : ∀ ω, cP * (1 + ‖ω‖) ^ (-(2 * (P.ϑ0 P.iβ - 0 / 2))) ≤ P.f0 ω := fun ω => by
        have := hlo ω; simpa [f0] using this
      have hup' : ∀ ω, P.f0 ω ≤ CP * Real.exp 2 * (1 + ‖ω‖) ^ (-(2 * (P.ϑ0 P.iβ - 0 / 2))) := fun ω => by
        have := hup ω; simpa [f0] using this
      have hb1 : bm ≤ P.ϑ0 P.iβ - 0 / 2 := by rw [hbm]; linarith [hβ0.1]
      have hb2 : P.ϑ0 P.iβ - 0 / 2 ≤ βp := by linarith [hβ0.2]
      have key := HB _ hb1 hb2 P.f0 hDR hLG hev' hlo' hup' (fun i => x n (e i)) u (closedBall c0 rr) (hs n) _ hW
        hK₁c hvan hh0 R hR0 hx₀ hhε hεs1 hΛR hKε (lexHalf d) (e0 hd0') (halfSpaceLike_lex hd0') S hS
      unfold nrmCov
      rw [rowsOn_extRows_specCov]
      refine key.trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC
      exact Real.rpow_le_rpow_of_exponent_ge hεs0 (by linarith) (by linarith)
    · -- at the smoothed brackets
      have hg := hgradAll θ hθ η hη
      have hβθ := hF.βrange θ hθ
      obtain ⟨hDR, hLG, hev, hlo, hup⟩ := bracket_class hg.1 hg.2 (fun ω => P.even _ _ ω) hF.cP_pos
        (hF.lo θ hθ η hη) (hF.hi θ hθ η hη) ha0 (ha.trans ha₀1) (by linarith [ha.trans ha₀2])
        (by rw [hMr]; linarith [hβθ.2]) (Mr := Mr)
      have hb1 : bm ≤ θ P.iβ - a / 2 := by rw [hbm]; linarith [hβθ.1]
      have hb2 : θ P.iβ - a / 2 ≤ βp := by linarith [hβθ.2]
      have key := HB _ hb1 hb2 _ hDR hLG hev hlo hup (fun i => x n (e i)) u (closedBall c0 rr) (hs n) _ hW
        hK₁c hvan hh0 R hR0 hx₀ hhε hεs1 hΛR hKε (lexHalf d) (e0 hd0') (halfSpaceLike_lex hd0') S hS
      unfold nrmCov
      rw [rowsOn_extRows_specCov]
      refine key.trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC
      exact Real.rpow_le_rpow_of_exponent_ge hεs0 (by linarith) (by linarith)
  · -- the rate
    set η' : ℝ := (κ₁ * bq - 1) / 2 with hη'
    have hη'0 : 0 < η' := by rw [hη']; linarith
    refine ⟨C * (Ch' ^ bq + 1), η', hη'0, ?_⟩
    filter_upwards [hΛt.eventually_ge_atTop 1] with n hn
    have hΛ0 : 0 < Λ n := by linarith
    have hpos1 : 0 ≤ εs n ^ bq := Real.rpow_nonneg (by positivity) _
    have hpos2 : 0 ≤ Λ n ^ (-M) := Real.rpow_nonneg hΛ0.le _
    refine ⟨mul_nonneg hC (add_nonneg hpos1 hpos2), ?_⟩
    have e1 : εs n ^ bq = Ch' ^ bq * Λ n ^ (-(κ₁ * bq)) := by
      simp only [hεs]
      rw [Real.mul_rpow hCh'0.le (Real.rpow_nonneg hΛ0.le _), ← Real.rpow_mul hΛ0.le]; ring_nf
    have h1 : Λ n ^ (-(κ₁ * bq)) ≤ Λ n ^ (-1 - η') :=
      Real.rpow_le_rpow_of_exponent_le hn (by rw [hη']; linarith)
    have hκbq : 0 < κ₁ * bq := by positivity
    have h2 : Λ n ^ (-M) ≤ Λ n ^ (-1 - η') :=
      Real.rpow_le_rpow_of_exponent_le hn (by rw [hM, hη']; linarith)
    have hCh0 : 0 ≤ Ch' ^ bq := Real.rpow_nonneg hCh'0.le _
    show C * (εs n ^ bq + Λ n ^ (-M)) ≤ C * (Ch' ^ bq + 1) * Lf d Kd n ^ (-1 - η')
    have hL : Lf d Kd n = Λ n := rfl
    rw [hL, e1]
    have : Ch' ^ bq * Λ n ^ (-(κ₁ * bq)) + Λ n ^ (-M) ≤ (Ch' ^ bq + 1) * Λ n ^ (-1 - η') := by
      have := mul_le_mul_of_nonneg_left h1 hCh0
      nlinarith
    calc C * (Ch' ^ bq * Λ n ^ (-(κ₁ * bq)) + Λ n ^ (-M)) ≤ C * ((Ch' ^ bq + 1) * Λ n ^ (-1 - η')) :=
          mul_le_mul_of_nonneg_left this hC
      _ = C * (Ch' ^ bq + 1) * Λ n ^ (-1 - η') := by ring

end NlBetaFamily

end MLEJets.NlBeta
