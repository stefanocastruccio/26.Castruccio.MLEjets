import MLEJets.Bridge.P3L2NuisBase
/-!
# Part 3: `thm:nuislan`(a), first display, on the folded model (known smoothness, `L²` route)

`Δ_h{J_h(η) - J_h(η₀)}Δ_h → 0`, with `J_h(η) = c_D/2∫_{C_h} s^η(s^η)ᵀ` the Whittle information at `(ϑ₀,η)`
(`(M.rebase η _).Jmat c_D`), following the proof of `thm:nuislan`(a):

* `tendsto_cross_mEnv`: `Δ_aΔ_b∫_{C_h} m_am_bm_{γ'} → 0` from (e2), (e3b) of the grid envelope system, by splitting
  at `|ω|_∞ = A` (`m_{γ'} ≤ (1+A)^{-γ'}` outside, `Δ_aΔ_bm_am_b ≤ (Δ_a²m_a²+Δ_b²m_b²)/2`);
* `nuis_sym_bound`: `|s^η_a| ≤ C_bm_a` and `|s^η_as^η_b - s_as_b| ≤ Km_am_bm_{γ'}` (`lem:pc-symb`(c) and the
  quotient rule): from `nuis_integrated` for `l2RepN` (`HN1seg`, Assumption (H)(i)), `fold_value_div_le` and
  `fold_ratio_bounds`;
* `tendsto_nuis_Jmat`: the first display of (a);
* `P3_thm_nuislan_paper_full`: **`thm:nuislan`** (a) both displays, (b), (c) at every `η ∈ H'`, no named input.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On `C_h`, `m_γ(ω) = (1+|ω|_∞)^{-γ}`. -/
lemma mEnv_eq_of_mem_gridCube {h : ℝ} (hh : 0 < h) (γ : ℝ) {ω : Fin d → ℝ} (hω : ω ∈ gridCube h 0) :
    mEnv h γ ω = (1 + ‖ω‖) ^ (-γ) := by
  have hn : ‖ω‖ ≤ π / h := by
    have := (mem_gridCube (d := d) (h := h) (δ := 0) (by simp; positivity)).1 hω; simpa using this
  have := infDist_dualLattice_eq hh ω 0 (by simpa using hn)
  unfold mEnv; rw [this]; simp

/-- `Δₙ → 0` from (e3b) (`m_γ(0) = 1`). -/
lemma gridEnvSys_Δ_le {h : ℕ → ℝ} {g : ℝ} {Δ : ℕ → ℝ} {A : ℝ}
    (hE : GridEnvSys (d := d) h (fun n => mEnv (h n) g) Δ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Δ n ≤ ε := by
  filter_upwards [hE.e3b ε hε] with n hn
  have h0 : mEnv (h n) g (0 : Fin d → ℝ) = 1 := by
    have hm : (0 : Fin d → ℝ) ∈ dualLattice (h n) := ⟨0, by funext i; simp [intVec]⟩
    unfold mEnv; rw [Metric.infDist_zero_of_mem hm]; simp
  simpa [h0] using hn 0

lemma isFiniteMeasure_gridCube (h : ℝ) : IsFiniteMeasure (volume.restrict (gridCube (d := d) h 0)) :=
  isFiniteMeasure_restrict.2 (by unfold gridCube; exact measure_Icc_lt_top.ne)

/-- **`Δ_aΔ_b∫_{C_h} m_am_bm_{γ'} → 0`** (proof of `thm:nuislan`(a): split at `|ω|_∞ = A`, then `A → ∞`). -/
theorem tendsto_cross_mEnv {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) {ga gb γ' : ℝ} (hga : 0 ≤ ga) (hgb : 0 ≤ gb)
    (hγ' : 0 < γ') {Δa Δb : ℕ → ℝ} (hΔa : ∀ n, 0 < Δa n) (hΔb : ∀ n, 0 < Δb n) {Aa Ab : ℝ}
    (hEa : GridEnvSys (d := d) h (fun n => mEnv (h n) ga) Δa Aa)
    (hEb : GridEnvSys (d := d) h (fun n => mEnv (h n) gb) Δb Ab) :
    Tendsto (fun n => Δa n * Δb n * ∫ ω in gridCube (d := d) (h n) 0,
      mEnv (h n) ga ω * mEnv (h n) gb ω * mEnv (h n) γ' ω) atTop (𝓝 0) := by
  obtain ⟨Ca, hCa⟩ := hEa.e2
  obtain ⟨Cb, hCb⟩ := hEb.e2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hT : Tendsto (fun A : ℝ => (1 + A) ^ (-γ') * (|Ca| + |Cb|)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hγ').comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).mul_const
      (|Ca| + |Cb|)
    simpa using this
  obtain ⟨A, hA0, hAε⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_order.1 hT).2 _ (half_pos hε))).exists
  set S : Set (Fin d → ℝ) := Metric.closedBall 0 A
  set V := volume.real S
  have hV : 0 ≤ V := measureReal_nonneg
  have hδ : 0 < ε / (2 * (V + 1)) := by positivity
  filter_upwards [gridEnvSys_Δ_le hEa 1 one_pos, gridEnvSys_Δ_le hEb _ hδ] with n hna hnb
  set G := gridCube (d := d) (h n) 0
  haveI := isFiniteMeasure_gridCube (d := d) (h n)
  set p := (1 + A) ^ (-γ')
  have hp : 0 ≤ p := by positivity
  set ma := mEnv (h n) ga
  set mb := mEnv (h n) gb
  set mw := mEnv (h n) γ'
  have hma : ∀ ω, 0 ≤ ma ω ∧ ma ω ≤ 1 := fun ω => ⟨mEnv_nonneg _ _ _, mEnv_le_one hga _⟩
  have hmb : ∀ ω, 0 ≤ mb ω ∧ mb ω ≤ 1 := fun ω => ⟨mEnv_nonneg _ _ _, mEnv_le_one hgb _⟩
  have hmw : ∀ ω, 0 ≤ mw ω ∧ mw ω ≤ 1 := fun ω => ⟨mEnv_nonneg _ _ _, mEnv_le_one hγ'.le _⟩
  have ha0 := (hΔa n).le
  have hb0 := (hΔb n).le
  have hcont : ∀ g : ℝ, Continuous (mEnv (d := d) (h n) g) := fun g => continuous_mEnv _ _
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  -- the pointwise split
  have hpt : ∀ ω ∈ G, Δa n * Δb n * (ma ω * mb ω * mw ω) ≤
      Δa n * Δb n * S.indicator 1 ω + (p / 2 * (Δa n ^ 2 * ma ω ^ 2) + p / 2 * (Δb n ^ 2 * mb ω ^ 2)) := by
    intro ω hω
    have hab := mul_nonneg ha0 hb0
    have hX : 0 ≤ ma ω * mb ω := mul_nonneg (hma ω).1 (hmb ω).1
    by_cases hin : ω ∈ S
    · rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]
      have h1 : ma ω * mb ω * mw ω ≤ 1 := by
        have := mul_le_one₀ (mul_le_one₀ (hma ω).2 (hmb ω).1 (hmb ω).2) (hmw ω).1 (hmw ω).2; simpa using this
      have h2 : 0 ≤ p / 2 * (Δa n ^ 2 * ma ω ^ 2) + p / 2 * (Δb n ^ 2 * mb ω ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hab]
    · rw [Set.indicator_of_notMem hin, mul_zero, zero_add]
      have hA : A < ‖ω‖ := by
        simpa [S, Metric.mem_closedBall, dist_zero_right] using hin
      have hw : mw ω ≤ p := by
        show mEnv (h n) γ' ω ≤ (1 + A) ^ (-γ')
        rw [mEnv_eq_of_mem_gridCube (hh n) γ' hω]
        exact rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      have hamgm : Δa n * Δb n * (ma ω * mb ω) ≤ (Δa n ^ 2 * ma ω ^ 2 + Δb n ^ 2 * mb ω ^ 2) / 2 := by
        nlinarith [sq_nonneg (Δa n * ma ω - Δb n * mb ω)]
      have hY : 0 ≤ Δa n * Δb n * (ma ω * mb ω) := mul_nonneg hab hX
      calc Δa n * Δb n * (ma ω * mb ω * mw ω) = Δa n * Δb n * (ma ω * mb ω) * mw ω := by ring
        _ ≤ Δa n * Δb n * (ma ω * mb ω) * p := mul_le_mul_of_nonneg_left hw hY
        _ ≤ (Δa n ^ 2 * ma ω ^ 2 + Δb n ^ 2 * mb ω ^ 2) / 2 * p := mul_le_mul_of_nonneg_right hamgm hp
        _ = _ := by ring
  have iInd : Integrable (S.indicator (1 : (Fin d → ℝ) → ℝ)) (volume.restrict G) :=
    (integrable_const (1 : ℝ)).indicator hS
  have iA : Integrable (fun ω => p / 2 * (Δa n ^ 2 * ma ω ^ 2)) (volume.restrict G) :=
    ((integrableOn_gridCube ((hcont ga).pow 2) (h n) 0).const_mul _).const_mul _
  have iB : Integrable (fun ω => p / 2 * (Δb n ^ 2 * mb ω ^ 2)) (volume.restrict G) :=
    ((integrableOn_gridCube ((hcont gb).pow 2) (h n) 0).const_mul _).const_mul _
  have iL : Integrable (fun ω => Δa n * Δb n * (ma ω * mb ω * mw ω)) (volume.restrict G) :=
    (integrableOn_gridCube (((hcont ga).mul (hcont gb)).mul (hcont γ')) (h n) 0).const_mul _
  have hInd : (∫ ω in G, S.indicator 1 ω) ≤ V := by
    rw [integral_indicator_one hS, measureReal_restrict_apply hS]
    exact measureReal_mono Set.inter_subset_left (measure_closedBall_lt_top).ne
  have hIa : Δa n ^ 2 * (∫ ω in G, ma ω ^ 2) ≤ |Ca| := (hCa n).trans (le_abs_self _)
  have hIb : Δb n ^ 2 * (∫ ω in G, mb ω ^ 2) ≤ |Cb| := (hCb n).trans (le_abs_self _)
  have hmain : Δa n * Δb n * (∫ ω in G, ma ω * mb ω * mw ω) ≤
      Δa n * Δb n * V + p / 2 * (|Ca| + |Cb|) := by
    rw [← integral_const_mul]
    have iR : Integrable (fun ω => Δa n * Δb n * S.indicator 1 ω +
        (p / 2 * (Δa n ^ 2 * ma ω ^ 2) + p / 2 * (Δb n ^ 2 * mb ω ^ 2))) (volume.restrict G) :=
      (iInd.const_mul (Δa n * Δb n)).add (iA.add iB)
    have e : ∫ ω in G, (Δa n * Δb n * S.indicator 1 ω +
            (p / 2 * (Δa n ^ 2 * ma ω ^ 2) + p / 2 * (Δb n ^ 2 * mb ω ^ 2))) =
        Δa n * Δb n * (∫ ω in G, S.indicator 1 ω) +
            (p / 2 * (Δa n ^ 2 * ∫ ω in G, ma ω ^ 2) + p / 2 * (Δb n ^ 2 * (∫ ω in G, mb ω ^ 2))) := by
      have iI' : Integrable (fun ω => Δa n * Δb n * S.indicator 1 ω) (volume.restrict G) :=
        iInd.const_mul _
      have iAB : Integrable (fun ω => p / 2 * (Δa n ^ 2 * ma ω ^ 2) + p / 2 * (Δb n ^ 2 * mb ω ^ 2))
        (volume.restrict G) := iA.add iB
      rw [integral_add iI' iAB, integral_add iA iB]
      simp only [integral_const_mul]
    have hab := mul_nonneg ha0 hb0
    calc ∫ ω in G, Δa n * Δb n * (ma ω * mb ω * mw ω)
        ≤ ∫ ω in G, (Δa n * Δb n * S.indicator 1 ω +
            (p / 2 * (Δa n ^ 2 * ma ω ^ 2) + p / 2 * (Δb n ^ 2 * mb ω ^ 2))) :=
          setIntegral_mono_on iL iR (by unfold G gridCube; exact measurableSet_Icc) hpt
      _ = _ := e
      _ ≤ Δa n * Δb n * V + (p / 2 * |Ca| + p / 2 * |Cb|) :=
          add_le_add (mul_le_mul_of_nonneg_left hInd hab)
            (add_le_add (mul_le_mul_of_nonneg_left hIa (by positivity : (0 : ℝ) ≤ p / 2))
              (mul_le_mul_of_nonneg_left hIb (by positivity : (0 : ℝ) ≤ p / 2)))
      _ = _ := by ring
  have hnn : 0 ≤ Δa n * Δb n * (∫ ω in G, ma ω * mb ω * mw ω) :=
    mul_nonneg (mul_nonneg ha0 hb0) (setIntegral_nonneg (by unfold G gridCube; exact measurableSet_Icc)
      fun ω _ => mul_nonneg (mul_nonneg (hma ω).1 (hmb ω).1) (hmw ω).1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have h1 : Δa n * Δb n * V ≤ ε / 2 := by
    have : Δa n * Δb n ≤ ε / (2 * (V + 1)) :=
      (mul_le_mul_of_nonneg_right hna hb0).trans (by rw [one_mul]; exact hnb)
    calc Δa n * Δb n * V ≤ ε / (2 * (V + 1)) * V := mul_le_mul_of_nonneg_right this hV
      _ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : p / 2 * (|Ca| + |Cb|) < ε / 2 := by
    have : p * (|Ca| + |Cb|) < ε / 2 := hAε
    nlinarith [abs_nonneg Ca, abs_nonneg Cb]
  linarith

/-- The quotient rule bound of `lem:pc-symb`(c): with `ρ = z/z₀ ≥ κ`, `|g₀/z₀| ≤ C_bm`, `|ρ - 1| ≤ Km'` and
`|g/z₀ - g₀/z₀| ≤ Lmm'`, `|g/z - g₀/z₀| ≤ (L + C_bK)/κ · mm'`. -/
lemma quot_diff_bound {g g0 z z0 ma mw Cb L K κ : ℝ} (hz0 : 0 < z0) (hκ : 0 < κ) (hρ : κ ≤ z / z0)
    (hm : 0 ≤ ma) (hmw : 0 ≤ mw) (hCb : 0 ≤ Cb) (h2 : |g0 / z0| ≤ Cb * ma) (h4 : |z / z0 - 1| ≤ K * mw)
    (h5 : |g / z0 - g0 / z0| ≤ L * (ma * mw)) : |g / z - g0 / z0| ≤ (L + Cb * K) / κ * (ma * mw) := by
  set ρ := z / z0 with hρdef
  have hρ0 : 0 < ρ := lt_of_lt_of_le hκ hρ
  have hz : z = ρ * z0 := by rw [hρdef]; field_simp
  have key : g / z - g0 / z0 = ((g / z0 - g0 / z0) - g0 / z0 * (ρ - 1)) / ρ := by
    rw [hz]; field_simp; ring
  have hnum : |(g / z0 - g0 / z0) - g0 / z0 * (ρ - 1)| ≤ L * (ma * mw) + Cb * ma * (K * mw) := by
    refine (abs_sub _ _).trans (add_le_add h5 ?_)
    rw [abs_mul]; exact mul_le_mul h2 h4 (abs_nonneg _) (mul_nonneg hCb hm)
  rw [key, abs_div, abs_of_pos hρ0]
  have hN0 : 0 ≤ L * (ma * mw) + Cb * ma * (K * mw) := (abs_nonneg _).trans hnum
  calc |(g / z0 - g0 / z0) - g0 / z0 * (ρ - 1)| / ρ ≤ (L * (ma * mw) + Cb * ma * (K * mw)) / ρ :=
        div_le_div_of_nonneg_right hnum hρ0.le
    _ ≤ (L * (ma * mw) + Cb * ma * (K * mw)) / κ := div_le_div_of_nonneg_left hN0 hκ hρ
    _ = _ := by ring

/-- `|xy - x₀y₀| ≤ |x - x₀||y| + |x₀||y - y₀|`, with bounds. -/
lemma prod_diff_bound {x y x0 y0 Da Db Ca Cb : ℝ} (hx : |x - x0| ≤ Da) (hy : |y - y0| ≤ Db) (hy' : |y| ≤ Cb)
    (hx0 : |x0| ≤ Ca) : |x * y - x0 * y0| ≤ Da * Cb + Ca * Db := by
  have e : x * y - x0 * y0 = (x - x0) * y + x0 * (y - y0) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul hx hy' (abs_nonneg _) ((abs_nonneg _).trans hx)
  · exact mul_le_mul hx0 hy (abs_nonneg _) ((abs_nonneg _).trans hx0)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- **The nuisance symbol bounds** (proof of `thm:nuislan`(a), `lem:pc-symb`(c) and the quotient rule): with
`s^η_a = (∂_af_{ϑ₀,η})_h/f_{ϑ₀,η,h}` (the score symbol of the rebased model), `|s^η_a|, |s_a| ≤ C_bm_a` and, for large
`n`, `|s^η_as^η_b - s_as_b| ≤ Km_am_bm_{γ'}`; from Assumption (H)(i) (`P3AssN`) through `HN1seg` of `l2RepN`
(`nuis_integrated`), `fold_value_div_le` and `fold_ratio_bounds`. -/
theorem nuis_sym_bound {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hN : P3AssN M H' γ' CN dηf dηd)
    {η : P3Vec r} (hη : η ∈ H') :
    ∃ Cb K : ℝ, 0 ≤ Cb ∧ 0 ≤ K ∧
      (∀ n a ω, |(M.rebase η (hN.slice η hη)).sym0 n a ω| ≤ Cb * mEnv (M.h n) (M.γ a) ω ∧
        |M.sym0 n a ω| ≤ Cb * mEnv (M.h n) (M.γ a) ω) ∧
      ∀ᶠ n in atTop, ∀ a b ω,
        |(M.rebase η (hN.slice η hη)).sym0 n a ω * (M.rebase η (hN.slice η hη)).sym0 n b ω -
          M.sym0 n a ω * M.sym0 n b ω| ≤
          K * (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω * mEnv (M.h n) γ' ω) := by
  set R := M.l2RepN (M.KN CN)
  obtain ⟨K, hK0, hKev⟩ := R.nuis_integrated (fun x => wN_nonneg γ' _) (l2RepN_hN1seg hN le_rfl hη)
  have hD := p3DensU_of_assAB M.hAB (fun _ _ e => (M.ϑ0, e)) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) H' (fun _ _ _ e he => hN.slice e he)
  have hK := M.foldOneConst_pos
  have hc := hD.c_pos
  set C1 := foldOneConst M.C M.s d
  set c' := M.c * (max 1 √d) ^ (-M.s)
  set Cb := M.A * (C1 / c')
  have hCb : 0 ≤ Cb := mul_nonneg hD.A_nonneg (div_nonneg hK.le hc.le)
  set κ := c' / C1
  have hκ : 0 < κ := div_pos hc hK
  have hsym : ∀ e ∈ H', ∀ n a ω, |foldSum (M.h n) (M.dθ (M.ϑ0, e) a) ω / foldSum (M.h n) (M.fθ (M.ϑ0, e)) ω| ≤
      Cb * mEnv (M.h n) (M.γ a) ω := fun e he n a ω =>
    fold_value_div_le hD.c_pos (hD.lo n 0 trivial e he) (hD.hi n 0 trivial e he) (hD.lo n 0 trivial e he)
      (hD.hi n 0 trivial e he) hD.s_gt (hD.γ_nonneg a) (M.hh n) (M.hh1 n) hD.A_nonneg (hD.d1 n 0 trivial e he a) ω
  have hKN : 0 ≤ M.KN CN := mul_nonneg hN.CN_nonneg (div_nonneg hK.le hc.le)
  set L := ‖η - M.η0‖ * M.KN CN
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) hKN
  set K2 := (L + Cb * K) / κ
  have hK2 : 0 ≤ K2 := div_nonneg (add_nonneg hL (mul_nonneg hCb hK0)) hκ.le
  refine ⟨Cb, K2 * Cb + Cb * K2, hCb, by positivity,
    fun n a ω => ⟨hsym η hη n a ω, hsym M.η0 hN.η0_mem n a ω⟩, ?_⟩
  filter_upwards [hKev] with n hn
  have hdiff : ∀ a ω, |(M.rebase η (hN.slice η hη)).sym0 n a ω - M.sym0 n a ω| ≤
      K2 * (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) γ' ω) := by
    intro a ω
    set x : E × Fin 2 := (WithLp.toLp 2 ω, 0)
    have h4 : |R.r n 0 η x| ≤ K * wN γ' (R.ρ n x) := (hn x).1
    have h5 : |R.dr n a 0 η x - R.dr n a 0 M.η0 x| ≤ ‖η - M.η0‖ * (R.M n a x * wN γ' (R.ρ n x)) := (hn x).2 a
    have hρx : wN γ' (R.ρ n x) = mEnv (M.h n) γ' ω := wN_l2RhoD γ' M.h n x
    have hr : R.r n 0 η x = foldSum (M.h n) (M.fθ (M.ϑ0, η)) ω / M.Zc n ω - 1 := by
      rw [l2RepN_r, ptS_slice (hN.slice η hη)]
    have hdr : ∀ e ∈ H', R.dr n a 0 e x =
        M.Δ n a * (foldSum (M.h n) (M.dθ (M.ϑ0, e) a) ω / M.Zc n ω) := fun e he => by
      show M.DrC n 0 e x (Pi.single a 1) = _
      rw [DrC_single, ptS_slice (hN.slice e he)]; exact mul_div_assoc _ _ _
    have hM : R.M n a x = M.KN CN * (M.Δ n a * mEnv (M.h n) (M.γ a) ω) := rfl
    rw [hr, hρx] at h4
    rw [hdr η hη, hdr M.η0 hN.η0_mem, hM, hρx, ← mul_sub, abs_mul, abs_of_pos (M.Δ_pos n a)] at h5
    have h5' : |foldSum (M.h n) (M.dθ (M.ϑ0, η) a) ω / M.Zc n ω -
        foldSum (M.h n) (M.dθ (M.ϑ0, M.η0) a) ω / M.Zc n ω| ≤ L * (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) γ' ω) := by
      refine le_of_mul_le_mul_left ?_ (M.Δ_pos n a)
      calc M.Δ n a * |_| ≤ _ := h5
        _ = _ := by ring
    obtain ⟨hZ0, hlo, -⟩ := fold_ratio_bounds hD.c_pos (hD.lo n 0 trivial η hη) (hD.hi n 0 trivial η hη)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (M.hh n) (M.hh1 n) ω
    exact quot_diff_bound (z0 := M.Zc n ω) hZ0 hκ hlo (mEnv_nonneg _ _ _) (mEnv_nonneg _ _ _) hCb
      (hsym M.η0 hN.η0_mem n a ω) h4 h5'
  intro a b ω
  have hm := fun c => mEnv_nonneg (d := d) (M.h n) (M.γ c) ω
  have hmw := mEnv_nonneg (d := d) (M.h n) γ' ω
  have hb1 : |(M.rebase η (hN.slice η hη)).sym0 n b ω| ≤ Cb * mEnv (M.h n) (M.γ b) ω := hsym η hη n b ω
  have hb0 : |M.sym0 n a ω| ≤ Cb * mEnv (M.h n) (M.γ a) ω := hsym M.η0 hN.η0_mem n a ω
  refine (prod_diff_bound (hdiff a ω) (hdiff b ω) hb1 hb0).trans (le_of_eq ?_)
  ring

/-- **`thm:nuislan`(a), first display**: `Δ_h{J_h(η) - J_h(η₀)}Δ_h → 0`, for any norming `Δ_h` with the grid
envelope system (e2), (e3b) (`J_h(η) = (M.rebase η _).Jmat c_D`, the Whittle information at `(ϑ₀,η)`). -/
theorem tendsto_nuis_Jmat {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hN : P3AssN M H' γ' CN dηf dηd)
    {η : P3Vec r} (hη : η ∈ H') (cD : ℝ) {Δ : ℕ → Fin q → ℝ} (hΔ : ∀ n a, 0 < Δ n a) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => Δ n a) Aex) :
    Tendsto (fun n => P3norm (Δ n) ((M.rebase η (hN.slice η hη)).Jmat cD n - M.Jmat cD n)) atTop (𝓝 0) := by
  obtain ⟨Cb, K, hCb, hK, hbd, hev⟩ := nuis_sym_bound hN hη
  set M1 := M.rebase η (hN.slice η hη)
  have hγ' : 0 < γ' := by
    have h1 := hN.γ'_gt; have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  have hT := (tendsto_cross_mEnv (d := d) M.hh (M.hAB.γ_nonneg a) (M.hAB.γ_nonneg b) hγ' (fun n => hΔ n a)
    (fun n => hΔ n b) (hES a) (hES b)).const_mul (|cD| / 2 * K)
  rw [mul_zero] at hT
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [hev] with n hn
  haveI := isFiniteMeasure_gridCube (d := d) (M.h n)
  have hmeas : ∀ e, (M.ϑ0, e) ∈ M.Θ' → ∀ c, Measurable (fun ω => foldSum (M.h n) (M.dθ (M.ϑ0, e) c) ω /
      foldSum (M.h n) (M.fθ (M.ϑ0, e)) ω) := fun e he c =>
    (measurable_foldSum (M.dθ_meas _ he c) _).div (measurable_foldSum (M.fθ_meas _ he) _)
  have hm1 : ∀ c, Measurable (M1.sym0 n c) := fun c => hmeas η (hN.slice η hη) c
  have hm0 : ∀ c, Measurable (M.sym0 n c) := fun c => hmeas M.η0 M.mem0 c
  have hb1 : ∀ c ω, |M1.sym0 n c ω| ≤ Cb := fun c ω =>
    (hbd n c ω).1.trans (mul_le_of_le_one_right hCb (mEnv_le_one (M.hAB.γ_nonneg c) ω))
  have hb0 : ∀ c ω, |M.sym0 n c ω| ≤ Cb := fun c ω =>
    (hbd n c ω).2.trans (mul_le_of_le_one_right hCb (mEnv_le_one (M.hAB.γ_nonneg c) ω))
  have i1 : Integrable (fun ω => M1.sym0 n a ω * M1.sym0 n b ω) (volume.restrict (gridCube (d := d) (M.h n) 0)) :=
    Integrable.of_bound ((hm1 a).mul (hm1 b)).aestronglyMeasurable (Cb * Cb) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb1 a ω) (hb1 b ω) (abs_nonneg _) hCb)
  have i0 : Integrable (fun ω => M.sym0 n a ω * M.sym0 n b ω) (volume.restrict (gridCube (d := d) (M.h n) 0)) :=
    Integrable.of_bound ((hm0 a).mul (hm0 b)).aestronglyMeasurable (Cb * Cb) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb0 a ω) (hb0 b ω) (abs_nonneg _) hCb)
  have hcont : ∀ g : ℝ, Continuous (mEnv (d := d) (M.h n) g) := fun g => continuous_mEnv _ _
  have iE := integrableOn_gridCube (((hcont (M.γ a)).mul (hcont (M.γ b))).mul (hcont γ')) (M.h n) 0
  have hI : |∫ ω in gridCube (d := d) (M.h n) 0, (M1.sym0 n a ω * M1.sym0 n b ω - M.sym0 n a ω * M.sym0 n b ω)| ≤
      K * ∫ ω in gridCube (d := d) (M.h n) 0,
        mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω * mEnv (M.h n) γ' ω := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (iE.const_mul K) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hn a b ω)
  rw [P3norm_apply, Matrix.sub_apply, Real.norm_eq_abs]
  show |Δ n a * (cD / 2 * (∫ ω in gridCube (d := d) (M.h n) 0, M1.sym0 n a ω * M1.sym0 n b ω) -
    cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0, M.sym0 n a ω * M.sym0 n b ω) * Δ n b| ≤ _
  rw [← mul_sub, ← integral_sub i1 i0]
  have ha := hΔ n a
  have hb := hΔ n b
  calc |Δ n a * (cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0,
        (M1.sym0 n a ω * M1.sym0 n b ω - M.sym0 n a ω * M.sym0 n b ω)) * Δ n b|
      = |cD| / 2 * (Δ n a * Δ n b) * |∫ ω in gridCube (d := d) (M.h n) 0,
        (M1.sym0 n a ω * M1.sym0 n b ω - M.sym0 n a ω * M.sym0 n b ω)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_div, abs_two]; ring
    _ ≤ |cD| / 2 * (Δ n a * Δ n b) * (K * ∫ ω in gridCube (d := d) (M.h n) 0,
        mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω * mEnv (M.h n) γ' ω) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

/-- **`thm:nuislan` at every `η ∈ H'`**, folded model, `L²` route (known smoothness), with no named input: (a) both
displays, `Δ_h{J_h(η) - J_h(η₀)}Δ_h → 0` (`tendsto_nuis_Jmat`, `J_h(η) = (M.rebase η _).Jmat c_D`) and
`Δ_h{I_h(η) - J_h(η₀)}Δ_h → 0`; (b) the LAN expansion at `(ϑ₀,η)` with the same `Γ` and `Z_h(η) ⇒ N(0,Γ)`;
(c) `Z_h(η) - Z_h(η₀) → 0` in `P₀`-probability, for every `η ∈ H ⊆ H'`. Hypotheses: Assumptions A–B (`M`,
`AssBC2`, (B2) at `θ₀`), the grid design, Assumption C at `η₀` (first part `hC1`, limit `Γ`), and Assumption (H)
((i) on `H'`: `P3AssN`; (ii) on `H`: (B2) for `ϑ ↦ f_{ϑ,e}`, `e ∈ H`, `hfH`, `hfH'`; A–B on all of `Θ'`). -/
theorem P3_thm_nuislan_paper_full (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hNs : P3AssN M H' γ' CN dηf dηd)
    {H : Set (P3Vec r)} (hHH : H ⊆ H') {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    {η : P3Vec r} (hη : η ∈ H) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    Tendsto (fun n => P3norm (P.Δ n) ((M.rebase η (hNs.slice η (hHH hη))).Jmat
      ((volume (closure Dd)).toReal / (2 * π) ^ d) n - M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) ∧
    (∀ u : P3Vec q, TendstoInMeasure (P.QM η) (fun n ω => P.L n u η ω - P.L n 0 η ω -
      (inner ℝ u (P.Z n η ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => P.Z n η) atTop id (fun _ => P.QM η)
      (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
    TendstoInMeasure (P.QM P.η0) (fun n ω => P.Z n η ω - P.Z n P.η0 ω) atTop 0 := by
  intro M' P
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hb : P.baseB η := baseB_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1)))
    (M'.l2RepN (max M'.CbAB 1)) d hB hDd hDd0 hgrid' hES (hNs.slice η (hHH hη)) hAω (hfH η hη) (hfH' η hη)
  exact ⟨tendsto_nuis_Jmat hNs (hHH hη) _ (fun n a => M'.Δ_pos n a) hES,
    P3_thm_nuislan_paper_AB M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1
      hnoise nobs hC2 hΓ hNs (hHH hη) hb⟩

end P3FoldModelAB

end MLEJets.Bridge
