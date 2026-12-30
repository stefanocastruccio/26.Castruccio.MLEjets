import MLEJets.Bridge.P3CentC2Cont
import MLEJets.Bridge.ComposePart3Uniform

/-!
# Whittle continuity for a `P3FoldModelN` from `LocalM` (general envelopes)

Paper: `supp/part3.tex`, proof of `prop:uniform` ("Whittle information": with `r_u` the symbol of `θ_u` relative to
`f_{0,h}`, `Δ_{aa}s_{θ_u,a} = ∂_{u_a}r_u/(1+r_u)`, so by (E) `|Δ_{aa}(s_{θ_u,a}-s_a)| ≤ CTM_a∑_bM_b`, then
Cauchy–Schwarz with `∫M_a² ≤ C`, `sup M_b → 0`). Written for a general envelope (as needed for the logarithmic
envelope `Λ̄_h` of the unknown-smoothness case, Section `sec:unknown`).

* `L2Rep.ratio_pert`: from (E) on the ball `|v| ≤ T` (`Ept`) and `T∑_bM_b ≤ 1/4`:
  `|∂_ar_0| ≤ M_a` and `|∂_ar_v/(1+r_v) - ∂_ar_0| ≤ 4T(∑_bM_b)M_a` (mean value, `mvt_jet`; general);
* `P3FoldModelN.symS`, `JwS`: the folded Whittle symbols `s_{θ_u,a} = (∂_af_{θ_u})_h/f_{θ_u,h}` and the Whittle
  information `J_h(θ_u) = (c_D/2)∫_{C_h}s_{θ_u}s_{θ_u}ᵀ` (`θ_u = ϑ₀ + Δₙu`, read in `Θ'`);
* `P3FoldModelN.symS_eq_ratio`: `Δ_{aa}s_{θ_u,a} = ∂_ar_u/(1+r_u)` for the `L²(C_h)` representation;
* `P3FoldModelN.whittleS_cont`: **Whittle continuity** `sup_{|u|≤T}|Δ(J_h(θ_u) - J_h(θ₀))Δ| → 0` from `LocalM` of the
  `L²(C_h)` representation with envelopes `M_a = C_sΔ_aaMe_a` and the envelope system `(Me_a, Δ_aa)`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- **The symbol perturbation bound of the proof of `prop:uniform`, `L²` form**: from (E) on `|v| ≤ T` and
`T∑_bM_b ≤ 1/4`, `|∂_ar_0| ≤ M_a` and `|∂_ar_v/(1+r_v) - ∂_ar_0| ≤ 4T(∑_bM_b)M_a`. -/
theorem ratio_pert {n : ℕ} {T s : ℝ} (hT : 0 ≤ T)
    (hE : ∀ v ∈ Metric.closedBall (0 : Fin q → ℝ) T, R.Ept n v R.η₀) (x : X) (hM0 : ∀ b, 0 ≤ R.M n b x)
    (hs : ∑ b, R.M n b x ≤ s) (hTs : T * s ≤ 1 / 4) {v : Fin q → ℝ}
    (hv : v ∈ Metric.closedBall (0 : Fin q → ℝ) T) (a : Fin q) :
    |R.dr n a 0 R.η₀ x| ≤ R.M n a x ∧
      |R.dr n a v R.η₀ x / (1 + R.r n v R.η₀ x) - R.dr n a 0 R.η₀ x| ≤ 4 * T * s * R.M n a x := by
  have h0 : (0 : Fin q → ℝ) ∈ Metric.closedBall (0 : Fin q → ℝ) T := Metric.mem_closedBall_self hT
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ Metric.closedBall (0 : Fin q → ℝ) T := fun t ht =>
    (convex_closedBall (0 : Fin q → ℝ) T).smul_mem_of_zero_mem h0 hv ht
  have hvb : ∀ b, |v b| ≤ T := fun b => by
    have := norm_le_pi_norm v b
    rw [Real.norm_eq_abs] at this
    exact this.trans (mem_closedBall_zero_iff.1 hv)
  have hs0 : 0 ≤ ∑ b, R.M n b x := Finset.sum_nonneg fun b _ => hM0 b
  have hr := GaussianLean.R1.mvt_jet (fun w => R.r n w R.η₀ x) (fun w => R.Dr n w R.η₀ x)
    (Metric.closedBall 0 T) v hseg (fun w hw => (hE w hw x).1) (fun b => R.M n b x)
    (fun w hw b => (hE w hw x).2.2.1 b)
  rw [R.r_zero, sub_zero] at hr
  have hr' : |R.r n v R.η₀ x| ≤ T * s := by
    refine hr.trans ((Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hvb b) (hM0 b)).trans ?_)
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs hT
  have hd := GaussianLean.R1.mvt_jet (fun w => R.Dr n w R.η₀ x (Pi.single a 1)) (fun w => R.D2r n a w R.η₀ x)
    (Metric.closedBall 0 T) v hseg (fun w hw => (hE w hw x).2.1 a) (fun b => R.M n a x * R.M n b x)
    (fun w hw b => (hE w hw x).2.2.2 a b)
  have hd' : |R.dr n a v R.η₀ x - R.dr n a 0 R.η₀ x| ≤ T * s * R.M n a x := by
    refine hd.trans ((Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (hvb b) (mul_nonneg (hM0 a) (hM0 b))).trans ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc T * (R.M n a x * ∑ b, R.M n b x) ≤ T * (R.M n a x * s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (hM0 a)) hT
      _ = T * s * R.M n a x := by ring
  have hx0 : |R.dr n a 0 R.η₀ x| ≤ R.M n a x := (hE 0 h0 x).2.2.1 a
  refine ⟨hx0, ?_⟩
  have hy : (1 / 2 : ℝ) ≤ 1 + R.r n v R.η₀ x := by
    have := (abs_le.1 hr').1; linarith
  have hq := abs_div_sub_le_of_le (x := R.dr n a v R.η₀ x) (x0 := R.dr n a 0 R.η₀ x) (by norm_num) hy
  refine hq.trans ?_
  have hy1 : |1 + R.r n v R.η₀ x - 1| ≤ T * s := by simpa using hr'
  have hn : |R.dr n a v R.η₀ x - R.dr n a 0 R.η₀ x| + |R.dr n a 0 R.η₀ x| * |1 + R.r n v R.η₀ x - 1| ≤
      T * s * R.M n a x + R.M n a x * (T * s) :=
    add_le_add hd' (mul_le_mul hx0 hy1 (abs_nonneg _) (hM0 a))
  calc (|R.dr n a v R.η₀ x - R.dr n a 0 R.η₀ x| + |R.dr n a 0 R.η₀ x| * |1 + R.r n v R.η₀ x - 1|) / (1 / 2)
      ≤ (T * s * R.M n a x + R.M n a x * (T * s)) / (1 / 2) := by gcongr
    _ = 4 * T * s * R.M n a x := by ring

end L2Rep

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelN

variable (M : P3FoldModelN q r d)

/-- The folded Whittle symbol `s_{θ_u,a} = (∂_af_{θ_u})_h / f_{θ_u,h}` at `θ_u = ϑ₀ + Δₙu` (read in `Θ'`). -/
noncomputable def symS (n : ℕ) (u : P3Vec q) (a : Fin q) (ω : Fin d → ℝ) : ℝ :=
  foldSum (M.h n) (M.dθ n (M.ptS n u) a) ω / foldSum (M.h n) (M.fθ n (M.ptS n u)) ω

/-- **The Whittle information at `θ_u`**: `J_h(θ_u)_{ab} = (c_D/2)∫_{C_h}s_{θ_u,a}s_{θ_u,b}`. -/
noncomputable def JwS (cD : ℝ) (n : ℕ) (u : P3Vec q) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0, M.symS n u a ω * M.symS n u b ω

variable {M}

/-- `Δ_{aa}s_{θ_u,a} = ∂_ar_u/(1+r_u)` for the `L²(C_h)` representation (`∂_ur = DrN`). -/
lemma symS_eq_ratio {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Me : ℕ → Fin q → E × Fin 2 → ℝ} {ρ : ℕ → E × Fin 2 → ℝ} (n : ℕ) (w : Fin q → ℝ) (a : Fin q)
    (ω : Fin d → ℝ) (i : Fin 2) :
    M.Δ n a * M.symS n (WithLp.toLp 2 w) a ω =
      (M.l2Rep M.DrN D2r Me ρ).dr n a w (M.l2Rep M.DrN D2r Me ρ).η₀ (WithLp.toLp 2 ω, i) /
        (1 + (M.l2Rep M.DrN D2r Me ρ).r n w (M.l2Rep M.DrN D2r Me ρ).η₀ (WithLp.toLp 2 ω, i)) := by
  have hF0 := (M.F_zero_pos n (WithLp.toLp 2 ω)).ne'
  show _ = M.DrN n w M.toFoldCov.η0 (WithLp.toLp 2 ω, i) (Pi.single a 1) /
    (1 + (M.toFoldCov.F n (WithLp.toLp 2 w) M.toFoldCov.η0 (WithLp.toLp 2 ω) /
      M.toFoldCov.F n 0 M.toFoldCov.η0 (WithLp.toLp 2 ω) - 1))
  rw [P3FoldModelN.DrN_single, add_sub_cancel, div_div_div_cancel_right₀ hF0]
  unfold symS
  rw [mul_div_assoc]
  rfl

/-- **Whittle continuity for a `P3FoldModelN`** (proof of `prop:uniform`, "Whittle information"): from `LocalM` of the
`L²(C_h)` representation with envelopes `M_a = C_sΔ_aaMe_a`, the envelope system `(Me_a, Δ_aa)` (`Me` measurable,
`≥ 0`, bounded for each `n`) and measurable `∂_af` on `Θ'`: `sup_{|u|≤T}|Δ(J_h(θ_u) - J_h(θ₀))Δ| → 0`. -/
theorem whittleS_cont {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {ρ : ℕ → E × Fin 2 → ℝ} {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs Aex cD : ℝ} (hCs : 0 ≤ Cs) (hcD : 0 ≤ cD)
    (hL : (M.l2Rep M.DrN D2r (fun n a x => Cs * (M.Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ).LocalM)
    (hMm : ∀ n a, Measurable (Me n a)) (hM0 : ∀ n a ω, 0 ≤ Me n a ω) (hMB : ∀ n a, ∃ B, ∀ ω, Me n a ω ≤ B)
    (hES : ∀ a, GridEnvSys (d := d) M.h (fun n => Me n a) (fun n => M.Δ n a) Aex)
    (hdm : ∀ n, ∀ p ∈ M.Θ' n, ∀ a, Measurable (M.dθ n p a)) :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ a b,
      |P3norm (M.Δ n) (M.JwS cD n u - M.JwS cD n 0) a b| ≤ ε := by
  intro T ε hε
  set R := M.l2Rep M.DrN D2r (fun n a x => Cs * (M.Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ
  set T' := max T 0
  have hT' : 0 ≤ T' := le_max_right _ _
  choose Ca hCa using fun a => (hES a).e2
  set Ce := Cs ^ 2 * ∑ a, |Ca a| with hCe
  have hCe0 : 0 ≤ Ce := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => abs_nonneg _)
  set X := cD * Ce * 2 with hX
  have hX0 : 0 ≤ X := by positivity
  set δ := min 1 (ε / (X + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / (X + 1) := min_le_right _ _
  set s := δ / (4 * T' + 1) with hsdef
  have hs0 : 0 < s := div_pos hδ0 (by linarith)
  have hTs : T' * s ≤ 1 / 4 := by
    rw [hsdef, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h4 : 4 * T' * s ≤ δ := by
    rw [hsdef, mul_div_assoc']; rw [div_le_iff₀ (by linarith)]; nlinarith
  set ε0 := s / ((q + 1) * (Cs + 1)) with hε0
  have hε00 : 0 < ε0 := div_pos hs0 (by positivity)
  filter_upwards [hL.2.2 T', Filter.eventually_all.2 fun a => (hES a).e3b ε0 hε00] with n hn he3 u hu a b
  have hEpt : ∀ v ∈ Metric.closedBall (0 : Fin q → ℝ) T', R.Ept n v R.η₀ := fun v hv => hn v hv R.η₀ rfl
  have hMx : ∀ c' (ω : Fin d → ℝ) (i : Fin 2), R.M n c' (WithLp.toLp 2 ω, i) = Cs * (M.Δ n c' * Me n c' ω) :=
    fun _ _ _ => rfl
  have hM0' : ∀ c' (ω : Fin d → ℝ), 0 ≤ Cs * (M.Δ n c' * Me n c' ω) := fun c' ω =>
    mul_nonneg hCs (mul_nonneg (M.Δ_pos n c').le (hM0 n c' ω))
  have hsum : ∀ ω : Fin d → ℝ, ∑ b', Cs * (M.Δ n b' * Me n b' ω) ≤ s := fun ω => by
    have h1 : ∀ b', Cs * (M.Δ n b' * Me n b' ω) ≤ Cs * ε0 := fun b' =>
      mul_le_mul_of_nonneg_left (he3 b' ω) hCs
    calc ∑ b', Cs * (M.Δ n b' * Me n b' ω) ≤ ∑ _b' : Fin q, Cs * ε0 := Finset.sum_le_sum fun b' _ => h1 b'
      _ = q * (Cs * ε0) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ s := by
          rw [hε0]
          have : (q : ℝ) * (Cs * (s / ((q + 1) * (Cs + 1)))) = s * ((q * Cs) / ((q + 1) * (Cs + 1))) := by
            field_simp
          rw [this]
          have hle : (q : ℝ) * Cs / ((q + 1) * (Cs + 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          nlinarith
  set v := WithLp.ofLp u with hvdef
  have hv : v ∈ Metric.closedBall (0 : Fin q → ℝ) T' :=
    mem_closedBall_zero_iff.2 ((norm_ofLp_le_euclid u).trans (hu.trans (le_max_left _ _)))
  have hpt : ∀ c' (ω : Fin d → ℝ), |M.Δ n c' * M.symS n 0 c' ω| ≤ 1 * (Cs * (M.Δ n c' * Me n c' ω)) ∧
      |M.Δ n c' * M.symS n u c' ω - M.Δ n c' * M.symS n 0 c' ω| ≤ δ * (Cs * (M.Δ n c' * Me n c' ω)) := by
    intro c' ω
    have hP := R.ratio_pert hT' hEpt (WithLp.toLp 2 ω, 0) (fun b' => hM0' b' ω) (hsum ω) hTs hv c'
    have e0 : M.Δ n c' * M.symS n 0 c' ω = R.dr n c' 0 R.η₀ (WithLp.toLp 2 ω, 0) := by
      rw [show (0 : P3Vec q) = WithLp.toLp 2 (0 : Fin q → ℝ) from rfl, symS_eq_ratio n 0 c' ω 0, R.r_zero,
        add_zero, div_one]
    have eu : M.Δ n c' * M.symS n u c' ω = R.dr n c' v R.η₀ (WithLp.toLp 2 ω, 0) /
        (1 + R.r n v R.η₀ (WithLp.toLp 2 ω, 0)) := by
      rw [show u = WithLp.toLp 2 v from rfl, symS_eq_ratio n v c' ω 0]
    rw [e0, eu, one_mul]
    exact ⟨hP.1, hP.2.trans (mul_le_mul_of_nonneg_right h4 (hM0' c' ω))⟩
  set μ := volume.restrict (gridCube (d := d) (M.h n) 0)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_gridCube_ne_top _ 0)
  have hsm : ∀ (w : P3Vec q) c', Measurable (M.symS n w c') := fun w c' =>
    (measurable_foldSum (hdm n _ (M.ptS_mem n w) c') _).div (measurable_foldSum (M.fθ_meas n _ (M.ptS_mem n w)) _)
  have hMBn : ∀ c', ∃ B, ∀ ω, Cs * (M.Δ n c' * Me n c' ω) ≤ B := fun c' => by
    obtain ⟨B, hB⟩ := hMB n c'
    exact ⟨Cs * (M.Δ n c' * B), fun ω =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB ω) (M.Δ_pos n c').le) hCs⟩
  have hbd : ∀ (w : P3Vec q), (w = u ∨ w = 0) → ∀ c', ∃ B, ∀ ω, |M.Δ n c' * M.symS n w c' ω| ≤ B := by
    intro w hw c'
    obtain ⟨B, hB⟩ := hMBn c'
    refine ⟨2 * B, fun ω => ?_⟩
    have h1 := (hpt c' ω).1
    have h2 := (hpt c' ω).2
    have hB' := hB ω
    rcases hw with rfl | rfl
    · have := abs_sub_abs_le_abs_sub (M.Δ n c' * M.symS n w c' ω) (M.Δ n c' * M.symS n 0 c' ω)
      nlinarith [hM0' c' ω]
    · nlinarith [hM0' c' ω]
  have hiS : ∀ (w : P3Vec q), (w = u ∨ w = 0) → Integrable (fun ω => (M.Δ n a * M.symS n w a ω) *
      (M.Δ n b * M.symS n w b ω)) μ := by
    intro w hw
    obtain ⟨Ba, hBa⟩ := hbd w hw a
    obtain ⟨Bb, hBb⟩ := hbd w hw b
    refine Integrable.of_bound ((((hsm w a).const_mul _).mul ((hsm w b).const_mul _)).aestronglyMeasurable)
      (Ba * Bb) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hBa ω) (hBb ω) (abs_nonneg _) ((abs_nonneg _).trans (hBa ω))
  have hint : ∀ c', Integrable (fun ω => (Cs * (M.Δ n c' * Me n c' ω)) ^ 2) μ := fun c' => by
    obtain ⟨B, hB⟩ := hMBn c'
    refine Integrable.of_bound ((((hMm n c').const_mul _).const_mul _).pow_const 2).aestronglyMeasurable
      (B ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hM0' c' ω) (hB ω) 2
  have hG := abs_integral_mul_sub_le_env (ν := μ) zero_le_one hδ0.le (hiS u (Or.inl rfl)) (hiS 0 (Or.inr rfl))
    (hint a) (hint b) (ae_of_all _ fun ω =>
      ⟨hM0' a ω, hM0' b ω, (hpt a ω).1, (hpt b ω).1, (hpt a ω).2, (hpt b ω).2⟩)
  have hIa : ∀ c', 0 ≤ ∫ ω, (Cs * (M.Δ n c' * Me n c' ω)) ^ 2 ∂μ ∧
      ∫ ω, (Cs * (M.Δ n c' * Me n c' ω)) ^ 2 ∂μ ≤ Ce := fun c' => by
    refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
    have e : ∫ ω, (Cs * (M.Δ n c' * Me n c' ω)) ^ 2 ∂μ =
        Cs ^ 2 * ((M.Δ n c') ^ 2 * ∫ ω in gridCube (d := d) (M.h n) 0, Me n c' ω ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext ω; ring
    rw [e, hCe]
    refine mul_le_mul_of_nonneg_left ((hCa c' n).trans ((le_abs_self _).trans ?_)) (sq_nonneg _)
    exact Finset.single_le_sum (f := fun a => |Ca a|) (fun a _ => abs_nonneg _) (Finset.mem_univ c')
  have hI : ∀ w : P3Vec q, ∫ ω in gridCube (d := d) (M.h n) 0,
      (M.Δ n a * M.symS n w a ω) * (M.Δ n b * M.symS n w b ω) =
      M.Δ n a * M.Δ n b * ∫ ω in gridCube (d := d) (M.h n) 0, M.symS n w a ω * M.symS n w b ω :=
    fun w => by rw [← integral_const_mul]; congr 1; ext ω; ring
  have hid : P3norm (M.Δ n) (M.JwS cD n u - M.JwS cD n 0) a b = cD / 2 *
      ((∫ ω in gridCube (d := d) (M.h n) 0, (M.Δ n a * M.symS n u a ω) * (M.Δ n b * M.symS n u b ω)) -
       ∫ ω in gridCube (d := d) (M.h n) 0, (M.Δ n a * M.symS n 0 a ω) * (M.Δ n b * M.symS n 0 b ω)) := by
    rw [P3norm_apply, Matrix.sub_apply, hI, hI]; simp only [JwS, Matrix.of_apply]; ring
  rw [hid, abs_mul, abs_of_nonneg (div_nonneg hcD two_pos.le)]
  have hsum2 : ∫ ω, (Cs * (M.Δ n a * Me n a ω)) ^ 2 ∂μ + ∫ ω, (Cs * (M.Δ n b * Me n b ω)) ^ 2 ∂μ ≤ 2 * Ce := by
    linarith [(hIa a).2, (hIa b).2]
  have hsum0 : 0 ≤ ∫ ω, (Cs * (M.Δ n a * Me n a ω)) ^ 2 ∂μ + ∫ ω, (Cs * (M.Δ n b * Me n b ω)) ^ 2 ∂μ := by
    linarith [(hIa a).1, (hIa b).1]
  have hfac : δ * (2 * 1 + δ) / 2 ≤ δ * 3 / 2 := by nlinarith
  have hstep := hG.trans (mul_le_mul hfac hsum2 hsum0 (by positivity))
  have hXδ : X * δ ≤ ε := by
    calc X * δ ≤ X * (ε / (X + 1)) := mul_le_mul_of_nonneg_left hδε hX0
      _ = ε * (X / (X + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hε.le
      _ = ε := mul_one ε
  calc cD / 2 * |_| ≤ cD / 2 * (δ * 3 / 2 * (2 * Ce)) :=
        mul_le_mul_of_nonneg_left hstep (div_nonneg hcD two_pos.le)
    _ = 3 / 4 * (X * δ) := by rw [hX]; ring
    _ ≤ ε := by nlinarith

end P3FoldModelN

end MLEJets.Bridge
