import MLEJets.Bridge.P3CentModelC2

/-!
# `sec:unknown`: the dominating bound for the second derivatives of the centred model

Paper: `supp/part3.tex`, Section `sec:unknown` (*Centred coordinates*: "the second derivatives in `(θ,β)` are
those of `log f`, and those involving `τ^c` vanish"), Assumption `ass:F`(ii).

* `pd2_eq_D2`: `∂_z∂_wL(y,ω) = D²L(y)(z)(w)` at a point of `U` (bilinear in `(z,w)`);
* `pd2_tau_left`, `pd2_tau_right`: with the log-scale structure, every second derivative involving `τ` vanishes;
* `abs_pd2_le_of_comp`: `|∂_z∂_wL| ≤ c c' (p+1)² C` for directions with entries bounded by `c`, `c'` (F(ii),
  `w_γ ≤ 1`); no logarithm, since `∂²_βL` is bounded;
* `abs_centD2_le`: `|∂_a∂_bf^c| ≤ K(1+2|log(1/h)|)²(1+|ω|)^{-(2β₀-2ε₀)}` on `Θ'` (the `log²` of `(∂_βL)²`
  absorbed by `(1+|ω|)^{ε₀}`), the dominating function for the second level of `∂Σ = Σ[∂f]`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {p d : ℕ}

/-- With the log-scale structure, a shift in `τ` does not change `∂_wL`. -/
lemma pd_tau_shift {L : Jet p → (Fin d → ℝ) → ℝ} (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (x w : Jet p) (s : ℝ) (ω : Fin d → ℝ) : pd L (x + s • eTau) w ω = pd L x w ω := by
  unfold pd
  have : (fun t : ℝ => L (x + s • eTau + t • w) ω) = fun t => s + L (x + t • w) ω := by
    funext t; rw [hLS, hLS (x + t • w)]; simp [eTau]; rw [Prod.mk_zero_zero, add_zero]; ring
  rw [this, deriv_const_add]

/-- `∂_τ∂_wL = 0`. -/
lemma pd2_tau_left {L : Jet p → (Fin d → ℝ) → ℝ} (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (x w : Jet p) (ω : Fin d → ℝ) : pd2 L x eTau w ω = 0 := by
  unfold pd2
  simp only [pd_tau_shift hLS, deriv_const]

/-- `∂_z∂_τL = 0`. -/
lemma pd2_tau_right {L : Jet p → (Fin d → ℝ) → ℝ} (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (x z : Jet p) (ω : Fin d → ℝ) : pd2 L x z eTau ω = 0 := by
  unfold pd2
  simp only [pd_tau_of_logScale hLS, deriv_const]

/-- `∂_z∂_wL(y,ω) = D²L(y)(z)(w)` at points of `U`. -/
lemma pd2_eq_D2 {L : Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U)
    (hU : IsOpen U) {y : Jet p} (hy : y ∈ U) (z w : Jet p) (ω : Fin d → ℝ) :
    pd2 L y z w ω = fderiv ℝ (fderiv ℝ (fun x => L x ω)) y z w := by
  rw [pd2_eq_fderiv hS hU hy]
  have hc : ContDiffAt ℝ 2 (fun x => L x ω) y := (hS ω).contDiffAt (hU.mem_nhds hy)
  have h1 : DifferentiableAt ℝ (fderiv ℝ (fun x => L x ω)) y :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := h1.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
  have e : (fun x => pd L x w ω) =ᶠ[𝓝 y] fun x => fderiv ℝ (fun x => L x ω) x w :=
    Filter.mem_of_superset (hU.mem_nhds hy) fun x hx => pd_eq_fderiv (diffAt_L hS hU hx ω) w
  rw [e.fderiv_eq, h2.fderiv]
  simp

/-- **Second derivatives in bounded directions** (F(ii), log-scale structure): no logarithm. -/
theorem abs_pd2_le_of_comp {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ∀ (z w : Jet p) (c c' : ℝ), (∀ j, |z.2.1 j| ≤ c) → |z.2.2| ≤ c →
      (∀ j, |w.2.1 j| ≤ c') → |w.2.2| ≤ c' → ∀ ω, |pd2 L y z w ω| ≤ c * c' * ((p + 1) * ((p + 1) * C)) := by
  obtain ⟨C, hC⟩ := hF.second
  have hC0 : 0 ≤ C := (abs_nonneg _).trans ((hC x₀ hx₀ 0).2.2)
  refine ⟨C, hC0, fun y hy z w c c' hz1 hz2 hw1 hw2 ω => ?_⟩
  obtain ⟨hθθ, hθβ, hββ⟩ := hC y hy ω
  have hc : 0 ≤ c := (abs_nonneg _).trans hz2
  have hc' : 0 ≤ c' := (abs_nonneg _).trans hw2
  have hwE : ∀ j, Partials19b.wEnv (γ j) ω ≤ 1 := fun j => wEnv_le_one (hF.order j).1 ω
  have hwE0 : ∀ j, 0 ≤ Partials19b.wEnv (γ j) ω := fun j => by unfold Partials19b.wEnv; exact Real.rpow_nonneg (by linarith [eNorm_nonneg ω]) _
  set D := fderiv ℝ (fderiv ℝ (fun x => L x ω)) y
  have hD : ∀ a b, pd2 L y a b ω = D a b := fun a b => pd2_eq_D2 hF.smooth hU hy a b ω
  -- the inner sums, for a direction `e` among `eTh j`, `eBe`
  have hrow : ∀ e : Jet p, (∀ k, |D e (eTh k)| ≤ C) → |D e eBe| ≤ C → |D e w| ≤ c' * ((p + 1) * C) := by
    intro e h1 h2
    have hτ : D e eTau = 0 := by rw [← hD]; exact pd2_tau_right hLS y e ω
    rw [jet_decomp w]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hτ, mul_zero, zero_add]
    calc |∑ k, w.2.1 k * D e (eTh k) + w.2.2 * D e eBe|
        ≤ ∑ k, |w.2.1 k * D e (eTh k)| + |w.2.2 * D e eBe| :=
          (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
      _ ≤ ∑ _k : Fin p, c' * C + c' * C := by
          gcongr with k
          · rw [abs_mul]; exact mul_le_mul (hw1 k) (h1 k) (abs_nonneg _) hc'
          · rw [abs_mul]; exact mul_le_mul hw2 h2 (abs_nonneg _) hc'
      _ = c' * ((p + 1) * C) := by simp; ring
  have hθ : ∀ j, |D (eTh j) w| ≤ c' * ((p + 1) * C) := fun j => hrow _
    (fun k => by
      rw [← hD]; refine (hθθ j k).trans ?_
      calc C * (Partials19b.wEnv (γ j) ω * Partials19b.wEnv (γ k) ω) ≤ C * (1 * 1) := by gcongr; exacts [hwE0 k, hwE j, hwE k]
        _ = C := by ring)
    (by rw [← hD]; exact ((hθβ j).1.trans (mul_le_of_le_one_right hC0 (hwE j))))
  have hβ : |D eBe w| ≤ c' * ((p + 1) * C) := hrow _
    (fun k => by rw [← hD]; exact ((hθβ k).2.trans (mul_le_of_le_one_right hC0 (hwE k))))
    (by rw [← hD]; exact hββ)
  have hτ : D eTau w = 0 := by rw [← hD]; exact pd2_tau_left hLS y w ω
  have hτ' : D.flip w eTau = 0 := hτ
  rw [hD, show D z w = D.flip w z from rfl, jet_decomp z]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, hτ', mul_zero, zero_add, ContinuousLinearMap.flip_apply]
  set K := c' * ((p + 1) * C)
  calc |∑ j, z.2.1 j * D (eTh j) w + z.2.2 * D eBe w|
      ≤ ∑ j, |z.2.1 j * D (eTh j) w| + |z.2.2 * D eBe w| :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ ∑ _j : Fin p, c * K + c * K := by
        gcongr with j
        · rw [abs_mul]; exact mul_le_mul (hz1 j) (hθ j) (abs_nonneg _) hc
        · rw [abs_mul]; exact mul_le_mul hz2 hβ (abs_nonneg _) hc
    _ = c * c' * ((p + 1) * ((p + 1) * C)) := by simp [K]; ring

/-- **The dominating bound for `∂_a∂_bf^c` on `Θ'`**: `|centD2| ≤ K(1+2|log(1/h)|)²(1+|ω|)^{-(2β₀-2ε₀)}`, with the
exponent `s = 2β₀-2ε₀ > d` of `centModel`. -/
theorem abs_centD2_le {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, ∀ v ∈ cmTheta d x₀ U h, ∀ a b : Fin (p + 2), ∀ ω,
      |centD2 L x₀.2.2 h v a b ω| ≤
        K * (1 + 2 * |Real.log (1 / h)|) ^ 2 * (1 + ‖ω‖) ^ (-(2 * x₀.2.2 - 2 * cmEps d x₀)) := by
  obtain ⟨B0, hB0, hB⟩ := expL_le_near hE hF hU hUc hx₀ hLS
  obtain ⟨C1, hC1, hC⟩ := abs_pd_le_of_comp hF hU hx₀ hLS
  obtain ⟨C2, hC2, hD⟩ := abs_pd2_le_of_comp hF hU hx₀ hLS
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  set ε := cmEps d x₀
  set K1 := 1 + p * C1 + C1
  set K2 := (p + 1) * ((p + 1) * C2)
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨B0 * ((K1 + 4 / ε) ^ 2 + K2), by positivity, fun h v hv a b ω => ?_⟩
  set y := cent x₀.2.2 h v
  set c := 1 + 2 * |Real.log (1 / h)|
  have hc : 0 ≤ c := by positivity
  have hv1 := hv.1
  have hδ : |y.2.2 - x₀.2.2| < ε / 2 := hv.2
  obtain ⟨ha1, ha2, ha3⟩ := centLin_single_bound h a
  obtain ⟨hb1, hb2, hb3⟩ := centLin_single_bound h b
  have hen := Partials19b.eNorm_nonneg ω
  set X := (1 + Partials19b.eNorm ω) ^ (ε / 2)
  have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by linarith)
  have hℓ := log_one_add_nsq_le_rpow (half_pos he) ω
  have hℓ0 : 0 ≤ Real.log (1 + nsq ω) := Real.log_nonneg (by linarith [nsq_nonneg ω])
  have hlog : K1 + Real.log (1 + nsq ω) ≤ (K1 + 4 / ε) * X := by
    have : 2 / (ε / 2) = 4 / ε := by field_simp; ring
    rw [this] at hℓ; nlinarith [show 0 ≤ 4 / ε by positivity]
  have hpa : |pd L y (centLin h (EuclideanSpace.single a 1)) ω| ≤ c * ((K1 + 4 / ε) * X) :=
    (hC y hv1.1 _ c ha1 ha2 ha3 ω).trans (mul_le_mul_of_nonneg_left (by simpa [K1, add_assoc] using hlog) hc)
  have hpb : |pd L y (centLin h (EuclideanSpace.single b 1)) ω| ≤ c * ((K1 + 4 / ε) * X) :=
    (hC y hv1.1 _ c hb1 hb2 hb3 ω).trans (mul_le_mul_of_nonneg_left (by simpa [K1, add_assoc] using hlog) hc)
  have hp2 := hD y hv1.1 (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) c c
    hb2 hb3 ha2 ha3 ω
  have h1 := hB y hv1.1 hv1.2 ω
  have hY0 : 0 ≤ (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |y.2.2 - x₀.2.2|) := by positivity
  have h2 : (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |y.2.2 - x₀.2.2|) * (X * X) ≤
      (1 + ‖ω‖) ^ (-(2 * x₀.2.2 - 2 * ε)) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact onePlus_rpow_le (by have := hE.decay; have := Nat.cast_nonneg (α := ℝ) d; simp only [ε, cmEps] at *; linarith)
      (by linarith) ω
  have hin : |pd L y (centLin h (EuclideanSpace.single a 1)) ω * pd L y (centLin h (EuclideanSpace.single b 1)) ω +
      pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) ω| ≤
      c ^ 2 * ((K1 + 4 / ε) ^ 2 + K2) * (X * X) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hA : 0 ≤ (K1 + 4 / ε) * X := by positivity
    have hXX : 1 ≤ X * X := by nlinarith
    calc _ ≤ c * ((K1 + 4 / ε) * X) * (c * ((K1 + 4 / ε) * X)) + c * c * K2 :=
          add_le_add (mul_le_mul hpa hpb (abs_nonneg _) (by positivity)) hp2
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hc hc) hK2]
  unfold centD2
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (L y ω) * |_| ≤ (B0 * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |y.2.2 - x₀.2.2|)) *
        (c ^ 2 * ((K1 + 4 / ε) ^ 2 + K2) * (X * X)) := mul_le_mul h1 hin (abs_nonneg _) (by positivity)
    _ = B0 * ((K1 + 4 / ε) ^ 2 + K2) * c ^ 2 *
        ((1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2 + 2 * |y.2.2 - x₀.2.2|) * (X * X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end MLEJets.Bridge
