import MLEJets.Bridge.P1PropQumle51oEqui

/-!
# The mean part of the equicontinuity of the nuisance remainder

`Rₙ(u,η) = 𝒱ₙ(u,η) − 𝒱ₙ(0,η) − 𝒱ₙ(u,η₀) + 𝒱ₙ(0,η₀) − (𝒦ₙ(u,η) − 𝒦ₙ(0,η) − 𝒦ₙ(u,η₀) + 𝒦ₙ(0,η₀))`
(`Lₙ = 𝒱ₙ − 𝒦ₙ`, `logLik_eq_chaos_sub_kl`). The asymptotic equicontinuity `LkNuisRemEqui` of `Rₙ` follows from
that of the whitened chaos field `𝒱ₙ` on `{‖u‖ ≤ T} × H` (`LkChaosEqui`, named: lem:lk-sup applied to `∇𝒱`,
supp/tool_lik.tex l.318-320) and the uniform equicontinuity of the deterministic `𝒦ₙ` (`LkKEqui`), which is
**derived** for `repQ` (`∂𝒦 = ½tr{(I+E)⁻¹(∂E)(I+E)⁻¹E}`, tool_lik.tex l.319, with `‖E(w) − E(w')‖_HS ≤ C|w − w'|`
from (E), (F4) and the decaying nuisance derivative of `QuNuisSB`).

* `abs_klPart_sub_le`: `|𝒦(A) − 𝒦(B)| ≤ 2(2/c)²√S ‖A − B‖_HS` (spectra `≥ c`, `‖A‖²_HS, ‖B‖²_HS ≤ S`);
* `chaosV`, `LkChaosEqui`, `LkKEqui`, `lkNuisRemEqui_of_chaos_kl`;
* `lkKEqui_repQ_core`, `lkKEqui_repQ`; **`prop_qumle_paper_51o_gen_Chaos`**: `prop:qumle` (both claims) over
  `Θ × H₁`, any closed nonempty `H₁ ⊆ H`, the only named input `LkChaosEqui`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {k : ℕ}

/-- **Lipschitz bound for `𝒦` in Hilbert–Schmidt norm** (Jacobi's formula along the segment). -/
theorem abs_klPart_sub_le {A B : Matrix (Fin k) (Fin k) ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian) {c : ℝ}
    (hc0 : 0 < c) (hsa : ∀ i, c ≤ 1 + ha.eigenvalues i) (hsb : ∀ i, c ≤ 1 + hb.eigenvalues i) {S : ℝ}
    (hSa : hs2 A ≤ S) (hSb : hs2 B ≤ S) :
    |klPart B - klPart A| ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt (hs2 (B - A)) := by
  set V := B - A with hV
  set b := 2 / c with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hS0 : 0 ≤ S := (hs2_nonneg _).trans hSa
  have hc2 : 0 < c / 2 := by positivity
  have hqa := quad_lo_of_eig ha hc0 hsa
  have hqb := quad_lo_of_eig hb hc0 hsb
  have hHX : ∀ s : ℝ, (A + s • V).IsHermitian := fun s => ha.add ((hb.sub ha).smul (IsSelfAdjoint.all s))
  have heX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, c / 2 ≤ 1 + (hHX s).eigenvalues i := fun s hs i =>
    eig_path (hHX s) hs.1 hs.2 hqa hqb (by simp only [V]; module) i
  have hposX : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 + (A + s • V)).det := fun s hs =>
    (AsymptoticStats.posDef_one_add_of_eigenvalues (hHX s) hc2 (heX s hs)).det_pos
  have hbinv : (c / 2)⁻¹ = b := by rw [inv_div]
  have hnX : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 + (A + s • V))⁻¹‖ ≤ b := fun s hs =>
    hbinv ▸ norm_inv_one_add_le (hHX s) hc2 (heX s hs)
  set φ : ℝ → ℝ := fun t =>
    (1 / 2) * (Real.log (1 + (A + t • V)).det - k + ((1 + (A + t • V))⁻¹).trace) with hφ
  set φ' : ℝ → ℝ := fun s =>
    (1 / 2) * (((1 + (A + s • V))⁻¹ * V).trace - ((1 + (A + s • V))⁻¹ * V * (1 + (A + s • V))⁻¹).trace) with hφ'
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs => hasDerivAt_klRes A V (hposX s hs)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hξI : ξ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hξ
  have uA : IsUnit (1 + A).det := isUnit_det_one_add ha hc0 hsa
  have uB : IsUnit (1 + B).det := isUnit_det_one_add hb hc0 hsb
  have hend : φ 1 - φ 0 = klPart B - klPart A := by
    rw [klPart_eq_res uA, klPart_eq_res uB]
    simp only [φ, one_smul, zero_smul, add_zero, V, add_sub_cancel]
  rw [← hend, show φ 1 - φ 0 = φ' ξ by rw [hξeq, sub_zero, div_one]]
  set X := A + ξ • V with hX
  set R := (1 + X)⁻¹ with hR
  have uX : IsUnit (1 + X).det := isUnit_iff_ne_zero.2 (hposX ξ hξI).ne'
  have hR2 : R * (1 + X) = 1 := nonsing_inv_mul _ uX
  have hnR : ‖R‖ ≤ b := hnX ξ hξI
  have hRXR : R * X * R = R - R * R := by
    calc R * X * R = (R * (1 + X) - R) * R := by noncomm_ring
      _ = R - R * R := by rw [hR2]; noncomm_ring
  have htr : 2 * φ' ξ = (R * X * R * V).trace := by
    have c1 : (R * V * R).trace = (R * (R * V)).trace := by rw [Matrix.trace_mul_comm]
    show 2 * ((1 / 2) * ((R * V).trace - (R * V * R).trace)) = _
    rw [c1, hRXR, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
    ring
  have hK3 : ‖R‖ * ‖R‖ ≤ b * b := mul_le_mul hnR hnR (norm_nonneg _) hb0
  have hξ2 : ξ ^ 2 ≤ 1 := pow_le_one₀ hξI.1 hξI.2
  have hVS : hs2 V ≤ 4 * S := by have := hs2_sub_le B A; linarith
  have hX16 : hs2 X ≤ 16 * S := by
    have a1 := hs2_add_le A (ξ • V)
    rw [hs2_smul] at a1
    have a3 : ξ ^ 2 * hs2 V ≤ hs2 V := mul_le_of_le_one_left (hs2_nonneg V) hξ2
    linarith
  have hsX : Real.sqrt (hs2 X) ≤ 4 * Real.sqrt S := by
    calc Real.sqrt (hs2 X) ≤ Real.sqrt (4 ^ 2 * S) := Real.sqrt_le_sqrt (by linarith)
      _ = 4 * Real.sqrt S := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have t0 := abs_trace_sw_le R X R V hK3 le_rfl
  have h2 : |2 * φ' ξ| ≤ 4 * Real.sqrt S * (b * b * Real.sqrt (hs2 V)) := by
    rw [htr]
    refine t0.trans (mul_le_mul hsX le_rfl (by positivity) (by positivity))
  rw [abs_mul, abs_two] at h2
  have e : 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt (hs2 V) = (4 * Real.sqrt S * (b * b * Real.sqrt (hs2 V))) / 2 := by
    simp only [b]; ring
  rw [e]
  linarith

section Equi

open MeasureTheory Filter Topology GaussianLean.Skeleton.LK
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The whitened chaos part `𝒱ₙ(u,η)(y) = ½((By)ᵀNₙ(u,η)(By) − tr Nₙ(u,η))` of the log-likelihood ratio. -/
def chaosV (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) : ℝ :=
  (1 / 2) * (GaussianLean.quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y - (C.chaosMat n u η).trace)

/-- **Asymptotic equicontinuity of the chaos field `𝒱ₙ` on `{‖u‖ ≤ T} × H`** (named; the consequence of lem:lk-sup
applied to `∇𝒱` used in the proof of (d3), supp/tool_lik.tex l.318-320). -/
def LkChaosEqui {d : ℕ} [MeasurableSpace N] (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (R : Rep q N d) (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ → ∀ (T t : ℝ) (ε : ℝ≥0∞), 0 < t → 0 < ε →
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, Pb X X.η₀ n {y | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
      ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
        dist w w' < δ ∧ t ≤ |chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y|} ≤ ε

/-- **Uniform equicontinuity of the Kullback–Leibler part `𝒦ₙ` on `{‖u‖ ≤ T} × H`** (deterministic). -/
def LkKEqui {d : ℕ} [MeasurableSpace N] (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (R : Rep q N d) (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ → ∀ (T t : ℝ), 0 < t →
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H,
      ∀ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H, dist w w' < δ →
        |C.klM n w.1 w.2 - C.klM n w'.1 w'.2| < t

/-- **Equicontinuity of the nuisance remainder from that of `𝒱ₙ` and `𝒦ₙ`.** -/
theorem lkNuisRemEqui_of_chaos_kl {d : ℕ} [MeasurableSpace N]
    {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {R : Rep q N d}
    (hX : IsCovExper X C) (hV : LkChaosEqui X R C) (hK : LkKEqui X R C) : LkNuisRemEqui X R := by
  intro U 𝒰 H H₁ hA T t ε ht hε
  have hP := hA.1
  have hη0 : X.η₀ ∈ H := hP.2.2.2.2.2.2.1
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have ht8 : 0 < t / 8 := by positivity
  obtain ⟨δV, hδV, hVn⟩ := hV U 𝒰 H H₁ hA T (t / 8) ε ht8 hε
  obtain ⟨δK, hδK, hKn⟩ := hK U 𝒰 H H₁ hA T (t / 8) ht8
  refine ⟨min δV δK, lt_min hδV hδK, ?_⟩
  filter_upwards [hVn, hKn] with n hVn hKn
  refine (measure_mono fun y hy => ?_).trans hVn
  obtain ⟨w, hw, w', hw', hd, htw⟩ := hy
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hw.1)
  have h0B : (0 : Fin q → ℝ) ∈ Metric.closedBall (0 : Fin q → ℝ) T := Metric.mem_closedBall_self hT0
  have hwH : w.2 ∈ H := hH₁H hw.2
  have hw'H : w'.2 ∈ H := hH₁H hw'.2
  have hdV : dist w w' < δV := lt_of_lt_of_le hd (min_le_left _ _)
  have hdK : dist w w' < δK := lt_of_lt_of_le hd (min_le_right _ _)
  have hd1 : dist ((0 : Fin q → ℝ), w.2) (0, w'.2) ≤ dist w w' := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_le (le_max_of_le_left dist_nonneg) (le_max_right _ _)
  have hd2 : dist (w.1, X.η₀) (w'.1, X.η₀) ≤ dist w w' := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_le (le_max_left _ _) (le_max_of_le_left dist_nonneg)
  -- the four pairs
  have m1 : w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨hw.1, hwH⟩
  have m1' : w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨hw'.1, hw'H⟩
  have m2 : ((0 : Fin q → ℝ), w.2) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨h0B, hwH⟩
  have m2' : ((0 : Fin q → ℝ), w'.2) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨h0B, hw'H⟩
  have m3 : (w.1, X.η₀) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨hw.1, hη0⟩
  have m3' : (w'.1, X.η₀) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H := ⟨hw'.1, hη0⟩
  by_contra hno
  have n1 : |chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y| < t / 8 :=
    lt_of_not_ge fun h => hno ⟨w, m1, w', m1', hdV, h⟩
  have n2 : |chaosV C n 0 w.2 y - chaosV C n 0 w'.2 y| < t / 8 :=
    lt_of_not_ge fun h => hno ⟨(0, w.2), m2, (0, w'.2), m2', lt_of_le_of_lt hd1 hdV, h⟩
  have n3 : |chaosV C n w.1 X.η₀ y - chaosV C n w'.1 X.η₀ y| < t / 8 :=
    lt_of_not_ge fun h => hno ⟨(w.1, X.η₀), m3, (w'.1, X.η₀), m3', lt_of_le_of_lt hd2 hdV, h⟩
  have k1 := hKn w m1 w' m1' hdK
  have k2 := hKn _ m2 _ m2' (lt_of_le_of_lt hd1 hdK)
  have k3 := hKn _ m3 _ m3' (lt_of_le_of_lt hd2 hdK)
  have hL : ∀ u η, X.L n u η y = chaosV C n u η y - C.klM n u η := fun u η => by
    rw [hX.L_eq, C.logLik_eq_chaos_sub_kl]; rfl
  have e : nuisRem X n w.1 w.2 y - nuisRem X n w'.1 w'.2 y =
      (chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y) - (chaosV C n 0 w.2 y - chaosV C n 0 w'.2 y) -
        (chaosV C n w.1 X.η₀ y - chaosV C n w'.1 X.η₀ y) -
        ((C.klM n w.1 w.2 - C.klM n w'.1 w'.2) - (C.klM n 0 w.2 - C.klM n 0 w'.2) -
          (C.klM n w.1 X.η₀ - C.klM n w'.1 X.η₀)) := by
    simp only [nuisRem, hL]; ring
  simp only at k2 k3
  rw [e] at htw
  have a1 := abs_le.1 n1.le
  have a2 := abs_le.1 n2.le
  have a3 := abs_le.1 n3.le
  have b1 := abs_lt.1 k1
  have b2 := abs_lt.1 k2
  have b3 := abs_lt.1 k3
  have := abs_le.2 (⟨by linarith, by linarith⟩ :
    -(6 * (t / 8)) ≤ (chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y) - (chaosV C n 0 w.2 y - chaosV C n 0 w'.2 y) -
        (chaosV C n w.1 X.η₀ y - chaosV C n w'.1 X.η₀ y) -
        ((C.klM n w.1 w.2 - C.klM n w'.1 w'.2) - (C.klM n 0 w.2 - C.klM n 0 w'.2) -
          (C.klM n w.1 X.η₀ - C.klM n w'.1 X.η₀)) ∧
      (chaosV C n w.1 w.2 y - chaosV C n w'.1 w'.2 y) - (chaosV C n 0 w.2 y - chaosV C n 0 w'.2 y) -
        (chaosV C n w.1 X.η₀ y - chaosV C n w'.1 X.η₀ y) -
        ((C.klM n w.1 w.2 - C.klM n w'.1 w'.2) - (C.klM n 0 w.2 - C.klM n 0 w'.2) -
          (C.klM n w.1 X.η₀ - C.klM n w'.1 X.η₀)) ≤ 6 * (t / 8))
  linarith

end Equi

end MLEJets.Bridge

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- `int_rdiff_sq_le` between two nuisance values `η, η'` (`η' ∈ H`). -/
theorem int_rdiff_sq_le' (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w RΘ CF BH) (Wh : (P.p1CovC L Kd x Δ).Whitening) {K γ' s C₀ bbar : ℝ} (hK : 0 ≤ K)
    (hγ'0 : 0 ≤ γ') {η η' : P2Vec r}
    (hdec : ∀ θ ∈ Θc, ∀ ω, |P.ℓ θ η ω - P.ℓ θ η' ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hs : (d : ℝ) < s) (hsb : 4 * bbar ≤ 2 * γ' - s) (hC₀ : 0 ≤ C₀)
    (hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀) (b : ℕ → ℝ) {n : ℕ} (hbn : b n ≤ bbar)
    {u : Fin q → ℝ} (hu : u ∈ P.calU L Δ Θc b n) (hη' : η' ∈ H) :
    Integrable (fun ω => ((P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u η' ω) ^ 2 *
      (P.p1CovC L Kd x Δ).gD n ω) ∧
    ∫ ω, ((P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u η' ω) ^ 2 *
      (P.p1CovC L Kd x Δ).gD n ω ≤
      C₀ * ((Real.exp ((1 + CF) * RΘ + BH) * (Real.exp K * K)) ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-s)) := by
  set C := P.p1CovC L Kd x Δ
  obtain ⟨-, hgrow, -⟩ := P.range_calU L Kd x Δ hN b hu hη'
  set θ := P.cptN L Δ n u
  have hθ : θ ∈ Θc := hu.1
  set B0 := Real.exp ((1 + CF) * RΘ + BH)
  set Kc := (B0 * (Real.exp K * K)) ^ 2
  have hint : Integrable fun ω : E => (1 + ‖ω‖) ^ (-s) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hs)
  have hgD0 : ∀ ω, 0 ≤ C.gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
  -- pointwise bound
  have hpt : ∀ ω : E, (C.rE n u η ω - C.rE n u η' ω) ^ 2 ≤ Kc * (1 + ‖ω‖) ^ (-s) := by
    intro ω
    have hpos : (0 : ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    have e : C.rE n u η ω - C.rE n u η' ω =
        (1 + C.rE n u η' ω) * (Real.exp (P.ℓ θ η ω - P.ℓ θ η' ω) - 1) := by
      have h1 := P.one_add_rE L Kd x Δ n u η ω
      have h2 := P.one_add_rE L Kd x Δ n u η' ω
      have : C.rE n u η ω = (1 + C.rE n u η' ω) * Real.exp (P.ℓ θ η ω - P.ℓ θ η' ω) - 1 := by
        rw [h2, ← Real.exp_add]
        have : P.ℓ (P.cptN L Δ n u) η' ω - P.ℓ P.ϑ0 P.η0 ω + (P.ℓ θ η ω - P.ℓ θ η' ω) =
            P.ℓ (P.cptN L Δ n u) η ω - P.ℓ P.ϑ0 P.η0 ω := by simp only [θ]; ring
        rw [this, ← h1]; ring
      rw [this]; ring
    have hr0 : 0 ≤ 1 + C.rE n u η' ω := by rw [P.one_add_rE]; exact (Real.exp_pos _).le
    have hd := hdec θ hθ ω
    have hw1 := wP_le_one hγ'0 ω
    have hw0 := wP_nonneg γ' ω
    have ht : |P.ℓ θ η ω - P.ℓ θ η' ω| ≤ K := hd.trans (mul_le_of_le_one_right hK hw1)
    have hexp : |Real.exp (P.ℓ θ η ω - P.ℓ θ η' ω) - 1| ≤ Real.exp K * K * GaussianLean.R1.wP γ' ω := by
      refine (abs_exp_sub_one_le _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.2 ht) hd (abs_nonneg _) (Real.exp_pos _).le
    have hg : 1 + C.rE n u η' ω ≤ B0 * (1 + ‖ω‖) ^ (2 * b n) := hgrow ω
    have habs : |C.rE n u η ω - C.rE n u η' ω| ≤
        B0 * (Real.exp K * K) * ((1 + ‖ω‖) ^ (2 * b n) * GaussianLean.R1.wP γ' ω) := by
      rw [e, abs_mul, abs_of_nonneg hr0]
      calc (1 + C.rE n u η' ω) * |Real.exp (P.ℓ θ η ω - P.ℓ θ η' ω) - 1|
          ≤ (B0 * (1 + ‖ω‖) ^ (2 * b n)) * (Real.exp K * K * GaussianLean.R1.wP γ' ω) :=
            mul_le_mul hg hexp (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hpow : ((1 + ‖ω‖) ^ (2 * b n) * GaussianLean.R1.wP γ' ω) ^ 2 ≤ (1 + ‖ω‖) ^ (-s) := by
      unfold GaussianLean.R1.wP
      rw [← Real.rpow_add hpos, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by push_cast; nlinarith)
    have hsq : (C.rE n u η ω - C.rE n u η' ω) ^ 2 ≤
        (B0 * (Real.exp K * K)) ^ 2 * ((1 + ‖ω‖) ^ (2 * b n) * GaussianLean.R1.wP γ' ω) ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc _ ≤ _ := hsq
      _ ≤ Kc * (1 + ‖ω‖) ^ (-s) := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  have hm : Measurable fun ω => (C.rE n u η ω - C.rE n u η' ω) ^ 2 * C.gD n ω :=
    (((C.measurable_rE n u η).sub (C.measurable_rE n u η')).pow_const 2).mul (C.measurable_gD n)
  have hdom : ∀ ω, (C.rE n u η ω - C.rE n u η' ω) ^ 2 * C.gD n ω ≤ C₀ * (Kc * (1 + ‖ω‖) ^ (-s)) :=
    fun ω => by
      calc _ ≤ (Kc * (1 + ‖ω‖) ^ (-s)) * C₀ := mul_le_mul (hpt ω) (hgD n ω) (hgD0 ω) (by positivity)
        _ = _ := by ring
  have hi : Integrable fun ω => (C.rE n u η ω - C.rE n u η' ω) ^ 2 * C.gD n ω := by
    refine ((hint.const_mul Kc).const_mul C₀).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hgD0 ω))]
    exact hdom ω
  refine ⟨hi, ?_⟩
  calc ∫ ω, (C.rE n u η ω - C.rE n u η' ω) ^ 2 * C.gD n ω
      ≤ ∫ ω : E, C₀ * (Kc * (1 + ‖ω‖) ^ (-s)) := integral_mono hi ((hint.const_mul Kc).const_mul C₀) hdom
    _ = C₀ * (Kc * ∫ ω : E, (1 + ‖ω‖) ^ (-s)) := by rw [integral_const_mul, integral_const_mul]

/-- **`LkKEqui` for `repQ`**: under the hypotheses of `lkNuisRemPtK_repQ_core`, `𝒦ₙ` is uniformly equicontinuous on
`{‖u‖ ≤ T} × H` (`abs_klPart_sub_le`, `‖E(u,η) − E(u',η')‖²_HS ≤ 2Q_M‖u−u'‖² + 2C_η'‖η−η'‖²`). -/
theorem lkKEqui_repQ_core [MeasurableSpace (P2Vec r)] (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) {K Dm : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ Dm)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    (hb0 : Tendsto b atTop (𝓝 0)) :
    LkKEqui ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂)
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) := by
  intro U 𝒰 Ha H₁ hA T t ht
  obtain ⟨hP, hF1, h2, -, h4, -, hE, hN1, -, -, hB⟩ := hA
  obtain ⟨h𝒰c, h𝒰b, -, -, -, -, hη0a, -, -, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨CN, hN1'⟩ := hN1
  have hη0a' : P.η0 ∈ Ha := hη0a
  have hγ' := hSB.γ'_gt
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hγ0 : 0 ≤ γ' := by linarith
  have hDm0 : 0 ≤ Dm := by have := hDm P.η0 hN.η0mem; rw [sub_self, norm_zero] at this; exact this
  -- `C_η ≥ 0`
  have h0cal : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ P.calU L Δ Θc b n := by
    filter_upwards [h𝒰b 0, hN1'] with n hn hN'
    exact (hN' 0 (hn (mem_closedBall_self le_rfl)) P.η0 hη0a').1
  have hϑ0 : P.ϑ0 ∈ Θc := by
    obtain ⟨n, hn⟩ := h0cal.exists
    have := hn.1
    rwa [P.cptN_zero] at this
  have hCη : 0 ≤ Cη := by
    have h := (norm_nonneg _).trans (hSB.dη_bd P.ϑ0 hϑ0 P.η0 (hSB.sub' hN.η0mem) 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  -- the decaying Lipschitz bound in `η`
  have hlipη : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ η' ∈ H, ∀ ω,
      |P.ℓ θ η ω - P.ℓ θ η' ω| ≤ (Cη * ‖η - η'‖) * GaussianLean.R1.wP γ' ω := by
    intro θ hθ η hη η' hη' ω
    have hmvt := hSB.conv'.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun η'' => P.ℓ θ η'' ω) (f' := fun η'' => Dη θ η'' ω) (C := Cη * GaussianLean.R1.wP γ' ω)
      (fun η'' hη'' => (hSB.dη θ hθ η'' hη'' ω).hasFDerivWithinAt) (fun η'' hη'' => hSB.dη_bd θ hθ η'' hη'' ω)
      (hSB.sub' hη') (hSB.sub' hη)
    rw [Real.norm_eq_abs] at hmvt
    calc _ ≤ Cη * GaussianLean.R1.wP γ' ω * ‖η - η'‖ := hmvt
      _ = _ := by ring
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ := fun n ω =>
    (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  have hb' : ∀ᶠ n in atTop, b n ≤ (γ' - d / 2) / 4 :=
    (hb0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (γ' - d / 2) / 4))).mono fun n hn => hn.le
  set B0 := Real.exp ((1 + CF) * RΘ + BH) with hB0
  set Is := ∫ ω : E, (1 + ‖ω‖) ^ (-(γ' + d / 2)) with hIs
  have hIs0 : 0 ≤ Is := integral_nonneg fun ω => Real.rpow_nonneg (by positivity) _
  set Cd := C₀ * ((B0 * (Real.exp K * K)) ^ 2 * Is) with hCd
  set Ce := C₀ * ((B0 * Real.exp (Cη * (2 * Dm))) ^ 2 * Cη ^ 2 * Is) with hCe
  -- the `L²` representation
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ)
    (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b (CsN RΘ CF BH)) with hRdef
  have hw : ∀ j, Measurable (fun ω : E => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hMm : ∀ n a, Measurable (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b (CsN RΘ CF BH) n a) :=
    fun n a => P.measurable_MeC _ hw L Δ b _ n a
  have h2' : HF2 (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂) {P.η0} :=
    fun T' ε hε => (h2 T' ε hε).mono fun n hn v hv ξ hξ a => hn v hv ξ (by rw [mem_singleton_iff.1 hξ]; exact hη0a') a
  have hLM := P1CovData.l2_localM_of_tr Wh hMm h𝒰b hη0a' h2' h4 hE
  have hR := P1CovData.l2_regL4_of_tr Wh hMm (fun n a => P.DrC_meas L Δ n P.η0 a) h4
  obtain ⟨Qm, hQm0, hQm⟩ := L2Rep.int_sumM_sq_le_of (R := R) hLM.2.1 hR.2.2.1
    (hR.2.2.2.mono fun n hn a => (hn a).1)
  have hEl : R.HE 𝒰 Ha := P1CovData.l2_HE_of_tr Wh hE
  have hT0 : ∀ u : Fin q → ℝ, u ∈ closedBall (0 : Fin q → ℝ) T → ‖u‖ ≤ T := fun u hu => mem_closedBall_zero_iff.1 hu
  -- the constants
  set c := c₁
  set S := 2 * |Cd| + 2 * (T ^ 2 * Qm) with hSdef
  set Cl := 2 * Qm + 2 * |Ce| with hCldef
  set κ := 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt Cl with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨t / (κ + 1), div_pos ht (by linarith), ?_⟩
  filter_upwards [hF1ev, h𝒰b T, hN1', hb', hLM.2.2 T, hEl, hQm] with n hFn hbT hN' hbn' hEn hEln hQn
  intro w hw w' hw' hdw
  have hu𝒰 : w.1 ∈ 𝒰 n := hbT hw.1
  have hu'𝒰 : w'.1 ∈ 𝒰 n := hbT hw'.1
  have hcal : ∀ u ∈ closedBall (0 : Fin q → ℝ) T, ∀ η ∈ Ha, u ∈ P.calU L Δ Θc b n := fun u hu η hη =>
    (hN' u (hbT hu) η hη).1
  have hwH : w.2 ∈ H := hB _ hw.2
  have hw'H : w'.2 ∈ H := hB _ hw'.2
  -- `𝒦 = klPart E`
  have hk : ∀ v ξ, ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).klM n v ξ =
      klPart (P1CovData.Emat Wh n v ξ) := fun v ξ => by
    have hW := P1CovData.l2Rep_whitens (C := P.p1CovC L Kd x Δ) (Wh := Wh) 0 0 0
    obtain ⟨hQ, e⟩ := ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).Ef_eq_cj_l2 hW rfl n v ξ
    rw [CovData.klM_eq_klPart, e, klPart_cj hQ]
    rfl
  rw [hk, hk]
  -- `‖E(u,η₀)‖²_HS ≤ T²Q_M`
  have hEc : ∀ u ∈ closedBall (0 : Fin q → ℝ) T, hs2 (P1CovData.Emat Wh n u P.η0) ≤ T ^ 2 * Qm := by
    intro u hu
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, R.Ept n (s • u) R.η₀ := fun s hs =>
      hEn (s • u) (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hT0 u hu)) R.η₀ (mem_singleton _)
    have hpt : ∀ p, R.r n u R.η₀ p ^ 2 * chrW (R.φ n) p ≤
        ‖u‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) := fun p => by
      have h1 := R.abs_r_le n u hseg p
      have hc := chrW_nonneg (R.φ n) p
      have h2 : R.r n u R.η₀ p ^ 2 ≤ (‖u‖ * ∑ a, R.M n a p) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc _ ≤ (‖u‖ * ∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p := mul_le_mul_of_nonneg_right h2 hc
        _ = _ := by ring
    have hchr : Integrable (chrW (R.φ n)) (R.ν n) := by
      have := integrable_finsetSum Finset.univ fun i _ => ((R.ortho n).memLp i).integrable_sq
      exact this.congr (Eventually.of_forall fun x => by simp [chrW])
    have hi : Integrable (fun p => R.r n u R.η₀ p ^ 2 * chrW (R.φ n) p) (R.ν n) := by
      refine (hQn.1.const_mul (‖u‖ ^ 2)).mono' (((hR.1 n u).pow 2).mul hchr.aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]
      exact hpt p
    have h3 := R.hs2_l2Mat_le_of_sq (hR.1 n u) hi
    have hu2 : ‖u‖ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hT0 u hu) 2
    calc hs2 (P1CovData.Emat Wh n u P.η0) = hs2 (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := rfl
      _ ≤ _ := h3
      _ ≤ ∫ p, ‖u‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) ∂R.ν n :=
          integral_mono hi (hQn.1.const_mul _) hpt
      _ = ‖u‖ ^ 2 * ∫ p, (∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p ∂R.ν n := integral_const_mul _ _
      _ ≤ ‖u‖ ^ 2 * Qm := mul_le_mul_of_nonneg_left hQn.2 (sq_nonneg _)
      _ ≤ T ^ 2 * Qm := mul_le_mul_of_nonneg_right hu2 hQm0
  -- `‖E(u,η)‖²_HS ≤ S`
  have hES : ∀ u ∈ closedBall (0 : Fin q → ℝ) T, ∀ η ∈ Ha, hs2 (P1CovData.Emat Wh n u η) ≤ S := by
    intro u hu η hη
    obtain ⟨i1, b1⟩ := P.int_rdiff_sq_le L Kd x Δ hN Wh hK hγ0 hdec (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' (hcal u hu η hη) (hB η hη)
    have m1 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n u η).sub ((P.p1CovC L Kd x Δ).measurable_rE n u P.η0)
    have a1 : hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0) ≤ Cd := by
      rw [P1CovData.Emat_sub_eq]
      exact (P1CovData.hs2_l2Mat_fst_le Wh n m1 i1).trans b1
    have a2 := hs2_add_le (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0) (P1CovData.Emat Wh n u P.η0)
    rw [sub_add_cancel] at a2
    have := hEc u hu
    have := le_abs_self Cd
    simp only [S]; linarith
  -- the `u`-increment
  have hEu : hs2 (P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w.2) ≤ ‖w.1 - w'.1‖ ^ 2 * Qm := by
    set u := w.1
    set u' := w'.1
    set η := w.2
    have hpt0 : ∀ p, |R.r n u η p - R.r n u' η p| ≤ (∑ a, R.M n a p) * ‖u - u'‖ := fun p => by
      have hmvt := (h𝒰c n).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun v => R.r n v η p) (f' := fun v => R.Dr n v η p) (C := ∑ a, R.M n a p)
        (fun v hv => ((hEln v hv η hw.2) p).1.hasFDerivWithinAt) (fun v hv => R.norm_Dr_le (hEln v hv η hw.2) p)
        hu'𝒰 hu𝒰
      rwa [Real.norm_eq_abs] at hmvt
    have hpt : ∀ p, (R.r n u η p - R.r n u' η p) ^ 2 * chrW (R.φ n) p ≤
        ‖u - u'‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) := fun p => by
      have hc := chrW_nonneg (R.φ n) p
      have h2 : (R.r n u η p - R.r n u' η p) ^ 2 ≤ ((∑ a, R.M n a p) * ‖u - u'‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt0 p) 2
      calc _ ≤ ((∑ a, R.M n a p) * ‖u - u'‖) ^ 2 * chrW (R.φ n) p := mul_le_mul_of_nonneg_right h2 hc
        _ = _ := by ring
    have hchr : Integrable (chrW (R.φ n)) (R.ν n) := by
      have := integrable_finsetSum Finset.univ fun i _ => ((R.ortho n).memLp i).integrable_sq
      exact this.congr (Eventually.of_forall fun x => by simp [chrW])
    have hrm : AEStronglyMeasurable (fun p => R.r n u η p - R.r n u' η p) (R.ν n) :=
      ((((P.p1CovC L Kd x Δ).measurable_rE n u η).sub ((P.p1CovC L Kd x Δ).measurable_rE n u' η)).comp
        measurable_fst).aestronglyMeasurable
    have hi : Integrable (fun p => (R.r n u η p - R.r n u' η p) ^ 2 * chrW (R.φ n) p) (R.ν n) := by
      refine (hQn.1.const_mul (‖u - u'‖ ^ 2)).mono' ((hrm.pow 2).mul hchr.aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]
      exact hpt p
    have h3 := R.hs2_l2Mat_le_of_sq hrm hi
    rw [P1CovData.Emat_sub_eq]
    calc _ = hs2 (l2Mat (R.ν n) (R.φ n) (fun p => R.r n u η p - R.r n u' η p)) := rfl
      _ ≤ _ := h3
      _ ≤ ∫ p, ‖u - u'‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) ∂R.ν n :=
          integral_mono hi (hQn.1.const_mul _) hpt
      _ = ‖u - u'‖ ^ 2 * ∫ p, (∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p ∂R.ν n := integral_const_mul _ _
      _ ≤ ‖u - u'‖ ^ 2 * Qm := mul_le_mul_of_nonneg_left hQn.2 (sq_nonneg _)
  -- the `η`-increment
  have hEη : hs2 (P1CovData.Emat Wh n w'.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2) ≤ ‖w.2 - w'.2‖ ^ 2 * Ce := by
    have hd2 : ‖w.2 - w'.2‖ ≤ 2 * Dm := by
      have := norm_sub_le (w.2 - P.η0) (w'.2 - P.η0)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hDm _ hwH, hDm _ hw'H]
    have hKη : 0 ≤ Cη * ‖w.2 - w'.2‖ := mul_nonneg hCη (norm_nonneg _)
    obtain ⟨i1, b1⟩ := P.int_rdiff_sq_le' L Kd x Δ hN Wh hKη hγ0
      (fun θ hθ ω => hlipη θ hθ _ hwH _ hw'H ω) (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' (hcal _ hw'.1 _ hw'.2) hw'H
    have m1 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n w'.1 w.2 ω - (P.p1CovC L Kd x Δ).rE n w'.1 w'.2 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n _ _).sub ((P.p1CovC L Kd x Δ).measurable_rE n _ _)
    rw [P1CovData.Emat_sub_eq]
    refine (P1CovData.hs2_l2Mat_fst_le Wh n m1 i1).trans (b1.trans ?_)
    have hexp : Real.exp (Cη * ‖w.2 - w'.2‖) ≤ Real.exp (Cη * (2 * Dm)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd2 hCη)
    have hsq : (B0 * (Real.exp (Cη * ‖w.2 - w'.2‖) * (Cη * ‖w.2 - w'.2‖))) ^ 2 ≤
        (B0 * Real.exp (Cη * (2 * Dm))) ^ 2 * Cη ^ 2 * ‖w.2 - w'.2‖ ^ 2 := by
      have e : (B0 * (Real.exp (Cη * ‖w.2 - w'.2‖) * (Cη * ‖w.2 - w'.2‖))) ^ 2 =
          (B0 * Real.exp (Cη * ‖w.2 - w'.2‖)) ^ 2 * Cη ^ 2 * ‖w.2 - w'.2‖ ^ 2 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hexp (by positivity)) 2
    calc C₀ * ((B0 * (Real.exp (Cη * ‖w.2 - w'.2‖) * (Cη * ‖w.2 - w'.2‖))) ^ 2 * Is)
        ≤ C₀ * (((B0 * Real.exp (Cη * (2 * Dm))) ^ 2 * Cη ^ 2 * ‖w.2 - w'.2‖ ^ 2) * Is) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hIs0) hC₀
      _ = ‖w.2 - w'.2‖ ^ 2 * Ce := by simp only [Ce]; ring
  -- combine
  have hdist1 : ‖w.1 - w'.1‖ ≤ dist w w' := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hdist2 : ‖w.2 - w'.2‖ ≤ dist w w' := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hdiff : hs2 (P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2) ≤ Cl * dist w w' ^ 2 := by
    have e : P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2 =
        (P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w.2) +
          (P1CovData.Emat Wh n w'.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2) := by abel
    rw [e]
    refine (hs2_add_le _ _).trans ?_
    have d1 : ‖w.1 - w'.1‖ ^ 2 ≤ dist w w' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist1 2
    have d2 : ‖w.2 - w'.2‖ ^ 2 ≤ dist w w' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist2 2
    have e1 := mul_le_mul_of_nonneg_right d1 hQm0
    have e2 := mul_le_mul_of_nonneg_right d2 (abs_nonneg Ce)
    have e3 : ‖w.2 - w'.2‖ ^ 2 * Ce ≤ ‖w.2 - w'.2‖ ^ 2 * |Ce| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    simp only [Cl]; nlinarith [hEu, hEη]
  have hsa : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n w.1 w.2).eigenvalues i := fun i =>
    (hFn w.1 hu𝒰 w.2 hw.2 i).1
  have hsb : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n w'.1 w'.2).eigenvalues i := fun i =>
    (hFn w'.1 hu'𝒰 w'.2 hw'.2 i).1
  have hm := abs_klPart_sub_le (P1CovData.Emat_isHermitian Wh n w'.1 w'.2) (P1CovData.Emat_isHermitian Wh n w.1 w.2)
    hc₁ hsb hsa (hES _ hw'.1 _ hw'.2) (hES _ hw.1 _ hw.2)
  have hsq : Real.sqrt (hs2 (P1CovData.Emat Wh n w.1 w.2 - P1CovData.Emat Wh n w'.1 w'.2)) ≤
      Real.sqrt Cl * dist w w' := by
    calc _ ≤ Real.sqrt (Cl * dist w w' ^ 2) := Real.sqrt_le_sqrt hdiff
      _ = Real.sqrt Cl * dist w w' := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
  have hlt : κ * dist w w' < t := by
    rw [lt_div_iff₀ (by linarith)] at hdw
    have := mul_le_mul_of_nonneg_left (le_of_lt hdw) hκ0
    nlinarith [dist_nonneg (x := w) (y := w')]
  calc |klPart (P1CovData.Emat Wh n w.1 w.2) - klPart (P1CovData.Emat Wh n w'.1 w'.2)|
      ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * Real.sqrt (hs2 (P1CovData.Emat Wh n w.1 w.2 -
          P1CovData.Emat Wh n w'.1 w'.2)) := hm
    _ ≤ 2 * (2 / c) ^ 2 * Real.sqrt S * (Real.sqrt Cl * dist w w') :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = κ * dist w w' := by simp only [κ]; ring
    _ < t := hlt

end NlBetaFamily

end MLEJets.NlBeta
