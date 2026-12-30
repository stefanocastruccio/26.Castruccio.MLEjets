import MLEJets.Bridge.NlBetaNoisyID1Ident_53c

/-!
# The truncation hypothesis of (ID1) for the general noisy family

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b)–(c), *(K) on `Uₙ`*: "`∫(r_p − r^≤_p)² dμ^ε_T =
∫_{|ω|>A}(r_p − c_p)² dμ^ε_T ≤ 2∫_{|ω|>A}r_p² dμ^ε_T + 2c_p²μ^ε_T{|ω|>A}`, where `∫_{|ω|>A}r_p² dμ^ε_T = o(1)` for
`C_A` large because `|r_p| ≤ C(1+|ω|)^{κₙ}`, and `μ^ε_T{|ω|>A} ≤ ϰ∫_{|ω|>A}f₀ → 0`".

* `fieldSymb_eq_rE_53c`: the noisy field symbol is the noiseless `r` at `jetRest u`.
* **`truncTail_53c`**: on the near region `𝒰ₙ(Θ', bₙ)` with `bₙlog(1+A) ≤ B_b` and `8bₙ ≤ 2β₀ − d`:
  `S f₀ ∈ L¹`, `(r − r^≤)²f₀ ∈ L¹` and `∫(r − r^≤)²k^ε_Tf₀ ≤ C₃(K C₀/σ₀²)·dV_dA^{d−s₀}/(s₀ − d)`,
  `s₀ = β₀ + d/2` (`|r| ≤ (e^{B'}+1)(1+|ω|)^{2bₙ}`, `|c_p| ≤ e^{B_m}+1`, `k^ε_Tf₀ ≤ Kf₀/σ₀²`, `setIntegral_tail_le`).
* `Lsc_tendsto_53c`: `Lₙ = log N_n → ∞`.
* **`nlbeta_c_eta0_paper_G_53c`**: `nlbeta_c_eta0_paper_F_53c` with the truncation hypothesis derived from
  `KₙAₙ^{d−s₀} ≤ C_A` (a truncation radius `Aₙ = K_n^{C_A}` with `C_A(β₀ − d/2) ≥ 1`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
  MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Lₙ = Lsc β₀ Kₙ → ∞`. -/
lemma Lsc_tendsto_53c {β0 : ℝ} (hβ : 0 < β0) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    Tendsto (fun n => Lsc β0 (K n)) atTop atTop := by
  have h1 : Tendsto (fun n => Real.log (K n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  have h2 := h1.atTop_div_const (by positivity : 0 < 2 * β0)
  exact h2.congr fun n => (Lsc_eq _).symm

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

/-- The noisy field symbol is the noiseless `r = F/f₀ − 1` at `jetRest u`. -/
lemma fieldSymb_eq_rE_53c (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (u : P2Vec (q + 1)) (ω : E) :
    P.fieldSymb_52u L Δ n u ω = (P.p1CovC L K xd (jetΔ Δ)).rE n (jetRest q u.ofLp) P.η0 ω := by
  show Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) / P.f0 ω - 1 =
    Real.exp (P.ℓ (P.cptN L (jetΔ Δ) n (jetRest q u.ofLp)) P.η0 ω) / P.f0 ω - 1
  congr 4

set_option maxHeartbeats 4000000 in
/-- **The truncation hypothesis on the near region** (see the module docstring). -/
theorem truncTail_53c (hd : 1 ≤ d) (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} (γ : Fin q → ℝ) {R CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) R CF BH) (b : ℕ → ℝ) (A : ℕ → ℝ) {n : ℕ} {u : P2Vec (q + 1)}
    (hu : jetRest q u.ofLp ∈ P.calU L (jetΔ Δ) Θc b n) {Bb : ℝ} (hA : 0 < A n)
    (hbA : b n * Real.log (1 + A n) ≤ Bb) (hb8 : 8 * b n ≤ 2 * P.β0 - d) :
    (Integrable fun ω => P.nSym_53c L K xd Δ A n u ω * P.f0 ω) ∧
    (Integrable fun ω => (P.fieldSymb_52u L Δ n u ω - P.nSym_53c L K xd Δ A n u ω) ^ 2 * P.f0 ω) ∧
    ∫ ω, (P.fieldSymb_52u L Δ n u ω - P.nSym_53c L K xd Δ A n u ω) ^ 2 * gramDensEps volume (xd n) P.f0 σ0sq ω ≤
      (2 * (Real.exp ((1 + CF) * R + BH) + 1) ^ 2 + 2 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) + 1) ^ 2) *
        ((K n : ℝ) * P.C0 / σ0sq) *
        (d * (volume : Measure E).real (ball 0 1) *
          (A n ^ ((d : ℝ) - (P.β0 + d / 2)) / ((P.β0 + d / 2) - d))) := by
  classical
  set u' := jetRest q u.ofLp
  set Δ' := jetΔ Δ
  set B1 : ℝ := (1 + CF) * R + BH
  set Bm : ℝ := (1 + CF) * R + BH + 2 * Bb
  set s0 : ℝ := P.β0 + d / 2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : (d : ℝ) < s0 := by simp only [s0]; linarith [P.dim_lt]
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hu.2
  have hCF := hN.CF_nonneg
  obtain ⟨-, hup, hband⟩ := P.range_calU L K xd Δ' hN b hu hN.η0mem
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcp⟩ := P.decomp_rTr L K xd Δ' γ hN b hu hA.le hbA
  set cp := P.cpT L Δ' n u' (A n)
  set rr : E → ℝ := fun ω => (P.p1CovC L K xd Δ').rE n u' P.η0 ω
  have hG : ∀ ω, P.fieldSymb_52u L Δ n u ω = rr ω := P.fieldSymb_eq_rE_53c L K xd Δ n u
  have hS : ∀ ω, P.nSym_53c L K xd Δ A n u ω = if ‖ω‖ ≤ A n then rr ω else cp := fun ω => rfl
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hE1 := Real.exp_pos B1
  have hEm := Real.exp_pos Bm
  -- `1 + r > 0`
  have hpos : ∀ ω, 0 < 1 + rr ω := fun ω => by
    show 0 < 1 + (Real.exp (P.ℓ (P.cptN L Δ' n u') P.η0 ω) / P.f0 ω - 1)
    have := hf0 ω
    have : 0 < Real.exp (P.ℓ (P.cptN L Δ' n u') P.η0 ω) / P.f0 ω := by positivity
    linarith
  -- `|r| ≤ (e^{B'}+1)(1+|ω|)^{2b}`
  have hrr : ∀ ω, |rr ω| ≤ (Real.exp B1 + 1) * (1 + ‖ω‖) ^ (2 * b n) := fun ω => by
    have h1 := hup ω
    have h0 := hpos ω
    have hp : 1 ≤ (1 + ‖ω‖) ^ (2 * b n) := Real.one_le_rpow (by linarith [norm_nonneg ω]) (by positivity)
    rw [abs_le]
    constructor
    · nlinarith
    · have : rr ω ≤ Real.exp B1 * (1 + ‖ω‖) ^ (2 * b n) := by simp only [rr]; linarith
      nlinarith
  -- `|S| ≤ e^{B_m} + 1`
  have hSb : ∀ ω, |P.nSym_53c L K xd Δ A n u ω| ≤ Real.exp Bm + 1 := fun ω => by
    rw [hS]
    split_ifs with hω
    · obtain ⟨h1, h2⟩ := hband (A n) Bb hbA ω hω
      have h3 := Real.exp_pos (-Bm)
      rw [abs_le]; constructor <;> simp only [rr] at h1 h2 ⊢ <;> linarith
    · exact hcp
  have hSm : Measurable (P.nSym_53c L K xd Δ A n u) := P.measurable_rTr _ _ _ _ _ _ _ _
  have hGm : Measurable (P.fieldSymb_52u L Δ n u) := P.fieldSymb_meas_52u L Δ n u
  set C3 : ℝ := 2 * (Real.exp B1 + 1) ^ 2 + 2 * (Real.exp Bm + 1) ^ 2 with hC3
  have hC30 : 0 ≤ C3 := by positivity
  have hdiff : ∀ ω, (P.fieldSymb_52u L Δ n u ω - P.nSym_53c L K xd Δ A n u ω) ^ 2 ≤
      (closedBall (0 : E) (A n))ᶜ.indicator (fun ω => C3 * (1 + ‖ω‖) ^ (4 * b n)) ω := fun ω => by
    rw [hG, hS]
    by_cases hω : ‖ω‖ ≤ A n
    · simp [Set.indicator_apply, hω]
    · have hω' : A n < ‖ω‖ := lt_of_not_ge hω
      simp only [Set.indicator_apply, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hω,
        not_false_eq_true, ite_true, ite_false]
      have h1 := hrr ω
      set p := (1 + ‖ω‖) ^ (2 * b n) with hpdef
      have hp1 : 1 ≤ p := Real.one_le_rpow (by linarith [norm_nonneg ω]) (by positivity)
      have hp4 : (1 + ‖ω‖) ^ (4 * b n) = p ^ 2 := by
        rw [hpdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
      rw [hp4]
      have hr2 : rr ω ^ 2 ≤ (Real.exp B1 + 1) ^ 2 * p ^ 2 := by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hc2 : cp ^ 2 ≤ (Real.exp Bm + 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcp 2
      have hsq : (rr ω - cp) ^ 2 ≤ 2 * rr ω ^ 2 + 2 * cp ^ 2 := by nlinarith [sq_nonneg (rr ω + cp)]
      have h3 : (Real.exp Bm + 1) ^ 2 ≤ (Real.exp Bm + 1) ^ 2 * p ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hp1)
      rw [hC3]; nlinarith
  -- the decay `(1+|ω|)^{4b}f₀ ≤ C₀(1+|ω|)^{-s₀}`
  have hdec : ∀ ω : E, (1 + ‖ω‖) ^ (4 * b n) * P.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-s0) := fun ω => by
    have h1 : (1 : ℝ) ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    have h0 : (0 : ℝ) < 1 + ‖ω‖ := by linarith
    have hf := P.hi ω
    have hm : (1 + ‖ω‖) ^ (4 * b n) * (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ (1 + ‖ω‖) ^ (-s0) := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by simp only [s0]; linarith)
    calc (1 + ‖ω‖) ^ (4 * b n) * P.f0 ω ≤ (1 + ‖ω‖) ^ (4 * b n) * (P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = P.C0 * ((1 + ‖ω‖) ^ (4 * b n) * (1 + ‖ω‖) ^ (-(2 * P.β0))) := by ring
      _ ≤ P.C0 * (1 + ‖ω‖) ^ (-s0) := mul_le_mul_of_nonneg_left hm P.C0_pos.le
  have hind : ∀ ω, (closedBall (0 : E) (A n))ᶜ.indicator (fun ω => C3 * (1 + ‖ω‖) ^ (4 * b n)) ω ≤
      C3 * (1 + ‖ω‖) ^ (4 * b n) := fun ω => by
    by_cases hω : ω ∈ (closedBall (0 : E) (A n))ᶜ
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]; positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (hfi.const_mul (Real.exp Bm + 1)).mono' (hSm.mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf0 ω)]
    exact mul_le_mul_of_nonneg_right (hSb ω) (hf0 ω).le
  · have hfr : (finrank ℝ E : ℝ) < s0 := by rw [finrank_euclideanSpace_fin]; exact hs0
    refine ((integrable_one_add_norm hfr).const_mul (C3 * P.C0)).mono'
      (((hGm.sub hSm).pow_const 2).mul P.f0_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc (P.fieldSymb_52u L Δ n u ω - P.nSym_53c L K xd Δ A n u ω) ^ 2 * P.f0 ω
        ≤ C3 * (1 + ‖ω‖) ^ (4 * b n) * P.f0 ω :=
          mul_le_mul_of_nonneg_right ((hdiff ω).trans (hind ω)) (hf0 ω).le
      _ = C3 * ((1 + ‖ω‖) ^ (4 * b n) * P.f0 ω) := by ring
      _ ≤ C3 * (P.C0 * (1 + ‖ω‖) ^ (-s0)) := mul_le_mul_of_nonneg_left (hdec ω) hC30
      _ = C3 * P.C0 * (1 + ‖ω‖) ^ (-s0) := by ring
  · set g : E → ℝ := fun ω => (P.fieldSymb_52u L Δ n u ω - P.nSym_53c L K xd Δ A n u ω) ^ 2 *
      gramDensEps volume (xd n) P.f0 σ0sq ω with hgdef
    have hk0 : ∀ ω, 0 ≤ gramDensEps volume (xd n) P.f0 σ0sq ω :=
      gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
    have hkle : ∀ ω, gramDensEps volume (xd n) P.f0 σ0sq ω ≤ (K n : ℝ) * P.f0 ω / σ0sq :=
      gramDensEps_le_noise (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
    have hg0 : ∀ ω, 0 ≤ g ω := fun ω => mul_nonneg (sq_nonneg _) (hk0 ω)
    have hgm : Measurable g := ((hGm.sub hSm).pow_const 2).mul (measurable_gramDensEps (xd n) P.f0_meas σ0sq)
    have hzero : ∀ ω ∉ (closedBall (0 : E) (A n))ᶜ, g ω = 0 := fun ω hω => by
      have hω' : ‖ω‖ ≤ A n := by simpa using hω
      simp only [g, hG, hS, if_pos hω', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul]
    have hCg : 0 ≤ C3 * ((K n : ℝ) * P.C0 / σ0sq) := by have := P.C0_pos; positivity
    have hbnd : ∀ ω : E, A n < ‖ω‖ → g ω ≤ C3 * ((K n : ℝ) * P.C0 / σ0sq) * ‖ω‖ ^ (-s0) := fun ω hω => by
      have hω0 : 0 < ‖ω‖ := lt_trans hA hω
      have h1 : g ω ≤ C3 * (1 + ‖ω‖) ^ (4 * b n) * ((K n : ℝ) * P.f0 ω / σ0sq) :=
        mul_le_mul ((hdiff ω).trans (hind ω)) (hkle ω) (hk0 ω) (by positivity)
      have h2 : (1 + ‖ω‖) ^ (-s0) ≤ ‖ω‖ ^ (-s0) :=
        Real.rpow_le_rpow_of_nonpos hω0 (by linarith) (by simp only [s0]; have := P.dim_lt; linarith)
      have h3 := hdec ω
      calc g ω ≤ C3 * (1 + ‖ω‖) ^ (4 * b n) * ((K n : ℝ) * P.f0 ω / σ0sq) := h1
        _ = C3 * ((K n : ℝ) / σ0sq) * ((1 + ‖ω‖) ^ (4 * b n) * P.f0 ω) := by ring
        _ ≤ C3 * ((K n : ℝ) / σ0sq) * (P.C0 * (1 + ‖ω‖) ^ (-s0)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ C3 * ((K n : ℝ) / σ0sq) * (P.C0 * ‖ω‖ ^ (-s0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 P.C0_pos.le) (by positivity)
        _ = C3 * ((K n : ℝ) * P.C0 / σ0sq) * ‖ω‖ ^ (-s0) := by ring
    have ht := setIntegral_tail_le hd hs0 hA hCg hgm hg0 hbnd
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at ht
    exact ht

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family, with (ID1) derived up to the norming condition of the power
coordinates**: `nlbeta_c_eta0_paper_F_53c` with the truncation hypothesis derived (`truncTail_53c`) from a
truncation radius with `KₙAₙ^{d−(β₀+d/2)} ≤ C_A` (e.g. `Aₙ = K_n^{C_A}`, `C_A(β₀ − d/2) ≥ 1`). The remaining
(ID1)-specific inputs: `QuNearF3w` (`ass:F`(iii) at every point of `Θ'`), the Construction 2 scales, the
excision radius, `K'ₙ ≍ N_n`, and `c ≤ Δ_b²b_{γ_b}(K')²` for the coordinates other than `τ, β`. -/
theorem nlbeta_c_eta0_paper_G_53c
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    -- Construction 2 data
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    ∀ (hf : ℕ → ℝ), (∀ n, 0 < hf n) → Tendsto hf atTop (𝓝 0) →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ hf n) →
    ∀ (Kp : ℕ → ℝ), (∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - closeExp d m))) → Tendsto Kp atTop atTop →
    ∀ {CK : ℝ}, (∀ᶠ n in atTop, hf n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK) →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- `ass:nlbeta`(iv) at `K'`: the window `|β − β₀| ≤ C₀/log K'` and a slowly growing excision radius `ρ`
    ∀ {C0 : ℝ}, (∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) →
    -- `K'ₙ ≍ N_n` and the norming condition of the power coordinates
    ∀ {cK CKp : ℝ}, 0 < cK →
    (∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n ∧ Kp n ≤ CKp * noiseFreq P.β0 (K n)) →
    ∀ {cb : ℝ}, 0 < cb →
    (∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (Kp n)) →
    -- the truncation radius is large
    ∀ {CA : ℝ}, (∀ᶠ n in atTop, (K n : ℝ) * Atr n ^ ((d : ℝ) - (P.β0 + d / 2)) ≤ CA) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_F_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cK CKp hcK hKN cb hcb hbnorm CA hCA hfar hb hdes
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hβ0 : 0 < P.β0 := by
    have := P.dim_lt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hLT : Tendsto L atTop atTop := by
    have := Lsc_tendsto_53c hβ0 hK
    exact this.congr fun n => (hLn n).symm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hgap : 0 < 2 * P.β0 - d := by linarith [P.dim_lt]
  have hb8 : ∀ᶠ n in atTop, 8 * (2 / L n) ≤ 2 * P.β0 - d := by
    filter_upwards [hLT.eventually_ge_atTop (16 / (2 * P.β0 - d))] with n hn
    have hL0 : 0 < L n := lt_of_lt_of_le (by positivity) hn
    rw [show 8 * (2 / L n) = 16 / L n by ring, div_le_iff₀ hL0]
    rw [div_le_iff₀ hgap] at hn
    linarith
  set B1 : ℝ := (1 + (C + Real.log 2)) * R + BH
  set Bm : ℝ := (1 + (C + Real.log 2)) * R + BH + 2 * Bb
  set C3 : ℝ := 2 * (Real.exp B1 + 1) ^ 2 + 2 * (Real.exp Bm + 1) ^ 2
  set s0 : ℝ := P.β0 + d / 2
  have hs0 : (d : ℝ) < s0 := by simp only [s0]; linarith [P.dim_lt]
  set V := (volume : Measure E).real (ball 0 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set Cc : ℝ := C3 * (P.C0 / σ0sq) * (d * V / (s0 - d))
  have hCc : 0 ≤ Cc := by
    have : 0 < s0 - d := by linarith
    have := P.C0_pos
    positivity
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN
    hKK ρ hρT hρK Atr hbA hKA hC0 hρ1 hρ2 hcK hKN hcb hbnorm (CT := Cc * CA) ?_ hfar hb hdes
  have hApos : ∀ᶠ n in atTop, 0 < Atr n := by
    filter_upwards [hKA, hKpT.eventually_gt_atTop 0] with n h1 h2
    linarith
  filter_upwards [hbA, hb8, hApos, hCA] with n hbAn hb8n hAn hCAn u hu
  have hu' := P.nearSym_calU_53c L K xd D2ℓ σ0sq hσ h.sub γ κ Cs A0 wN Cn hu
  obtain ⟨h1, h2, h3⟩ := P.truncTail_53c L K xd hd (P.natΔ L K xd σ0sq) σ0sq hσ γ hN (fun n => 2 / L n) Atr hu'
    hAn hbAn hb8n
  refine ⟨h1, h2, h3.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hCAn hCc))⟩
  simp only [Cc, C3, B1, Bm, s0, V]
  ring

end NlBetaFamily

end MLEJets.NlBeta
