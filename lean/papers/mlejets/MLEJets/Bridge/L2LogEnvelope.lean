import MLEJets.Bridge.P3L2RepLocal
import MLEJets.Bridge.RepMatConcl
import GaussianLean.Matrices.L2CompressionUnbdd

/-!
# The local hypotheses `LocalM` with an unbounded (log) envelope

`L2Rep.localM_of_bounds` (and through it `lan_of_l2Rep_localM`, `noisy_lan`) needs `Δ_aa sup m_a → 0`: the
envelopes are bounded. The smoothness score of a Matérn family, `log(a + |ω|²)`, is not, and the paper replaces
the uniform sup by (`sec:lk-hyp`, `prop:nlbeta`(b)):

* (V3) `Δ_aa⁴∫m_a⁴Π dν → 0` (with `Δ_aa²∫m_a²Π dν ≤ C`), and
* the *local* sup `sup_{ρ ≤ A} Δ_aa m_a → 0` for each fixed `A` (which is all (F4) asks).

(F2) then follows by splitting the symbol at a level `δ` (`norm_l2Mat_le_split`):
`C_bΔm ≤ C_bδ + C_b(Δm)⁴/δ³`, so `‖Π∂ₐRΠ‖ ≤ C_bδ + C_bδ⁻³∫(Δm)⁴Π`.

* `L2Rep.hF2_of_L4`: (F2) from `|∂ₐr| ≤ C_bΔ_aa m_a` and (V3);
* `L2Rep.hF4_of_L4`: (F4) (envelope part) from (V3) and the local sup;
* `L2Rep.localM_of_logBounds`: `LocalM` (the log-envelope version of `localM_of_bounds`);
* `L2Rep.RegL4`: the regularity side conditions of `L2Rep.Reg` without the per-`n` bound `Mₐ ≤ B` (which fails for a
  log envelope): measurable symbols and envelopes, `Mₐ²Π`, `Mₐ⁴Π ∈ L¹`;
* `L2Rep.conditions_a_of_hyps_L4`, `L2Rep.repMatConcl_L4`: (H1)–(H3), `‖Dₐ‖ → 0` and `RepMatConcl` from `LocalM` and
  `RegL4` (the Bessel and linearity steps run on square-integrable symbols, `L2CompressionUnbdd`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix AsymptoticStats GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- `y ≤ δ + y⁴/δ³` for `y ≥ 0`, `δ > 0`. -/
lemma le_add_pow_four_div {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 < δ) : y ≤ δ + y ^ 4 / δ ^ 3 := by
  rcases le_total y δ with h | h
  · have : 0 ≤ y ^ 4 / δ ^ 3 := by positivity
    linarith
  · have h3 : δ ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hδ.le h 3
    have : y ≤ y ^ 4 / δ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc y * δ ^ 3 ≤ y * y ^ 3 := mul_le_mul_of_nonneg_left h3 hy
        _ = y ^ 4 := by ring
    linarith

/-- **(F2) from (V3)** (unbounded envelopes): balls in `𝒰ₙ`, `|∂_{u_a}r| ≤ C_bΔ_aa m_a` on `𝒰ₙ × H` and
`Δ_aa⁴∫m_a⁴Π dν → 0` give (F2) on `H`. No bound on `sup m_a` is used. -/
theorem hF2_of_L4 {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (hball : ∀ T : ℝ, ∀ᶠ n in atTop,
      Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hdm : ∀ n a u, ∀ η ∈ H, AEStronglyMeasurable (R.dr n a u η) (R.ν n))
    {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (hmm : ∀ n a, AEStronglyMeasurable (fun x => Δ n a * mₑ n a x) (R.ν n))
    (hd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ a x, |R.dr n a u η x| ≤ Cb * (Δ n a * mₑ n a x))
    (hint4 : ∀ n a, Integrable (fun x => (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x) (R.ν n))
    (hL4 : ∀ a, Tendsto (fun n => ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0)) :
    R.HF2 H := by
  intro T ε hε
  set δ : ℝ := ε / (2 * (Cb + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set κ : ℝ := ε * δ ^ 3 / (2 * (Cb + 1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hsmall : ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n ≤ κ := by
    rw [eventually_all]; intro a; exact (hL4 a).eventually (ge_mem_nhds hκ)
  filter_upwards [hball T, hd, hsmall] with n hb hn hs u hu η hη a
  have hu' : u ∈ 𝒰 n := hb (by simpa using hu)
  set h : X → ℝ := fun x => Cb * (Δ n a * mₑ n a x) ^ 4 / δ ^ 3 with hhdef
  have hh0 : ∀ x, 0 ≤ h x := fun x => by have := hΔm n a x; positivity
  have hhi : Integrable (fun x => h x * chrW (R.φ n) x) (R.ν n) :=
    ((hint4 n a).const_mul (Cb / δ ^ 3)).congr (ae_of_all _ fun x => by simp only [h]; ring)
  have hgh : ∀ x, |R.dr n a u η x| ≤ Cb * δ + h x := fun x => by
    refine (hn u hu' η hη a x).trans ?_
    have := mul_le_mul_of_nonneg_left (le_add_pow_four_div (hΔm n a x) hδ) hCb
    have e : Cb * (δ + (Δ n a * mₑ n a x) ^ 4 / δ ^ 3) = Cb * δ + h x := by simp only [h]; ring
    linarith
  have hI : ∫ x, h x * chrW (R.φ n) x ∂R.ν n = Cb / δ ^ 3 *
      ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n := by
    rw [← integral_const_mul]; congr 1; funext x; simp only [h]; ring
  refine (norm_l2Mat_le_split (R.ortho n) (hdm n a u η hη) (((hmm n a).pow 4).const_mul (Cb / δ ^ 3)
    |>.congr (ae_of_all _ fun x => by simp only [h, Pi.pow_apply]; ring)) hh0 hhi (by positivity) hgh).trans ?_
  rw [hI]
  have h1 : Cb / δ ^ 3 * ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n ≤ Cb / δ ^ 3 * κ :=
    mul_le_mul_of_nonneg_left (hs a) (by positivity)
  have h2 : Cb / δ ^ 3 * κ = Cb * ε / (2 * (Cb + 1)) := by
    rw [hκdef]; field_simp
  have h3 : Cb * δ = Cb * ε / (2 * (Cb + 1)) := by rw [hδdef]; ring
  have h4 : Cb * ε / (2 * (Cb + 1)) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- **(F4), envelope part, from (V3) and the local sup** (unbounded envelopes): `M_a = C_*Δ_aa m_a`,
`Δ_aa²∫m_a²Π dν ≤ C`, `Δ_aa⁴∫m_a⁴Π dν → 0`, and `sup_{ρ ≤ A} Δ_aa m_a → 0` for each `A`. -/
theorem hF4_of_L4 {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hM : ∀ n a x, R.M n a x = Cs * (Δ n a * mₑ n a x)) (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (hL2 : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C)
    (hL4 : ∀ a, Tendsto (fun n => ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0))
    (hloc : ∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, R.ρ n x ≤ A → Δ n a * mₑ n a x ≤ ε) : R.HF4 := by
  obtain ⟨C, hC⟩ := hL2
  refine ⟨fun n a x => by rw [hM]; exact mul_nonneg hCs (hΔm n a x), ⟨Cs ^ 2 * C, ?_⟩, fun a => ?_,
    fun a A ε hε => ?_⟩
  · filter_upwards [hC] with n hn a
    calc ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n
        = Cs ^ 2 * ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n := by
          rw [← integral_const_mul]; congr 1; funext x; rw [hM]; ring
      _ ≤ Cs ^ 2 * C := mul_le_mul_of_nonneg_left (hn a) (sq_nonneg _)
  · have e : (fun n => ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) =
        fun n => Cs ^ 4 * ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n := by
      funext n; rw [← integral_const_mul]; congr 1; funext x; rw [hM]; ring
    rw [e]; simpa using (hL4 a).const_mul (Cs ^ 4)
  · filter_upwards [hloc a A (ε / (Cs + 1)) (by positivity)] with n hn x hx
    rw [hM]
    calc Cs * (Δ n a * mₑ n a x) ≤ Cs * (ε / (Cs + 1)) := mul_le_mul_of_nonneg_left (hn x hx) hCs
      _ ≤ (Cs + 1) * (ε / (Cs + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp

/-- **`LocalM` with unbounded envelopes** (log-envelope version of `localM_of_bounds`): (V2) at `η₀` on balls,
`Δ_aa²∫m_a²Π dν ≤ C`, (V3) `Δ_aa⁴∫m_a⁴Π dν → 0`, and the local sup `sup_{ρ≤A} Δ_aa m_a → 0`; `M_a = C_*Δ_aa m_a`. -/
theorem localM_of_logBounds {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cb Cs : ℝ} (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a x, R.M n a x = Cs * (Δ n a * mₑ n a x)) (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (hmm : ∀ n a, AEStronglyMeasurable (fun x => Δ n a * mₑ n a x) (R.ν n))
    (hdm : ∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n))
    (hV2 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ x,
      HasFDerivAt (fun v => R.r n v R.η₀ x) (R.Dr n u R.η₀ x) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v R.η₀ x (Pi.single a 1)) (R.D2r n a u R.η₀ x) u) ∧
      (∀ a, |R.Dr n u R.η₀ x (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a x)) ∧
      (∀ a b, |R.D2r n a u R.η₀ x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x))))
    (hint4 : ∀ n a, Integrable (fun x => (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x) (R.ν n))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C')
    (hL4 : ∀ a, Tendsto (fun n => ∫ x, (Δ n a * mₑ n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0))
    (hloc : ∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, R.ρ n x ≤ A → Δ n a * mₑ n a x ≤ ε) :
    R.LocalM := by
  have hV2' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ ({R.η₀} : Set N), ∀ x,
      HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η x (Pi.single a 1)) (R.D2r n a u η x) u) ∧
      (∀ a, |R.Dr n u η x (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a x)) ∧
      (∀ a b, |R.D2r n a u η x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x))) :=
    hV2.mono fun n hn u hu η hη x => by rw [Set.mem_singleton_iff.1 hη]; exact hn u hu x
  have hE := R.hE_of_bounds hCs hM hΔm hV2'
  refine ⟨?_, R.hF4_of_L4 (zero_le_one.trans ((le_max_right _ _).trans hCs)) hM hΔm hL2 hL4 hloc,
    fun T => ?_⟩
  · exact R.hF2_of_L4 hball (fun n a u η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hdm n a u) hCb hΔm
      hmm (hV2'.mono fun n hn u hu η hη a x => (hn u hu η hη x).2.2.1 a) hint4 hL4
  · filter_upwards [hE, hball T] with n hn hb u hu η hη
    exact hn u (hb (by simpa using hu)) η hη

/-! ### (H1)–(H3) with unbounded envelopes -/

/-- Regularity side conditions for unbounded envelopes (`Reg` without `Mₐ ≤ B`): measurable symbols at `η₀` and
envelopes; for all large `n`, `Mₐ²Π`, `Mₐ⁴Π ∈ L¹`. -/
def RegL4 : Prop :=
  (∀ n u, AEStronglyMeasurable (R.r n u R.η₀) (R.ν n)) ∧
  (∀ n a, AEStronglyMeasurable (R.dr n a 0 R.η₀) (R.ν n)) ∧
  (∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n)) ∧
  ∀ᶠ n in atTop, ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
    Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n)

/-- **(S2), quantitative, unbounded envelopes**: as `trace_gRem_le`, with `Mₐ²Π`, `Mₐ⁴Π ∈ L¹` in place of `Mₐ ≤ Bₐ`. -/
theorem trace_gRem_le_L4 (n : ℕ) (u : Fin q → ℝ) (hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀)
    (hrm : AEStronglyMeasurable (R.r n u R.η₀) (R.ν n)) (hdm : ∀ a, AEStronglyMeasurable (R.dr n a 0 R.η₀) (R.ν n))
    (hMm : ∀ a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (h2 : ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n))
    (h4 : ∀ a, Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n)) :
    (gRem R.E R.D n u * gRem R.E R.D n u).trace ≤
      ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n := by
  have hE0 : R.Ept n 0 R.η₀ := by simpa using hE 0 (by simp)
  have hM : ∀ a x, 0 ≤ R.M n a x := fun a x => (abs_nonneg _).trans ((hE0 x).2.2.1 a)
  set ϱ : X → ℝ := fun x => R.r n u R.η₀ x - ∑ a, u a * R.dr n a 0 R.η₀ x with hϱ
  have hsumM : ∀ x, ∑ a, |u a| * R.M n a x ≤ ‖u‖ * ∑ a, R.M n a x := fun x => by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u a) (hM a x)
  have h0 : ∀ x, 0 ≤ ∑ a, |u a| * R.M n a x := fun x =>
    Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hM a x)
  have hlinm : AEStronglyMeasurable (fun x => ∑ a, u a * R.dr n a 0 R.η₀ x) (R.ν n) :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ => (hdm a).const_mul (u a)
  have hϱm : AEStronglyMeasurable ϱ (R.ν n) := hrm.sub hlinm
  have hint : Integrable (fun x => ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n) :=
    (integrable_finsetSum _ fun a _ => h4 a).const_mul _
  have hpt : ∀ x, ϱ x ^ 2 * chrW (R.φ n) x ≤
      ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, R.M n a x ^ 4 * chrW (R.φ n) x := fun x => by
    have hPi := chrW_nonneg (R.φ n) x
    have h4' := FinRep.sum_pow_four_le (fun a => R.M n a x)
    have hϱ2 : ϱ x ^ 2 ≤ ‖u‖ ^ 4 * (∑ a, R.M n a x) ^ 4 / 4 := by
      have : |ϱ x| ≤ (‖u‖ * ∑ a, R.M n a x) ^ 2 / 2 :=
        (R.lk_bounds_i_symbol n u hE x).trans (by gcongr; exact h0 x; exact hsumM x)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at hsq; nlinarith [hsq]
    calc ϱ x ^ 2 * chrW (R.φ n) x ≤ (‖u‖ ^ 4 * (∑ a, R.M n a x) ^ 4 / 4) * chrW (R.φ n) x :=
          mul_le_mul_of_nonneg_right hϱ2 hPi
      _ ≤ (‖u‖ ^ 4 * ((q : ℝ) ^ 3 * ∑ a, R.M n a x ^ 4) / 4) * chrW (R.φ n) x := by gcongr
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_; ring
  have hϱ2i : Integrable (fun x => ϱ x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    hint.mono' ((hϱm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))]; exact hpt x)
  -- integrability of `|∂ₐr|Π` and `|r|Π`
  have hMi : ∀ a, Integrable (fun x => |R.M n a x| * chrW (R.φ n) x) (R.ν n) := fun a =>
    integrable_abs_mul_chrW_of_sq (R.ortho n) (hMm a) (h2 a)
  have hdi : ∀ a, Integrable (fun x => |R.dr n a 0 R.η₀ x| * chrW (R.φ n) x) (R.ν n) := fun a =>
    (hMi a).mono' ((hdm a).norm.mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (chrW_nonneg _ x))]
        exact mul_le_mul_of_nonneg_right (((hE0 x).2.2.1 a).trans (le_abs_self _)) (chrW_nonneg _ x))
  have hϱi : Integrable (fun x => |ϱ x| * chrW (R.φ n) x) (R.ν n) :=
    integrable_abs_mul_chrW_of_sq (R.ortho n) hϱm hϱ2i
  have hri : Integrable (fun x => |R.r n u R.η₀ x| * chrW (R.φ n) x) (R.ν n) := by
    have hS : Integrable (fun x => |ϱ x| * chrW (R.φ n) x +
        ∑ a ∈ Finset.univ, |u a| * (|R.dr n a 0 R.η₀ x| * chrW (R.φ n) x)) (R.ν n) :=
      hϱi.add (integrable_finsetSum Finset.univ fun a _ => (hdi a).const_mul |u a|)
    refine hS.mono' (hrm.norm.mul (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hPi := chrW_nonneg (R.φ n) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hPi)]
    have e : R.r n u R.η₀ x = ϱ x + ∑ a, u a * R.dr n a 0 R.η₀ x := by simp [hϱ]
    have hl : |∑ a, u a * R.dr n a 0 R.η₀ x| ≤ ∑ a, |u a| * |R.dr n a 0 R.η₀ x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => abs_mul _ _))
    have h1 : |R.r n u R.η₀ x| ≤ |ϱ x| + ∑ a, |u a| * |R.dr n a 0 R.η₀ x| := by
      rw [e]; exact (abs_add_le _ _).trans (by linarith [hl])
    have := mul_le_mul_of_nonneg_right h1 hPi
    rw [add_mul, Finset.sum_mul] at this
    refine this.trans (le_of_eq ?_)
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  have hgR : gRem R.E R.D n u = l2Mat (R.ν n) (R.φ n) ϱ := by
    rw [l2Mat_sub_lincomb_of_int (R.ortho n) hrm hri u (fun a => R.dr n a 0 R.η₀) hdm hdi]; rfl
  rw [hgR]
  refine (trace_sq_l2Mat_le_of_sq (R.ortho n) hϱm hϱ2i).trans ?_
  have e : ∫ x, ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n =
      ‖u‖ ^ 4 * (q : ℝ) ^ 3 / 4 * ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n := by
    rw [integral_const_mul, integral_finsetSum _ fun a _ => h4 a]
  rw [← e]
  exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) hint
    (ae_of_all _ hpt)

/-- **(S1), trace part, unbounded envelopes**: `tr(Dₙₐ²) ≤ ∫Mₐ²Π dν ≤ C` for all large `n`. -/
theorem trace_D_sq_le_C_L4 (hR : R.RegL4) (hF4 : R.HF4)
    (hE0 : R.HE (fun _ => Metric.closedBall 0 0) {R.η₀}) :
    ∃ C, ∀ᶠ n in atTop, ∀ a, (R.D n a * R.D n a).trace ≤ C := by
  obtain ⟨C, hC⟩ := hF4.2.1
  refine ⟨C, ?_⟩
  filter_upwards [hR.2.2.2, hE0, hC] with n hn hE hC a
  have hE' := hE 0 (Metric.mem_closedBall_self le_rfl) R.η₀ rfl
  have hle : ∀ x, R.dr n a 0 R.η₀ x ^ 2 * chrW (R.φ n) x ≤ R.M n a x ^ 2 * chrW (R.φ n) x := fun x => by
    have : R.dr n a 0 R.η₀ x ^ 2 ≤ R.M n a x ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hE' x).2.2.1 a) 2
    exact mul_le_mul_of_nonneg_right this (chrW_nonneg _ x)
  have hi : Integrable (fun x => R.dr n a 0 R.η₀ x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    (hn a).1.mono' (((hR.2.1 n a).pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))]; exact hle x)
  exact (trace_sq_l2Mat_le_of_sq (R.ortho n) (hR.2.1 n a) hi).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) (hn a).1 (ae_of_all _ hle)).trans (hC a))

/-- **(S2), unbounded envelopes**: for all large `n` and `‖u‖ ≤ T`, `tr(Rₙ(u)²) ≤ ρₙ(T)`. -/
theorem S2_L4 (hR : R.RegL4) (T : ℝ) (hE : R.HE (fun _ => Metric.closedBall 0 T) {R.η₀}) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
      (gRem R.E R.D n u * gRem R.E R.D n u).trace ≤ R.rateS2 T n := by
  filter_upwards [hE, hR.2.2.2] with n hE hn u hu
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun t ht => by
    refine hE _ ?_ R.η₀ rfl
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg u]
  refine (R.trace_gRem_le_L4 n u hseg (hR.1 n u) (hR.2.1 n) (hR.2.2.1 n) (fun a => (hn a).1)
    fun a => (hn a).2).trans ?_
  have hs : 0 ≤ ∑ a, ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n :=
    Finset.sum_nonneg fun a _ => integral_nonneg fun x => mul_nonneg (by positivity) (chrW_nonneg _ x)
  rw [rateS2]
  have : ‖u‖ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (norm_nonneg u) hu 4
  have hq : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
  gcongr

/-- **(H2), unbounded envelopes**. -/
theorem H2_L4 (hL : R.LocalM) (hR : R.RegL4) (u : ℕ → Fin q → ℝ) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => (gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := hu
  refine squeeze_zero' (Eventually.of_forall fun n =>
    trace_gRem_mul_self_nonneg R.D_symm R.E_symm n (u n)) ?_ (R.tendsto_rateS2 hL.2.1 T)
  filter_upwards [R.S2_L4 hR T (hL.2.2 T)] with n hn
  exact hn (u n) (hT n)

/-- **(H1), unbounded envelopes**. -/
theorem H1_L4 (hL : R.LocalM) (hR : R.RegL4) (u : ℕ → Fin q → ℝ) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => ‖R.E n (u n)‖) atTop (𝓝 0) := by
  have h2 := R.H2_L4 hL hR u hu
  obtain ⟨T, hT⟩ := hu
  have hD : Tendsto (fun n => ∑ a, ‖R.D n a‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun a _ => R.tendsto_norm_D hL.1 a
  have hb : Tendsto (fun n => T * ∑ a, ‖R.D n a‖ + √(gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace)
      atTop (𝓝 0) := by
    simpa using (hD.const_mul T).add h2.sqrt
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  refine (AsymptoticStats.norm_le_gLin_add_sqrt_trace_gRem R.D_symm R.E_symm n (u n)).trans
    (add_le_add_left ?_ _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ((norm_le_pi_norm (u n) a).trans (hT n))
    (norm_nonneg _)

/-- **`conditions_a_of_hyps` with unbounded envelopes**: `LocalM` and `RegL4` give (H1), (H2), (H3), `‖Dₐ‖ → 0`. -/
theorem conditions_a_of_hyps_L4 (hL : R.LocalM) (hR : R.RegL4) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖R.E n (u n)‖) atTop (𝓝 0)) ∧
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem R.E R.D n (u n) * gRem R.E R.D n (u n)).trace) atTop (𝓝 0)) ∧
    (∃ C, ∀ n a, (R.D n a * R.D n a).trace ≤ C) ∧
    (∀ a, Tendsto (fun n => ‖R.D n a‖) atTop (𝓝 0)) :=
  ⟨R.H1_L4 hL hR, R.H2_L4 hL hR,
    FinRep.exists_forall_le_of_eventually _ (R.trace_D_sq_le_C_L4 hR hL.2.1 (hL.2.2 0)), R.tendsto_norm_D hL.1⟩

end L2Rep

/-- **`RepMatConcl` with unbounded envelopes** (`L2Rep.repMatConcl` with `RegL4` for `Reg`). -/
theorem L2Rep.repMatConcl_L4 {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X) {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ}
    {H : Set N} (hL : R.LocalM) (hR : R.RegL4) (hC : ∀ η ∈ H, R.HypCM w C₀ d η) :
    RepMatConcl R.E R.D R.Eeta R.Beta H := by
  obtain ⟨h1, h2, h3, h4⟩ := R.conditions_a_of_hyps_L4 hL hR
  refine ⟨R.E_symm, R.D_symm, R.Eeta_symm, R.Beta_symm, h1, h2, h3, h4, fun η hη => ?_, fun η hη => ?_,
    fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩
  · exact (R.conditions_c_of_hyps (hC η hη)).1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.2.2

end MLEJets.Bridge
