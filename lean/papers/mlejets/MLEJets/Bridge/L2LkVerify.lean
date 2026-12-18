import MLEJets.Bridge.L2Rep

/-!
# `thm:lk-verify` (Verification), bounded case, `L²(C_h)` form (FinRep fix, step 1)

The hypotheses of `sec:lk-hyp` for the paper's representation `V ⊂ L²(νₙ)` (`L2Rep`): sums `∑ⱼ g_j μ_j` become
integrals `∫ g·Π dν` against the Christoffel weight `Π(x,x) = chrW (φ n) x`, filters `ρ ≤ A` become set integrals,
the reference weight `lam` is `ν` itself. Mirrors `FinRep.lk_verify_bounded` (`MLEJets.Bridge.LkVerify`):

* `L2Rep.SpecOn`, `HF2`, `HF3`, `HF4`, `HF5`, `Ept`, `HE`, `LocalM`: the `L²` forms;
* `L2Rep.hF3`: (F3) holds for every bounded symbol, with no hypothesis (Bessel, `trace_l2Mat`);
* `L2Rep.specOn_of_range` (F1), `hF2_of_bounds` (F2), `hF4_of_bounds` (F4, envelope part), `hF5_of_chrW` (F5 from
  `Π ≤ C₀` and `ν{ρ ≤ A} ≤ C_vA^d`), `hE_of_bounds` (E);
* `L2Rep.lk_verify_bounded`: the conjunction. With `Π ≤ C₀` from `P3FoldModelAB.l2Rep_chrW_bounded`, (V1) is
  discharged for Part 3.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-! ### The hypotheses of `sec:lk-hyp`, `L²` form -/

/-- (F1), spectral part: the spectrum of `I + Eₙ(u,η)` lies in `[c₁,C₁]` on `𝒰ₙ × H`. -/
def SpecOn (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (c₁ C₁ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ i,
    c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ≤ C₁

/-- (F2) *Restricted norms*: `sup{‖Π∂_{u_a}R_{u,η}Π‖ : ‖u‖ ≤ T, η ∈ H} → 0`. -/
def HF2 (H : Set N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ a,
    ‖l2Mat (R.ν n) (R.φ n) (R.dr n a u η)‖ ≤ ε

/-- (F3) *Bessel bounds*: `‖ΠGΠ‖²_HS ≤ ∫g²Π dν` and `tr(ΠGΠ) = ∫gΠ dν` for every bounded symbol `g`. -/
def HF3 : Prop :=
  ∀ n (g : X → ℝ) (B : ℝ), BddSymb (R.ν n) g B →
    ∑ i, ∑ l, l2Mat (R.ν n) (R.φ n) g i l ^ 2 ≤ ∫ x, g x ^ 2 * chrW (R.φ n) x ∂R.ν n ∧
      (l2Mat (R.ν n) (R.φ n) g).trace = ∫ x, g x * chrW (R.φ n) x ∂R.ν n

/-- (F4), envelope part: `M_a ≥ 0`, `∫M_a²Π dν ≤ C`, `∫M_a⁴Π dν → 0`, `sup_{ρ≤A} M_a → 0`. -/
def HF4 : Prop :=
  (∀ n a x, 0 ≤ R.M n a x) ∧ (∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C) ∧
  (∀ a, Tendsto (fun n => ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0)) ∧
  (∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, R.ρ n x ≤ A → R.M n a x ≤ ε)

/-- (F5) *Low frequencies*, reference measure `ν`: for `A ≥ 1`, `∫_{ρ≤A}|g|Π dν ≤ C₀A^dB` when `|g| ≤ B` on
`{ρ ≤ A}`, and `∫_{ρ>A}g²Π dν ≤ C₀∫_{ρ>A}g² dν`. -/
def HF5 (C₀ : ℝ) (d : ℕ) : Prop :=
  0 ≤ C₀ ∧ ∀ᶠ n in atTop, ∀ A : ℝ, 1 ≤ A →
    (∀ (g : X → ℝ) (B : ℝ), 0 ≤ B → (∀ x, R.ρ n x ≤ A → |g x| ≤ B) →
      ∫ x in {x | R.ρ n x ≤ A}, |g x| * chrW (R.φ n) x ∂R.ν n ≤ C₀ * A ^ d * B) ∧
    (∀ g : X → ℝ, Integrable (fun x => g x ^ 2) ((R.ν n).restrict {x | A < R.ρ n x}) →
      ∫ x in {x | A < R.ρ n x}, g x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C₀ * ∫ x in {x | A < R.ρ n x}, g x ^ 2 ∂R.ν n)

/-- (E) *Envelopes* at `(n,u,η)`, pointwise in `x` (as `FinRep.Ept`). -/
def Ept (n : ℕ) (u : Fin q → ℝ) (η : N) : Prop :=
  ∀ x, HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧
    (∀ a, HasFDerivAt (fun v => R.Dr n v η x (Pi.single a 1)) (R.D2r n a u η x) u) ∧
    (∀ a, |R.Dr n u η x (Pi.single a 1)| ≤ R.M n a x) ∧
    (∀ a b, |R.D2r n a u η x (Pi.single b 1)| ≤ R.M n a x * R.M n b x)

/-- (E) on `𝒰ₙ × H` (all large `n`). -/
def HE (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop := ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, R.Ept n u η

/-- The local hypotheses, `L²` form ((F3) holds unconditionally, `hF3`). -/
def LocalM : Prop :=
  R.HF2 {R.η₀} ∧ R.HF4 ∧ ∀ T : ℝ, R.HE (fun _ => Metric.closedBall 0 T) {R.η₀}

/-! ### `thm:lk-verify`, bounded case -/

/-- **(F3)** holds for every `L²` representation (Bessel's inequality and the trace formula). -/
theorem hF3 : R.HF3 := fun n _ _ hg => ⟨sum_sq_l2Mat_le (R.ortho n) hg, trace_l2Mat (R.ortho n) hg⟩

/-- **(F1)**: `1 + r ∈ [c,C]` on `𝒰ₙ × H` gives `SpecOn` and `‖Eₙ(u,η)‖ ≤ max{C-1,1-c}`. -/
theorem specOn_of_range {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c C : ℝ} (hcC : c ≤ C)
    (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (h : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, c ≤ 1 + R.r n u η x ∧ 1 + R.r n u η x ≤ C) :
    R.SpecOn 𝒰 H c C ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ‖R.Eη n u η‖ ≤ max (C - 1) (1 - c) := by
  have hb : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, BddSymb (R.ν n) (R.r n u η) (max (C - 1) (1 - c)) :=
    h.mono fun n hn u hu η hη => ⟨hrm n u η, ae_of_all _ fun x => by
      have := hn u hu η hη x
      rw [abs_le]; constructor
      · linarith [le_max_right (C - 1) (1 - c)]
      · linarith [le_max_left (C - 1) (1 - c)]⟩
  have hB : 0 ≤ max (C - 1) (1 - c) := by
    rcases le_total 0 (C - 1) with h0 | h0
    · exact le_max_of_le_left h0
    · exact le_max_of_le_right (by linarith)
  refine ⟨?_, ?_⟩
  · filter_upwards [h, hb] with n hn hbn u hu η hη i
    exact R.eigen_of_range (hbn u hu η hη) (ae_of_all _ (hn u hu η hη)) i
  · filter_upwards [hb] with n hbn u hu η hη
    exact R.norm_Eη_le hB (hbn u hu η hη)

/-- **(F2)**: balls in `𝒰ₙ`, `|∂_{u_a}r| ≤ C_bΔ_aa m_a` on `𝒰ₙ × H`, `Δ_aa sup m_a → 0`. -/
theorem hF2_of_bounds {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (hball : ∀ T : ℝ, ∀ᶠ n in atTop,
      Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hdm : ∀ n a u η, AEStronglyMeasurable (R.dr n a u η) (R.ν n))
    {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ a x, |R.dr n a u η x| ≤ Cb * (Δ n a * mₑ n a x))
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, Δ n a * mₑ n a x ≤ ε) : R.HF2 H := by
  intro T ε hε
  have hsup' : ∀ᶠ n in atTop, ∀ a x, Δ n a * mₑ n a x ≤ ε / (Cb + 1) := by
    rw [eventually_all]; intro a; exact hsup a _ (by positivity)
  filter_upwards [hball T, hd, hsup'] with n hb hn hs u hu η hη a
  refine norm_l2Mat_le (R.ortho n) ⟨hdm n a u η, ae_of_all _ fun x => ?_⟩ hε.le
  refine (hn u (hb (by simpa using hu)) η hη a x).trans ?_
  calc Cb * (Δ n a * mₑ n a x) ≤ Cb * (ε / (Cb + 1)) := mul_le_mul_of_nonneg_left (hs a x) hCb
    _ ≤ (Cb + 1) * (ε / (Cb + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp

/-- **(F4), envelope part**: `M_a = C_*Δ_aa m_a`, `Δ_aa²∫m_a²Π dν ≤ C` (integrable), `Δ_aa sup m_a → 0`. -/
theorem hF4_of_bounds {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hM : ∀ n a x, R.M n a x = Cs * (Δ n a * mₑ n a x)) (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (hint : ∀ n a, Integrable (fun x => (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x) (R.ν n))
    (hL2 : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C)
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, Δ n a * mₑ n a x ≤ ε) : R.HF4 := by
  obtain ⟨C, hC⟩ := hL2
  refine ⟨fun n a x => by rw [hM]; exact mul_nonneg hCs (hΔm n a x), ⟨Cs ^ 2 * C, ?_⟩, fun a => ?_,
    fun a A ε hε => ?_⟩
  · filter_upwards [hC] with n hn a
    calc ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n
        = Cs ^ 2 * ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n := by
          rw [← integral_const_mul]; congr 1; funext x; rw [hM]; ring
      _ ≤ Cs ^ 2 * C := mul_le_mul_of_nonneg_left (hn a) (sq_nonneg _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hC0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ C := by
      filter_upwards [hC] with n hn
      exact (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)).trans (hn a)
    obtain ⟨n₀, hn₀⟩ := (hC0.and hC).exists
    have hCpos : 0 ≤ C := hn₀.1
    set δ := Real.sqrt (ε / (2 * (Cs ^ 4 * C + 1)))
    have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
    have hδ2 : δ ^ 2 = ε / (2 * (Cs ^ 4 * C + 1)) := Real.sq_sqrt (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hsup a δ hδ).and hC)
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨hs, hCn⟩ := hN₀ n hn
    have h0 : 0 ≤ ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n :=
      integral_nonneg fun x => mul_nonneg (by rw [hM]; exact pow_nonneg (mul_nonneg hCs (hΔm n a x)) 4)
        (chrW_nonneg _ x)
    have hle : ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n ≤ Cs ^ 4 * δ ^ 2 * C := by
      calc ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n
          ≤ ∫ x, Cs ^ 4 * δ ^ 2 * ((Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x) ∂R.ν n := by
            refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ((hint n a).const_mul _)
              (ae_of_all _ fun x => ?_)
            · exact mul_nonneg (by rw [hM]; exact pow_nonneg (mul_nonneg hCs (hΔm n a x)) 4) (chrW_nonneg _ x)
            · show R.M n a x ^ 4 * chrW (R.φ n) x ≤ Cs ^ 4 * δ ^ 2 * ((Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x)
              rw [hM]
              have h1 : (Δ n a * mₑ n a x) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (hΔm n a x) (hs x) 2
              have h2 : 0 ≤ (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x := mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)
              calc (Cs * (Δ n a * mₑ n a x)) ^ 4 * chrW (R.φ n) x
                  = Cs ^ 4 * (Δ n a * mₑ n a x) ^ 2 * ((Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x) := by ring
                _ ≤ Cs ^ 4 * δ ^ 2 * ((Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x) := by
                    apply mul_le_mul_of_nonneg_right _ h2
                    exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Cs ^ 4 * δ ^ 2 * ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n := integral_const_mul _ _
        _ ≤ Cs ^ 4 * δ ^ 2 * C := mul_le_mul_of_nonneg_left (hCn a) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    calc ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n ≤ Cs ^ 4 * δ ^ 2 * C := hle
      _ = ε * (Cs ^ 4 * C) / (2 * (Cs ^ 4 * C + 1)) := by rw [hδ2]; ring
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [mul_nonneg hε.le (show 0 ≤ Cs ^ 4 * C by positivity)]
  · filter_upwards [hsup a (ε / (Cs + 1)) (by positivity)] with n hn x _
    rw [hM]
    calc Cs * (Δ n a * mₑ n a x) ≤ Cs * (ε / (Cs + 1)) := mul_le_mul_of_nonneg_left (hn x) hCs
      _ ≤ (Cs + 1) * (ε / (Cs + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp

/-- **(E)**: `C²` in `u` with `|∂_{u_a}r| ≤ C_bΔ_aa m_a`, `|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_aaΔ_bb m_a m_b` on `𝒰ₙ × H`
give (E) with `M_a = C_*Δ_aa m_a`, `C_* ≥ max{C_b,1}`. -/
theorem hE_of_bounds {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {Δ : ℕ → Fin q → ℝ}
    {mₑ : ℕ → Fin q → X → ℝ} {Cb Cs : ℝ} (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a x, R.M n a x = Cs * (Δ n a * mₑ n a x)) (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (h : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x,
      HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η x (Pi.single a 1)) (R.D2r n a u η x) u) ∧
      (∀ a, |R.Dr n u η x (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a x)) ∧
      (∀ a b, |R.D2r n a u η x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x)))) :
    R.HE 𝒰 H := by
  have hCb : Cb ≤ Cs := (le_max_left _ _).trans hCs
  have h1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  filter_upwards [h] with n hn u hu η hη x
  obtain ⟨hd1, hd2, hb1, hb2⟩ := hn u hu η hη x
  refine ⟨hd1, hd2, fun a => ?_, fun a b => ?_⟩
  · rw [hM]; exact (hb1 a).trans (mul_le_mul_of_nonneg_right hCb (hΔm n a x))
  · rw [hM, hM]
    have hp := mul_nonneg (hΔm n a x) (hΔm n b x)
    calc |R.D2r n a u η x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x)) := hb2 a b
      _ ≤ (Cs * Cs) * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hp
      _ = Cs * (Δ n a * mₑ n a x) * (Cs * (Δ n b * mₑ n b x)) := by ring

/-- **(F5)** ((V1) in the `L²` form): `Π ≤ C₀` (the Christoffel bound, `P3FoldModelAB.l2Rep_chrW_bounded`) and
`ν{ρ ≤ A} ≤ C_vA^d` for `A ≥ 1` give (F5) with constant `C₀ max{C_v,1}`. -/
theorem hF5_of_chrW {C₀ Cv : ℝ} (hC₀ : 0 ≤ C₀) (d : ℕ) (hρ : ∀ n, Measurable (R.ρ n))
    (hchr : ∀ᶠ n in atTop, ∀ x, chrW (R.φ n) x ≤ C₀)
    (hvol : ∀ᶠ n in atTop, ∀ A : ℝ, 1 ≤ A → R.ν n {x | R.ρ n x ≤ A} ≤ ENNReal.ofReal (Cv * A ^ d)) :
    R.HF5 (C₀ * max Cv 1) d := by
  refine ⟨mul_nonneg hC₀ (le_max_of_le_right zero_le_one), ?_⟩
  filter_upwards [hchr, hvol] with n hc hv A hA
  have hA0 : 0 ≤ A ^ d := pow_nonneg (zero_le_one.trans hA) d
  have hb : 0 ≤ max Cv 1 * A ^ d := mul_nonneg (le_max_of_le_right zero_le_one) hA0
  set S := {x | R.ρ n x ≤ A}
  have hS : MeasurableSet S := measurableSet_le (hρ n) measurable_const
  have hvS : R.ν n S ≤ ENNReal.ofReal (max Cv 1 * A ^ d) :=
    (hv A hA).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hA0))
  have hfin : R.ν n S < ⊤ := hvS.trans_lt ENNReal.ofReal_lt_top
  refine ⟨fun g B hB hgB => ?_, fun g hg => ?_⟩
  · have hint : Integrable (fun _ : X => B * C₀) ((R.ν n).restrict S) := by
      have : IsFiniteMeasure ((R.ν n).restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact integrable_const _
    calc ∫ x in S, |g x| * chrW (R.φ n) x ∂R.ν n ≤ ∫ x in S, B * C₀ ∂R.ν n := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (chrW_nonneg _ x))
            hint ((ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_))
          exact mul_le_mul (hgB x hx) (hc x) (chrW_nonneg _ x) hB
      _ = (R.ν n S).toReal * (B * C₀) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (max Cv 1 * A ^ d) * (B * C₀) :=
          mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hb hvS) (mul_nonneg hB hC₀)
      _ = C₀ * max Cv 1 * A ^ d * B := by ring
  · calc ∫ x in {x | A < R.ρ n x}, g x ^ 2 * chrW (R.φ n) x ∂R.ν n
        ≤ ∫ x in {x | A < R.ρ n x}, C₀ * g x ^ 2 ∂R.ν n :=
          integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))
            (hg.const_mul C₀) (ae_of_all _ fun x => by
              show g x ^ 2 * chrW (R.φ n) x ≤ C₀ * g x ^ 2
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _))
      _ = C₀ * ∫ x in {x | A < R.ρ n x}, g x ^ 2 ∂R.ν n := integral_const_mul _ _
      _ ≤ C₀ * max Cv 1 * ∫ x in {x | A < R.ρ n x}, g x ^ 2 ∂R.ν n := by
          have h0 : 0 ≤ ∫ x in {x | A < R.ρ n x}, g x ^ 2 ∂R.ν n := integral_nonneg fun x => sq_nonneg _
          nlinarith [le_max_right Cv 1, mul_le_mul_of_nonneg_left (le_max_right Cv 1) (mul_nonneg hC₀ h0)]

/-- **`thm:lk-verify`, bounded case, `L²` form** (mirror of `FinRep.lk_verify_bounded`). Hypotheses: (P) balls in
`𝒰ₙ`; (V1) `Π ≤ C₀`, `ν{ρ ≤ A} ≤ C_vA^d`; (V2) bounded case: `1 + r ∈ [c,C]`, `C²` in `u` with
`|∂_{u_a}r| ≤ C_bΔ_aa m_a`, `|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_aaΔ_bb m_a m_b` on `𝒰ₙ × H` (symbols measurable);
(V3) `Δ_aa²∫m_a²Π dν ≤ C`, `Δ_aa sup m_a → 0`. Conclusion with `M_a = C_*Δ_aa m_a`: (F1), (F2) on `H`, (F3),
(F4) (envelope part), (F5), (E) on `𝒰ₙ × H`. -/
theorem lk_verify_bounded {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    {C₀ Cv : ℝ} (hC₀ : 0 ≤ C₀) (d : ℕ) (hρ : ∀ n, Measurable (R.ρ n))
    (hchr : ∀ᶠ n in atTop, ∀ x, chrW (R.φ n) x ≤ C₀)
    (hvol : ∀ᶠ n in atTop, ∀ A : ℝ, 1 ≤ A → R.ν n {x | R.ρ n x ≤ A} ≤ ENNReal.ofReal (Cv * A ^ d))
    {c C : ℝ} (hcC : c ≤ C) (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hdm : ∀ n a u η, AEStronglyMeasurable (R.dr n a u η) (R.ν n))
    (hrange : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, c ≤ 1 + R.r n u η x ∧ 1 + R.r n u η x ≤ C)
    {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cb Cs : ℝ} (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a x, R.M n a x = Cs * (Δ n a * mₑ n a x)) (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (hV2 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x,
      HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η x (Pi.single a 1)) (R.D2r n a u η x) u) ∧
      (∀ a, |R.Dr n u η x (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a x)) ∧
      (∀ a b, |R.D2r n a u η x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x))))
    (hint : ∀ n a, Integrable (fun x => (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x) (R.ν n))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C')
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, Δ n a * mₑ n a x ≤ ε) :
    (R.SpecOn 𝒰 H c C ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ‖R.Eη n u η‖ ≤ max (C - 1) (1 - c)) ∧
    R.HF2 H ∧ R.HF3 ∧ R.HF4 ∧ R.HF5 (C₀ * max Cv 1) d ∧ R.HE 𝒰 H := by
  have hd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ a x, |R.dr n a u η x| ≤ Cb * (Δ n a * mₑ n a x) :=
    hV2.mono fun n hn u hu η hη a x => (hn u hu η hη x).2.2.1 a
  exact ⟨R.specOn_of_range hcC hrm hrange, R.hF2_of_bounds hball hdm hCb hd hsup, R.hF3,
    R.hF4_of_bounds (zero_le_one.trans ((le_max_right _ _).trans hCs)) hM hΔm hint hL2 hsup,
    R.hF5_of_chrW hC₀ d hρ hchr hvol, R.hE_of_bounds hCs hM hΔm hV2⟩

end L2Rep

end MLEJets.Bridge
