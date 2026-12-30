import MLEJets.Bridge.VerCalc_56b
import MLEJets.Bridge.VerMeas_56b

/-!
# (F1)-(F5), (E), (N) from the log-score form of (V1)-(V3), at every base point

Definitions of the hypotheses of `sec:lk-hyp` without noise, for a base density `f₀`, designs `t n : Fin n → ℝ^d`, a symbol
`r n u η ω` and normalised envelopes `M n a ω`:
`F1_56b`, `F2_56b`, `F3_56b`, `F4_56b` (without the eigenvalue condition), `F5_56b`, `E_56b`, `N_56b`.

**`verify_core_56b`**: for `Λ n u η = log(f_{ϑ₀+Δu,η}/f₀)`, in the bounded case (`κ = 0`) or the truncated case
(`|Λ| ≤ K + κ_n log(1+|ω|)`, `κ_n log n ≤ C`, `ϰ ≤ n^{C₁}`), all of them hold at every base point `(ϑ₀,b)`, `b ∈ H_∘`, with
the same constants and `M_a = C_*Δ_{aa}m_a(1+|ω|)^{κ_n}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open scoped ENNReal ComplexConjugate

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- (F1) on `𝒰ₙ × H`: the spectrum of `I + E_{u,η}` on `V` lies in `[c, C]` and `σ(R_{u,η}) ≤ C`. -/
def F1_56b (f₀ : E → ℝ) (t : ∀ n : ℕ, Fin n → E) (r : ℕ → (Fin q → ℝ) → N → E → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ))
    (H : Set N) (c C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, SpecIn_56b f₀ (t n) (r n u η) c C ∧
    sigmaG_55e f₀ 0 (t n) (r n u η) 0 ≤ ENNReal.ofReal C

/-- (F2): `sup{σ(∂_{u_a}R_{u,η}) : |u| ≤ T, η ∈ H} → 0` for every `T`. -/
def F2_56b (f₀ : E → ℝ) (t : ∀ n : ℕ, Fin n → E) (r : ℕ → (Fin q → ℝ) → N → E → ℝ) (H : Set N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ η ∈ H, ∀ a,
    sigmaG_55e f₀ 0 (t n) (fun ω => du_56b (fun v e => r n v e ω) a u η) 0 ≤ ENNReal.ofReal ε

/-- (F3) with `μ = μ_T`: `‖GΠ‖²_HS ≤ ∫g²dμ` and `tr(Π|G|Π) ≤ ∫|g|dμ` for every symbol `g`, computed in any orthonormal basis
`φ_i = ∑_k A_{ik}e^{i⟨t_k,·⟩}` of `V`. -/
def F3_56b (f₀ : E → ℝ) (t : ∀ n : ℕ, Fin n → E) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℂ),
    (∀ i k, ∫ ω, conj (trig (t n) (A i) ω) * trig (t n) (A k) ω * (f₀ ω : ℂ) = if i = k then 1 else 0) →
    ∀ g : E → ℝ, Measurable g →
      ∑ i, ∫⁻ ω, ENNReal.ofReal (g ω ^ 2 * ‖trig (t n) (A i) ω‖ ^ 2 * f₀ ω) ≤
        ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ 0 (t n)) ∧
      ∑ i, ∫⁻ ω, ENNReal.ofReal (|g ω| * ‖trig (t n) (A i) ω‖ ^ 2 * f₀ ω) ≤
        ∫⁻ ω, ENNReal.ofReal |g ω| ∂(muT_55e f₀ 0 (t n))

/-- (F4) without the eigenvalue condition: `M_a ≥ 0`, `∫M_a²dμ ≤ C`, `∫M_a⁴dμ → 0`, `sup_{|ω|≤A}M_a → 0` for every `A`. -/
def F4_56b (f₀ : E → ℝ) (t : ∀ n : ℕ, Fin n → E) (M : ℕ → Fin q → E → ℝ) (C : ℝ) : Prop :=
  (∀ᶠ n in atTop, ∀ a ω, 0 ≤ M n a ω) ∧
  (∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal (M n a ω ^ 2) ∂(muT_55e f₀ 0 (t n)) ≤ ENNReal.ofReal C) ∧
  (∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (M n a ω ^ 4) ∂(muT_55e f₀ 0 (t n))) atTop (𝓝 0)) ∧
  ∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ ω, ‖ω‖ ≤ A → M n a ω ≤ ε

/-- (F5): `∫_{|ω|≤A}|g|dμ ≤ CA^d sup_{|ω|≤A}|g|`, `∫_{|ω|>A}g²dμ ≤ C∫_{|ω|>A}g²dω` for `A ≥ 1`. -/
def F5_56b (f₀ : E → ℝ) (t : ∀ n : ℕ, Fin n → E) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : ℝ), 1 ≤ A → ∀ g : E → ℝ, Measurable g →
    (∀ B : ℝ, (∀ ω, ‖ω‖ ≤ A → |g ω| ≤ B) →
      ∫⁻ ω in closedBall 0 A, ENNReal.ofReal |g ω| ∂(muT_55e f₀ 0 (t n)) ≤ ENNReal.ofReal (C * A ^ d * B)) ∧
    ∫⁻ ω in (closedBall 0 A)ᶜ, ENNReal.ofReal (g ω ^ 2) ∂(muT_55e f₀ 0 (t n)) ≤
      ENNReal.ofReal C * ∫⁻ ω in (closedBall 0 A)ᶜ, ENNReal.ofReal (g ω ^ 2)

/-- (E) on `𝒰ₙ × H` (for all large `n`): `r` is `C²` in `(u,η) ∈ 𝒰ₙ × H'`, `|∂_{u_a}r| ≤ M_a`, `|∂_{u_a}∂_{u_b}r| ≤ M_aM_b`. -/
def E_56b (r : ℕ → (Fin q → ℝ) → N → E → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H H' : Set N) (M : ℕ → Fin q → E → ℝ) : Prop :=
  ∀ᶠ n in atTop, (∀ ω, ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => r n p.1 p.2 ω) (𝒰 n ×ˢ H')) ∧
    ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω, (∀ a, |du_56b (fun v e => r n v e ω) a u η| ≤ M n a ω) ∧
      ∀ a b, |duu_56b (fun v e => r n v e ω) a b u η| ≤ M n a ω * M n b ω

/-- (N) on `𝒰ₙ × H` (for all large `n`), `w' = w_γ = (1+|ω|)^{-γ}`: `|∂_ηr| ≤ Cw'`, `|∂_{u_a}∂_ηr| ≤ M_aw'`, `|∂_η²r| ≤ Cw'`. -/
def N_56b (r : ℕ → (Fin q → ℝ) → N → E → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (M : ℕ → Fin q → E → ℝ)
    (γ C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω, ‖dn_56b (fun v e => r n v e ω) u η‖ ≤ C * (1 + ‖ω‖) ^ (-γ) ∧
    (∀ a, ‖dun_56b (fun v e => r n v e ω) a u η‖ ≤ M n a ω * (1 + ‖ω‖) ^ (-γ)) ∧
    ‖dnn_56b (fun v e => r n v e ω) u η‖ ≤ C * (1 + ‖ω‖) ^ (-γ)

/-- The envelope constant `C_*` needed by `verify_core_56b`. -/
def csOf_56b (K C : ℝ) : ℝ := max 1 (Real.exp (2 * K) * (C + C ^ 2))

/-- **The log-score form of (V2)** on `𝒰ₙ × H_∘`, at stage `n`. -/
def LogV2_56b (Λ : (Fin q → ℝ) → N → E → ℝ) (𝒰 : Set (Fin q → ℝ)) (Hc : Set N) (Δ : Fin q → ℝ) (m : Fin q → E → ℝ)
    (K κ C γ' : ℝ) : Prop :=
  ∀ u ∈ 𝒰, ∀ η ∈ Hc, ∀ ω, |Λ u η ω| ≤ K + κ * Real.log (1 + ‖ω‖) ∧
    (∀ a, |du_56b (fun v e => Λ v e ω) a u η| ≤ C * (Δ a * m a ω)) ∧
    (∀ a b, |duu_56b (fun v e => Λ v e ω) a b u η| ≤ C * ((Δ a * m a ω) * (Δ b * m b ω))) ∧
    ‖dn_56b (fun v e => Λ v e ω) u η‖ ≤ C * (1 + ‖ω‖) ^ (-γ') ∧
    ‖dnn_56b (fun v e => Λ v e ω) u η‖ ≤ C * (1 + ‖ω‖) ^ (-γ') ∧
    ∀ a, ‖dun_56b (fun v e => Λ v e ω) a u η‖ ≤ C * ((Δ a * m a ω) * (1 + ‖ω‖) ^ (-γ'))

/-- The pointwise bounds of `r^b = exp(Λ - λ₀(b)) - 1` and its derivatives. -/
theorem pointwise_56b {Λ : (Fin q → ℝ) → N → E → ℝ} {𝒰 : Set (Fin q → ℝ)} (h𝒰 : IsOpen 𝒰) {H' Hc : Set N}
    (hH' : IsOpen H') (hHc : Hc ⊆ H') (hC2 : ∀ ω, ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => Λ p.1 p.2 ω) (𝒰 ×ˢ H'))
    {Δ : Fin q → ℝ} {m : Fin q → E → ℝ} (hΔ : ∀ a, 0 ≤ Δ a) (hm : ∀ a ω, 0 ≤ m a ω) {K κ C γ' γ'' : ℝ} (hK : 0 ≤ K)
    (hκ : 0 ≤ κ) (hC : 1 ≤ C) (hγ' : 0 ≤ γ') (hκγ : κ ≤ γ' - γ'') (hV : LogV2_56b Λ 𝒰 Hc Δ m K κ C γ') {l0 : E → ℝ}
    (hl0 : ∀ ω, |l0 ω| ≤ K) {Cs : ℝ} (hCs : csOf_56b K C ≤ Cs) :
    let r : (Fin q → ℝ) → N → E → ℝ := fun u η ω => Real.exp (Λ u η ω - l0 ω) - 1
    let M : Fin q → E → ℝ := fun a ω => Cs * (Δ a * m a ω * (1 + ‖ω‖) ^ κ)
    (∀ ω, ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => r p.1 p.2 ω) (𝒰 ×ˢ H')) ∧
    ∀ u ∈ 𝒰, ∀ η ∈ Hc, ∀ ω,
      (Real.exp (2 * K))⁻¹ * ((1 + ‖ω‖) ^ κ)⁻¹ ≤ 1 + r u η ω ∧ 1 + r u η ω ≤ Real.exp (2 * K) * (1 + ‖ω‖) ^ κ ∧
      (∀ a, |du_56b (fun v e => r v e ω) a u η| ≤ M a ω) ∧
      (∀ a b, |duu_56b (fun v e => r v e ω) a b u η| ≤ M a ω * M b ω) ∧
      ‖dn_56b (fun v e => r v e ω) u η‖ ≤ Cs * (1 + ‖ω‖) ^ (-γ'') ∧
      (∀ a, ‖dun_56b (fun v e => r v e ω) a u η‖ ≤ M a ω * (1 + ‖ω‖) ^ (-γ'')) ∧
      ‖dnn_56b (fun v e => r v e ω) u η‖ ≤ Cs * (1 + ‖ω‖) ^ (-γ'') := by
  intro r M
  refine ⟨fun ω => ?_, fun u hu η hη ω => ?_⟩
  · exact (((hC2 ω).sub contDiffOn_const).exp).sub contDiffOn_const
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hV u hu η hη ω
  obtain ⟨-, e1, e2, e3, e4, e5⟩ := exp_calc_56b (F := fun v e => Λ v e ω) h𝒰 hH' (hC2 ω) (l0 ω) hu (hHc hη)
  set W : ℝ := 1 + ‖ω‖
  have hW : 1 ≤ W := by simp only [W]; linarith [norm_nonneg ω]
  have hW0 : 0 < W := by linarith
  set e := W ^ κ
  have he : 1 ≤ e := Real.one_le_rpow hW hκ
  have he0 : 0 < e := by linarith
  set G := Real.exp (2 * K)
  have hG : 1 ≤ G := Real.one_le_exp (by linarith)
  have hG0 : 0 < G := by linarith
  set Ex := Real.exp (Λ u η ω - l0 ω) with hEx
  have hEx0 : 0 < Ex := Real.exp_pos _
  have hlog : |Λ u η ω - l0 ω| ≤ 2 * K + κ * Real.log W := by
    calc _ ≤ |Λ u η ω| + |l0 ω| := abs_sub _ _
      _ ≤ _ := by linarith [hl0 ω]
  have hGe : Real.exp (2 * K + κ * Real.log W) = G * e := by
    rw [Real.exp_add]; congr 1
    simp only [e]; rw [Real.rpow_def_of_pos hW0, mul_comm]
  have hup : Ex ≤ G * e := by rw [← hGe]; exact Real.exp_le_exp.2 (abs_le.1 hlog).2
  have hlo : G⁻¹ * e⁻¹ ≤ Ex := by
    rw [← mul_inv, ← hGe, ← Real.exp_neg]; exact Real.exp_le_exp.2 (abs_le.1 hlog).1
  have hrE : 1 + r u η ω = Ex := by simp only [r]; ring
  have hC0 : 0 ≤ C := by linarith
  have hGC : G * (C + C ^ 2) ≤ Cs := (le_max_right _ _).trans hCs
  have hGC1 : G * C ≤ Cs := le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hG0.le) hGC
  have hCs1 : 1 ≤ Cs := (le_max_left _ _).trans hCs
  have hw' : 0 < W ^ (-γ') := Real.rpow_pos_of_pos hW0 _
  have hw'1 : W ^ (-γ') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hW (by linarith)
  have hw'' : 0 < W ^ (-γ'') := Real.rpow_pos_of_pos hW0 _
  have hew : e * W ^ (-γ') ≤ W ^ (-γ'') := by
    simp only [e]; rw [← Real.rpow_add hW0]; exact Real.rpow_le_rpow_of_exponent_le hW (by linarith)
  have hw : W ^ (-γ') ≤ W ^ (-γ'') := le_trans (le_mul_of_one_le_left hw'.le he) hew
  have hx : ∀ a, 0 ≤ Δ a * m a ω := fun a => mul_nonneg (hΔ a) (hm a ω)
  have hM : ∀ a, M a ω = Cs * (Δ a * m a ω * e) := fun a => rfl
  refine ⟨by rw [hrE]; exact hlo, by rw [hrE]; exact hup, fun a => ?_, fun a b => ?_, ?_, fun a => ?_, ?_⟩
  · rw [show du_56b (fun v e => r v e ω) a u η = _ from e1 a, abs_mul, abs_of_pos hEx0, hM]
    calc Ex * |_| ≤ (G * e) * (C * (Δ a * m a ω)) := mul_le_mul hup (h2 a) (abs_nonneg _) (by positivity)
      _ = (G * C) * (Δ a * m a ω * e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGC1 (mul_nonneg (hx a) he0.le)
  · rw [show duu_56b (fun v e => r v e ω) a b u η = _ from e2 a b, abs_mul, abs_of_pos hEx0, hM, hM]
    set x := Δ a * m a ω
    set y := Δ b * m b ω
    have hx0 : 0 ≤ x := hx a
    have hy0 : 0 ≤ y := hx b
    have h7 : |duu_56b (fun v e => Λ v e ω) a b u η + du_56b (fun v e => Λ v e ω) a u η * du_56b (fun v e => Λ v e ω) b u η| ≤
        (C + C ^ 2) * (x * y) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul (h2 a) (h2 b) (abs_nonneg _) (mul_nonneg hC0 hx0)
      calc _ ≤ C * (x * y) + C * x * (C * y) := add_le_add (h3 a b) this
        _ = _ := by ring
    calc _ ≤ (G * e) * ((C + C ^ 2) * (x * y)) := mul_le_mul hup h7 (abs_nonneg _) (by positivity)
      _ = (G * (C + C ^ 2)) * (x * y * e) := by ring
      _ ≤ Cs * (x * y * e) := mul_le_mul_of_nonneg_right hGC (by positivity)
      _ ≤ (Cs * Cs) * (x * y * (e * e)) := by
          have h8 : x * y * e ≤ x * y * (e * e) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          exact mul_le_mul (by nlinarith) h8 (by positivity) (by positivity)
      _ = _ := by ring
  · refine (show ‖dn_56b (fun v e => r v e ω) u η‖ ≤ _ from e3).trans ?_
    calc Ex * _ ≤ (G * e) * (C * W ^ (-γ')) := mul_le_mul hup h4 (norm_nonneg _) (by positivity)
      _ = (G * C) * (e * W ^ (-γ')) := by ring
      _ ≤ _ := mul_le_mul hGC1 hew (by positivity) (by linarith)
  · refine (show ‖dun_56b (fun v e => r v e ω) a u η‖ ≤ _ from e5 a).trans ?_
    rw [hM]
    set x := Δ a * m a ω
    have hx0 : 0 ≤ x := hx a
    have h7 : ‖dun_56b (fun v e => Λ v e ω) a u η‖ + |du_56b (fun v e => Λ v e ω) a u η| * ‖dn_56b (fun v e => Λ v e ω) u η‖ ≤
        (C + C ^ 2) * (x * W ^ (-γ')) := by
      have := mul_le_mul (h2 a) h4 (norm_nonneg _) (mul_nonneg hC0 hx0)
      calc _ ≤ C * (x * W ^ (-γ')) + C * x * (C * W ^ (-γ')) := add_le_add (h6 a) this
        _ = _ := by ring
    calc _ ≤ (G * e) * ((C + C ^ 2) * (x * W ^ (-γ'))) := mul_le_mul hup h7 (by positivity) (by positivity)
      _ = (G * (C + C ^ 2)) * (x * e * W ^ (-γ')) := by ring
      _ ≤ Cs * (x * e * W ^ (-γ'')) := mul_le_mul hGC (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
          (by linarith)
      _ = _ := by ring
  · refine (show ‖dnn_56b (fun v e => r v e ω) u η‖ ≤ _ from e4).trans ?_
    have h7 : ‖dnn_56b (fun v e => Λ v e ω) u η‖ + ‖dn_56b (fun v e => Λ v e ω) u η‖ ^ 2 ≤ (C + C ^ 2) * W ^ (-γ') := by
      have h8 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h9 : (C * W ^ (-γ')) ^ 2 ≤ C ^ 2 * W ^ (-γ') := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      calc _ ≤ C * W ^ (-γ') + C ^ 2 * W ^ (-γ') := add_le_add h5 (h8.trans h9)
        _ = _ := by ring
    calc _ ≤ (G * e) * ((C + C ^ 2) * W ^ (-γ')) := mul_le_mul hup h7 (by positivity) (by positivity)
      _ = (G * (C + C ^ 2)) * (e * W ^ (-γ')) := by ring
      _ ≤ _ := mul_le_mul hGC hew (by positivity) (by linarith)

end MLEJets.Verify56b
