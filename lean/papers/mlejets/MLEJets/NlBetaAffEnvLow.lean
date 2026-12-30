import MLEJets.NlBetaAffTrAsymp
import MLEJets.NlBetaAffExpOsc

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the envelope of `e^{s} − 1` dominates the Rayleigh constant

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1): "`d_k ≤ ε'm(k)`" for the envelope system of the field symbol.

* `EnvSys.add_const` (general): `(g', m + δ, o)` is an envelope system with the same constant when `Cs ≥ 1`, `δ ≥ 0`.
* `affEnvG`, `affEnvM`, `affEnvO`: the envelope system of `link_expm1_envSys`.
* **`affEnvM_ge`**: `m(k) ≥ e^{−Λ}c_a⁻¹B_k` on `|k| ≤ K'` when `|v₁|log((a+K'²)/a) ≤ Λ` (`B_k = affBk`).
* **`aff_trE_lower_asymp_env`**: `aff_trE_lower_asymp` with the envelope system of `link_expm1_envSys`, the envelope
  `m + |σ_ε²(u) − σ₀²|/θₙ` (to absorb the noise shift), `c = e^{v₀} − 1`: for every `R ≥ 0`, `0 < η ≤ 1`, eventually,
  for every `u` with `−(β₀−β_m)/2 ≤ v₁`, `2|v₁| ≤ α`, `|v₁| ≤ 1`, `8C_a|v₁| ≤ min(d, 4)` and
  `|v₁|log((a+K'²)/a) ≤ Λ`:
  `κ{(1−η)(∫_{ρₙ≤|ω|≤K'_n}(e^{s}−1)² − E_lat) − η⁻¹E_diag(ε'_n)} ≤ tr(Eₙ(u)²)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.R1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Adding a constant to the envelope `m` keeps an envelope system (`Cs ≥ 1`). -/
lemma EnvSys.add_const {K : Set V} {g' m o : V → ℝ} {Cs : ℝ} (h : EnvSys K g' m o Cs) (hCs : 1 ≤ Cs) {δ : ℝ}
    (hδ : 0 ≤ δ) : EnvSys K g' (fun ω => m ω + δ) o Cs where
  m_nonneg ω := add_nonneg (h.m_nonneg ω) hδ
  o_nonneg := h.o_nonneg
  m_comp ω k hk := by
    obtain ⟨h1, h2⟩ := h.m_comp ω k hk
    have hi : Cs⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCs
    have hi0 : 0 ≤ Cs⁻¹ := inv_nonneg.2 (zero_le_one.trans hCs)
    constructor
    · have : Cs⁻¹ * δ ≤ δ := mul_le_of_le_one_left hδ hi
      rw [mul_add]; linarith
    · have : δ ≤ Cs * δ := le_mul_of_one_le_left hδ hCs
      rw [mul_add]; linarith
  o_comp := h.o_comp
  s1a ω hω := (h.s1a ω hω).trans (le_add_of_nonneg_right hδ)
  s1b k hk ω := (h.s1b k hk ω).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) (Real.rpow_nonneg (by positivity) _))
  s2 := h.s2

end GaussianLean.R1

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.QuClose

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `g' = e^{v₀}(e^{v₁L_a} − 1)`. -/
def affEnvG (a N v0 v1 : ℝ) (ω : E) : ℝ := Real.exp v0 * (Real.exp (v1 * maternLa a N ω) - 1)

/-- The `m` of `link_expm1_envSys`. -/
def affEnvM (a N v0 v1 : ℝ) (ω : E) : ℝ :=
  Real.exp 1 * (1 + 4 / (d : ℝ)) * |Real.exp v0| * Real.exp |v1 * maternLa a N ω| *
    (4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1|)

/-- The `o` of `link_expm1_envSys`. -/
def affEnvO (a N v0 v1 : ℝ) (ω : E) : ℝ :=
  Real.exp 2 * |Real.exp v0| * Real.exp |v1 * maternLa a N ω| * ((15 + 2 / a) * |v1| * (1 + ‖ω‖)⁻¹)

lemma maternCa_pos {a : ℝ} (ha : 0 < a) : 0 < maternCa a := by
  unfold maternCa
  have : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
  positivity

lemma v1_maternLa {a N : ℝ} (ha : 0 < a) (hN : 0 < N) (v1 : ℝ) (ω : E) :
    v1 * (2 * Real.log N - Real.log (a + ‖ω‖ ^ 2)) = v1 * maternLa a N ω := by
  unfold maternLa
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

/-- **The envelope `m` dominates the Rayleigh constant** on `|k| ≤ K'`: `e^{−Λ}c_a⁻¹B_k ≤ m(k)`. -/
theorem affEnvM_ge {a N : ℝ} (ha : 0 < a) (hN : 0 < N) (v0 v1 Λ Kb : ℝ)
    (hΛ : |v1| * Real.log ((a + Kb ^ 2) / a) ≤ Λ) (ω : E) (hω : ‖ω‖ ≤ Kb) :
    Real.exp (-Λ) / ratioCa a * affBk a v0 v1 (Real.log N) ω ≤ affEnvM a N v0 v1 ω := by
  set ML := maternLa a N ω
  have hML := v1_maternLa (d := d) ha hN v1 ω
  have hCa := maternCa_pos ha
  have hca : 0 < ratioCa a := zero_lt_one.trans_le (one_le_ratioCa ha)
  have hpa : 0 < a + ‖ω‖ ^ 2 := by positivity
  have hl0 : 0 ≤ Real.log ((a + ‖ω‖ ^ 2) / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha]; nlinarith [sq_nonneg ‖ω‖])
  have hlK : Real.log ((a + ‖ω‖ ^ 2) / a) ≤ Real.log ((a + Kb ^ 2) / a) := by
    refine Real.log_le_log (div_pos hpa ha) (div_le_div_of_nonneg_right ?_ ha.le)
    have : ‖ω‖ ^ 2 ≤ Kb ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
    linarith
  have hΛ0 : 0 ≤ Λ := (mul_nonneg (abs_nonneg _) (hl0.trans hlK)).trans hΛ
  have hv1l : v1 * Real.log ((a + ‖ω‖ ^ 2) / a) ≤ Λ := by
    refine (le_trans (le_abs_self _) ?_).trans hΛ
    rw [abs_mul, abs_of_nonneg hl0]
    exact mul_le_mul_of_nonneg_left hlK (abs_nonneg _)
  have e1 : v0 + v1 * (2 * Real.log N - Real.log a) = v0 + v1 * ML + v1 * Real.log ((a + ‖ω‖ ^ 2) / a) := by
    rw [Real.log_div hpa.ne' ha.ne', ← hML]; ring
  have hM : max (Real.exp (v0 + v1 * (2 * Real.log N - Real.log a)))
      (Real.exp (v0 + v1 * (2 * Real.log N - Real.log (a + ‖ω‖ ^ 2)))) ≤
      Real.exp v0 * Real.exp |v1 * ML| * Real.exp Λ := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine max_le (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_)
    · rw [e1]; linarith [le_abs_self (v1 * ML)]
    · rw [hML]; linarith [le_abs_self (v1 * ML)]
  set X := Real.exp v0 * Real.exp |v1 * ML| * |v1| * maternCa a
  have hX : 0 ≤ X := by positivity
  have hL : Real.exp (-Λ) / ratioCa a * affBk a v0 v1 (Real.log N) ω ≤ X := by
    unfold affBk
    have hE : Real.exp (-Λ) * Real.exp Λ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-Λ) / ratioCa a * (max (Real.exp (v0 + v1 * (2 * Real.log N - Real.log a)))
          (Real.exp (v0 + v1 * (2 * Real.log N - Real.log (a + ‖ω‖ ^ 2)))) * |v1| * maternCa a * ratioCa a)
        = Real.exp (-Λ) * (max (Real.exp (v0 + v1 * (2 * Real.log N - Real.log a)))
          (Real.exp (v0 + v1 * (2 * Real.log N - Real.log (a + ‖ω‖ ^ 2))))) * (|v1| * maternCa a) := by
          field_simp
      _ ≤ Real.exp (-Λ) * (Real.exp v0 * Real.exp |v1 * ML| * Real.exp Λ) * (|v1| * maternCa a) := by
          gcongr
      _ = X := by
          simp only [X]
          linear_combination (Real.exp v0 * Real.exp |v1 * ML| * (|v1| * maternCa a)) * hE
  refine hL.trans ?_
  unfold affEnvM
  have hd0 : (0 : ℝ) ≤ 4 / (d : ℝ) := by positivity
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hlam : 1 ≤ lamE N⁻¹ ω := one_le_lamE _ ω
  rw [abs_of_pos (Real.exp_pos v0)]
  have hY : X ≤ Real.exp v0 * Real.exp |v1 * ML| *
      (4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1|) := by
    simp only [X]
    have h4 : 0 ≤ 4 * maternCa a * |v1| * lamE N⁻¹ ω := by positivity
    have : |v1| * maternCa a ≤ 4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1| := by
      nlinarith [abs_nonneg v1]
    calc Real.exp v0 * Real.exp |v1 * ML| * |v1| * maternCa a
        = Real.exp v0 * Real.exp |v1 * ML| * (|v1| * maternCa a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hZ : 0 ≤ Real.exp v0 * Real.exp |v1 * ML| *
      (4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1|) := by positivity
  have h11 : 1 ≤ Real.exp 1 * (1 + 4 / (d : ℝ)) := by nlinarith
  calc X ≤ Real.exp v0 * Real.exp |v1 * ML| * (4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1|) := hY
    _ ≤ Real.exp 1 * (1 + 4 / (d : ℝ)) * (Real.exp v0 * Real.exp |v1 * ML| *
        (4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1|)) := le_mul_of_one_le_left hZ h11
    _ = _ := by ring

lemma affEnvG_meas (a N v0 v1 : ℝ) : Measurable (affEnvG (d := d) a N v0 v1) := by
  have := measurable_maternLa (d := d) a N
  unfold affEnvG; fun_prop

lemma affEnvM_meas (a N v0 v1 : ℝ) : Measurable (affEnvM (d := d) a N v0 v1) := by
  have := measurable_maternLa (d := d) a N
  unfold affEnvM lamE; fun_prop

lemma affEnvO_meas (a N v0 v1 : ℝ) : Measurable (affEnvO (d := d) a N v0 v1) := by
  have := measurable_maternLa (d := d) a N
  unfold affEnvO; fun_prop

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
/-- **The field lower bound of (ID1) for `affModelK` with the concrete envelope** (see the module docstring). -/
theorem aff_trE_lower_asymp_env (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (xd n))
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) {α : ℝ} (hα : 0 ≤ α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (Nf : ℕ → ℝ) (hNf : ∀ n, 0 < Nf n) (hLN : ∀ n, L n = Real.log (Nf n)) (Λ : ℝ)
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n) :
    let P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
    let C := affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
    let Δ := P.natΔ L K xd σ0sq
    ∃ (χ : E → ℝ) (Lc κ Cb Cc : ℝ) (ε' : ℕ → ℝ), IsTaper χ ∧ 0 < Lc ∧ 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
      Tendsto ε' atTop (𝓝 0) ∧ ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ u : Fin (2 + 1) → ℝ, -((β0 - βm) / 2) ≤ Δ n 1 * u 1 → 2 * |Δ n 1 * u 1| ≤ α → |Δ n 1 * u 1| ≤ 1 →
      2 * maternCa (a η0) * |Δ n 1 * u 1| ≤ 1 → 4 * (2 * maternCa (a η0) * |Δ n 1 * u 1|) ≤ d →
      |Δ n 1 * u 1| * Real.log ((a η0 + Kp n ^ 2) / a η0) ≤ Λ →
      κ * ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), affG (d := d) (a η0) (Δ n 0 * u 0) (Δ n 1 * u 1) (L n) ω ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (Kp n) (Real.exp (Δ n 0 * u 0) - 1)
                (fun ω => affEnvM (a η0) (Nf n) (Δ n 0 * u 0) (Δ n 1 * u 1) ω +
                  |C.nv n (WithLp.toLp 2 u) - σ0sq| / θ n)
                (affEnvO (a η0) (Nf n) (Δ n 0 * u 0) (Δ n 1 * u 1))) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * β0 + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n)
              (fun ω => affEnvM (a η0) (Nf n) (Δ n 0 * u 0) (Δ n 1 * u 1) ω +
                  |C.nv n (WithLp.toLp 2 u) - σ0sq| / θ n)
              (affEnvO (a η0) (Nf n) (Δ n 0 * u 0) (Δ n 1 * u 1))) ≤
        ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u *
          (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u).trace := by
  intro P C Δ
  have hca : 0 < ratioCa (a η0) := zero_lt_one.trans_le (one_le_ratioCa (ha η0))
  have hcm : 0 < Real.exp (-Λ) / ratioCa (a η0) := div_pos (Real.exp_pos _) hca
  have hCs : 1 ≤ Real.exp 2 * max 2 1 := by
    have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ max 2 1 := le_max_right _ _
    nlinarith
  obtain ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', H⟩ :=
    aff_trE_lower_asymp a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hDi hx m hmd hβm h hh hh0 hfill Kp hKp hKp0 hKpN
      ρ hρT hα hβα (Real.exp 2 * max 2 1) hcm θ hθ (fun n => (hθ0 n).le)
  refine ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', fun R hR η hη0 hη1 => ?_⟩
  filter_upwards [H R hR η hη0 hη1] with n hn u hv1lo hv1α hv11 h2 h8 hΛ
  set v0 := Δ n 0 * u 0
  set v1 := Δ n 1 * u 1
  set t := C.nv n (WithLp.toLp 2 u) - σ0sq
  have hδ : 0 ≤ |t| / θ n := div_nonneg (abs_nonneg _) (hθ0 n).le
  have hcg : ∀ ω : E, (Real.exp v0 - 1) + affEnvG (a η0) (Nf n) v0 v1 ω = affG (a η0) v0 v1 (L n) ω := fun ω => by
    unfold affEnvG affG
    rw [hLN n, v1_maternLa (ha η0) (hNf n), Real.exp_add]; ring
  have hint : (∫ ω in closedAnnulus (ρ n) (Kp n), ((Real.exp v0 - 1) + affEnvG (d := d) (a η0) (Nf n) v0 v1 ω) ^ 2) =
      ∫ ω in closedAnnulus (ρ n) (Kp n), affG (d := d) (a η0) v0 v1 (L n) ω ^ 2 := by
    simp_rw [hcg]
  have key := hn u hv1lo hv1α hv11 (Real.exp v0 - 1) (affEnvG (a η0) (Nf n) v0 v1)
    (fun ω => affEnvM (a η0) (Nf n) v0 v1 ω + |t| / θ n) (affEnvO (a η0) (Nf n) v0 v1)
    (affEnvG_meas _ _ _ _) ((affEnvM_meas _ _ _ _).add_const _) (affEnvO_meas _ _ _ _)
    (fun S => (link_expm1_envSys hd (ha η0) (hNf n) v0 v1 h2 h8 S).add_const hCs hδ) hcg
    (fun ω hω => by
      have := affEnvM_ge (ha η0) (hNf n) v0 v1 Λ (Kp n) hΛ ω hω
      rw [hLN n]
      exact this.trans (le_add_of_nonneg_right hδ))
    (fun ω hω => by
      have hm0 : 0 ≤ affEnvM (a η0) (Nf n) v0 v1 ω :=
        (link_expm1_envSys hd (ha η0) (hNf n) v0 v1 h2 h8 univ).m_nonneg ω
      rw [mul_add, mul_div_cancel₀ _ (hθ0 n).ne']
      nlinarith [hθ0 n])
  rw [hint] at key
  exact key

end MLEJets.NlBeta
