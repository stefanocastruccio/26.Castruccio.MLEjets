import MLEJets.NlBetaQuK
import MLEJets.NlBetaQuID1

/-!
# The mixed (power + logarithmic) decomposition of the truncated symbol `r^≤` on `𝒰ₙ`

Paper: `supp/part1.tex`, proof of `prop:qumle`, *(K) on `Uₙ`*: "The non-constant part `g_p^≤` of `r^≤` has an
envelope system on `𝒦` (power systems […] plus a logarithmic one with `B = C|β − β₀|`)"; the Rayleigh clause of
Construction 3 for such symbols is `constr3_mixed_concrete` (`lem:quclose`(c)), which needs `r^≤ = g₁ + g₂` with
`|g₁| ≤ Σ_bB_bw_{γ_b}` and `|g₂(ω) − g₂(k)| ≤ 2B√logW(k,ω)`.

With `δ = ϑ(n,u) − ϑ₀` (raw coordinates), `ψ(ω) = δ_τ − 2δ_βlog(1 + min(|ω|, A))`:

* `logratio_lin` (general, `ass:F`(i)): `|ℓ_ϑ − ℓ₀ − δ_τ + 2δ_βlog(1+|ω|)| ≤ C_F|δ_β| + Σ_{j≠τ,β}C_F|δ_j|w_j`;
* `g2T = e^ψ − 1` (the logarithmic part, frozen beyond the band), `cpT = e^{δ_τ − 2δ_βlog(1+A)} − 1` (the value of
  `r^≤` beyond the band), `g1T = r^≤ − g2T` (zero beyond the band);
* **`decomp_rTr`**: on `𝒰ₙ` with `bₙlog(1+A) ≤ B_b`, `B_m = (1+C_F)R + B_H + 2B_b`: `r^≤ = g1T + g2T`, both
  measurable and even, `|g1T| ≤ Σ_bBwT_b(1+|ω|)^{-γT_b}` (`γT_β = 0`, `BwT_β = e^{B_m}C_F|δ_β|`,
  `BwT_j = e^{B_m}C_F|δ_j|`), `|g2T(ω) − g2T(k)| ≤ 2BT√logW(k,ω)` with `BT = e^{B_m}|δ_β|`,
  `r^≤f₀ ∈ L¹` and `|c_p| ≤ e^{B_m} + 1`.
* **`quSymEnv_rTr`**: `QuSymEnv` for `r^≤` from the remaining (envelope-system, band and identification) data.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|e^a − e^c| ≤ e^M|a − c|` for `a, c ≤ M`. -/
theorem abs_exp_sub_exp_le_of_le {a c M : ℝ} (ha : a ≤ M) (hc : c ≤ M) :
    |Real.exp a - Real.exp c| ≤ Real.exp M * |a - c| := by
  wlog h : c ≤ a generalizing a c
  · rw [abs_sub_comm, abs_sub_comm a c]; exact this hc ha (le_of_not_ge h)
  have h1 := Real.add_one_le_exp (c - a)
  have e : Real.exp a - Real.exp c = Real.exp a * (1 - Real.exp (c - a)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 h]), abs_of_nonneg (by linarith), e]
  calc Real.exp a * (1 - Real.exp (c - a)) ≤ Real.exp a * (a - c) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp M * (a - c) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (by linarith)

/-- `|log(1 + min(x,A)) − log(1 + min(y,A))| ≤ |log((1+x)/(1+y))|` for `x, y, A ≥ 0`. -/
theorem abs_log_min_sub_le {x y A : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) :
    |Real.log (1 + min x A) - Real.log (1 + min y A)| ≤ |Real.log ((1 + x) / (1 + y))| := by
  have hm : ∀ z, 0 ≤ z → Real.log (1 + min z A) = min (Real.log (1 + z)) (Real.log (1 + A)) := fun z hz => by
    rcases le_total z A with h | h
    · rw [min_eq_left h, min_eq_left (Real.log_le_log (by linarith) (by linarith))]
    · rw [min_eq_right h, min_eq_right (Real.log_le_log (by linarith) (by linarith))]
  rw [hm x hx, hm y hy, Real.log_div (by linarith) (by linarith)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **Linearised log ratio** (`ass:F`(i) on a convex `Θ_c ∋ ϑ₀`): with `δ = θ − ϑ₀`,
`|ℓ_θ − ℓ₀ − δ_τ + 2δ_βlog(1+|ω|)| ≤ Σ_a c_a`, `c_τ = 0`, `c_β = C_F|δ_β|`, `c_j = C_F|δ_j|w_j(ω)`. -/
theorem logratio_lin {Θc : Set (Fin q → ℝ)} (hΘ : Convex ℝ Θc) (h0 : P.ϑ0 ∈ Θc) (η : P2Vec r) {CF : ℝ}
    (w : Fin q → E → ℝ)
    (hFβ : ∀ θ ∈ Θc, ∀ ω, |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ CF)
    (hFj : ∀ θ ∈ Θc, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ η ω (Pi.single j 1)| ≤ CF * w j ω)
    {θ : Fin q → ℝ} (hθ : θ ∈ Θc) (ω : E) :
    |P.ℓ θ η ω - P.ℓ P.ϑ0 η ω - (θ P.iτ - P.ϑ0 P.iτ) + 2 * (θ P.iβ - P.ϑ0 P.iβ) * Real.log (1 + ‖ω‖)| ≤
      ∑ a, (if a = P.iτ then 0 else if a = P.iβ then CF * |θ P.iβ - P.ϑ0 P.iβ| else
        CF * |θ a - P.ϑ0 a| * w a ω) := by
  classical
  set δ : Fin q → ℝ := θ - P.ϑ0
  set lg := Real.log (1 + ‖ω‖)
  set lin := δ P.iτ - 2 * δ P.iβ * lg
  set g : ℝ → ℝ := fun t => P.ℓ (P.ϑ0 + t • δ) η ω - t * lin
  set g' : ℝ → ℝ := fun t => P.Dℓ (P.ϑ0 + t • δ) η ω δ - lin
  have hpath : ∀ t ∈ Icc (0:ℝ) 1, P.ϑ0 + t • δ ∈ Θc := by
    intro t ht
    have := hΘ.add_smul_sub_mem h0 hθ ht
    simpa [δ] using this
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    intro t ht
    have hp : HasDerivAt (fun s : ℝ => P.ϑ0 + s • δ) δ t := by
      simpa using ((hasDerivAt_id t).smul_const δ).const_add P.ϑ0
    have h1 := (P.d1 (P.ϑ0 + t • δ) η ω).comp_hasDerivAt t hp
    have h2 := (hasDerivAt_id t).mul_const lin
    simp only [id, one_mul] at h2
    exact (h1.sub h2).hasDerivWithinAt
  set G := ∑ a, (if a = P.iτ then 0 else if a = P.iβ then CF * |θ P.iβ - P.ϑ0 P.iβ| else
        CF * |θ a - P.ϑ0 a| * w a ω)
  have hbound : ∀ t ∈ Ico (0:ℝ) 1, ‖g' t‖ ≤ G := by
    intro t ht
    have hp := hpath t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs]
    simp only [g']
    rw [P.Dℓ_apply_sum]
    have hsplit : ∑ a, δ a * P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1) - lin =
        ∑ a, (δ a * P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1) -
          ((Pi.single P.iτ (δ P.iτ) : Fin q → ℝ) a + (Pi.single P.iβ (-(2 * δ P.iβ * lg)) : Fin q → ℝ) a)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.sum_pi_single']
      simp only [Finset.mem_univ, ite_true, lin]; ring
    rw [hsplit]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    by_cases haτ : a = P.iτ
    · subst haτ
      rw [ite_eq_left rfl, Pi.single_eq_same, Pi.single_eq_of_ne P.τβ, P.score_τ, mul_one, add_zero, sub_self,
        abs_zero]
    · rw [ite_eq_right haτ, Pi.single_eq_of_ne haτ]
      by_cases haβ : a = P.iβ
      · subst haβ
        rw [ite_eq_left rfl, Pi.single_eq_same]
        have h1 := hFβ _ hp ω
        have e : δ P.iβ * P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single P.iβ 1) - (0 + -(2 * δ P.iβ * lg)) =
            δ P.iβ * (P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single P.iβ 1) + 2 * lg) := by ring
        rw [e, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · rw [ite_eq_right haβ, Pi.single_eq_of_ne haβ, add_zero, sub_zero, abs_mul]
        have h1 := hFj _ hp a haτ haβ ω
        calc |δ a| * |P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1)| ≤ |δ a| * (CF * w a ω) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = CF * |θ a - P.ϑ0 a| * w a ω := by simp only [δ, Pi.sub_apply]; ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 (right_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = P.ℓ θ η ω - lin := by simp [g, δ]
  have hg0 : g 0 = P.ℓ P.ϑ0 η ω := by simp [g]
  rw [hg1, hg0, Real.norm_eq_abs, sub_zero, mul_one] at hmv
  have e : P.ℓ θ η ω - P.ℓ P.ϑ0 η ω - (θ P.iτ - P.ϑ0 P.iτ) + 2 * (θ P.iβ - P.ϑ0 P.iβ) * lg =
      P.ℓ θ η ω - lin - P.ℓ P.ϑ0 η ω := by simp only [lin, δ, Pi.sub_apply]; ring
  rw [e]; exact hmv

/-! ### The decomposition -/

/-- Raw coordinate differences `δ = ϑ(n,u) − ϑ₀`. -/
def dlt (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (a : Fin q) : ℝ :=
  P.cptN L Δ n u a - P.ϑ0 a

/-- The logarithmic part `g2T = e^ψ − 1`, `ψ = δ_τ − 2δ_βlog(1 + min(|ω|, A))`. -/
def g2T (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (A : ℝ) (ω : E) : ℝ :=
  Real.exp (P.dlt L Δ n u P.iτ - 2 * P.dlt L Δ n u P.iβ * Real.log (1 + min ‖ω‖ A)) - 1

/-- The value of `r^≤` beyond the band, `c_p = e^{δ_τ − 2δ_βlog(1+A)} − 1`. -/
def cpT (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (A : ℝ) : ℝ :=
  Real.exp (P.dlt L Δ n u P.iτ - 2 * P.dlt L Δ n u P.iβ * Real.log (1 + A)) - 1

/-- The power part `g1T = r^≤ − g2T`. -/
def g1T (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ)
    (A : ℝ) (ω : E) : ℝ :=
  P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω - P.g2T L Δ n u A ω

/-- The exponents of the power part: `0` at `τ`, `β`. -/
def γT (γ : Fin q → ℝ) (b : Fin q) : ℝ := if b = P.iτ ∨ b = P.iβ then 0 else γ b

/-- The weights of the power part. -/
def BwT (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (CF Bm : ℝ) (b : Fin q) : ℝ :=
  if b = P.iτ then 0 else if b = P.iβ then Real.exp Bm * CF * |P.dlt L Δ n u P.iβ| else
    Real.exp Bm * CF * |P.dlt L Δ n u b|

/-- The logarithmic weight `BT = e^{B_m}|δ_β|`. -/
def BT (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (Bm : ℝ) : ℝ :=
  Real.exp Bm * |P.dlt L Δ n u P.iβ|

lemma rE_even (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (u : Fin q → ℝ) (ω : E) :
    (P.p1CovC L Kd x Δ).rE n u P.η0 (-ω) = (P.p1CovC L Kd x Δ).rE n u P.η0 ω := by
  have h1 := P.one_add_rE L Kd x Δ n u P.η0 (-ω)
  have h2 := P.one_add_rE L Kd x Δ n u P.η0 ω
  rw [P.even, P.even] at h1
  linarith

set_option maxHeartbeats 1000000 in
/-- **The mixed decomposition of `r^≤` on `𝒰ₙ`** (see the module docstring). -/
theorem decomp_rTr (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} (γ : Fin q → ℝ) {R CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) R CF BH) (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ}
    (hu : u ∈ P.calU L Δ Θc b n) {A Bb : ℝ} (hA : 0 ≤ A) (hbA : b n * Real.log (1 + A) ≤ Bb) :
    (∀ ω, P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω = P.g1T L Kd x Δ n u A ω + P.g2T L Δ n u A ω) ∧
    Measurable (P.g1T L Kd x Δ n u A) ∧ Measurable (P.g2T L Δ n u A) ∧
    (∀ ω, P.g1T L Kd x Δ n u A (-ω) = P.g1T L Kd x Δ n u A ω) ∧
    (∀ ω, P.g2T L Δ n u A (-ω) = P.g2T L Δ n u A ω) ∧
    (∀ c, 0 ≤ P.BwT L Δ n u CF ((1 + CF) * R + BH + 2 * Bb) c) ∧
    (∀ ω, |P.g1T L Kd x Δ n u A ω| ≤
      ∑ c, P.BwT L Δ n u CF ((1 + CF) * R + BH + 2 * Bb) c * (1 + ‖ω‖) ^ (-P.γT γ c)) ∧
    0 ≤ P.BT L Δ n u ((1 + CF) * R + BH + 2 * Bb) ∧
    (∀ k ω, |P.g2T L Δ n u A ω - P.g2T L Δ n u A k| ≤
      2 * P.BT L Δ n u ((1 + CF) * R + BH + 2 * Bb) * Real.sqrt (logW k ω)) ∧
    Integrable (fun ω => P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω * P.f0 ω) ∧
    |P.cpT L Δ n u A| ≤ Real.exp ((1 + CF) * R + BH + 2 * Bb) + 1 := by
  classical
  set Bm := (1 + CF) * R + BH + 2 * Bb with hBm
  obtain ⟨hθ, hb⟩ := hu
  have hCF := hN.CF_nonneg
  have hBH := hN.BH_nonneg
  have hR := hN.R_nonneg
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hb
  have hlogA : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  have hBb : 0 ≤ Bb := le_trans (mul_nonneg hb0 hlogA) hbA
  set δ := P.dlt L Δ n u
  have hδβ : |δ P.iβ| ≤ b n := by
    simp only [δ, dlt]; rw [P.cptN_beta]; simpa using hb
  have hδa : ∀ a, |δ a| ≤ R := fun a =>
    (Finset.single_le_sum (f := fun a => |P.cptN L Δ n u a - P.ϑ0 a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)).trans (hN.bdd _ hθ)
  -- the exponent of `g2T`
  have hψ : ∀ ω : E, |δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖ω‖ A)| ≤ Bm := fun ω => by
    have hl0 : 0 ≤ Real.log (1 + min ‖ω‖ A) := Real.log_nonneg (by have := le_min (norm_nonneg ω) hA; linarith)
    have hl1 : Real.log (1 + min ‖ω‖ A) ≤ Real.log (1 + A) :=
      Real.log_le_log (by have := le_min (norm_nonneg ω) hA; linarith) (by linarith [min_le_right ‖ω‖ A])
    have h1 : |2 * δ P.iβ * Real.log (1 + min ‖ω‖ A)| ≤ 2 * Bb := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hl0]
      have : |δ P.iβ| * Real.log (1 + min ‖ω‖ A) ≤ b n * Real.log (1 + A) :=
        mul_le_mul hδβ hl1 hl0 hb0
      linarith
    have h2 := hδa P.iτ
    have : R ≤ (1 + CF) * R := by nlinarith
    calc _ ≤ |δ P.iτ| + |2 * δ P.iβ * Real.log (1 + min ‖ω‖ A)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hψA : |δ P.iτ - 2 * δ P.iβ * Real.log (1 + A)| ≤ Bm := by
    have := hψ (0 : E)
    have hA0 : min ‖(0 : E)‖ A = 0 := by simp [hA]
    have hl1 : |2 * δ P.iβ * Real.log (1 + A)| ≤ 2 * Bb := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hlogA]
      have : |δ P.iβ| * Real.log (1 + A) ≤ b n * Real.log (1 + A) := mul_le_mul_of_nonneg_right hδβ hlogA
      linarith
    have h2 := hδa P.iτ
    have : R ≤ (1 + CF) * R := by nlinarith
    calc _ ≤ |δ P.iτ| + |2 * δ P.iβ * Real.log (1 + A)| := abs_sub _ _
      _ ≤ _ := by linarith
  -- the log ratio on the band
  obtain ⟨hmain, -, -⟩ := P.range_calU L Kd x Δ hN b ⟨hθ, hb⟩ hN.η0mem
  have hφ : ∀ ω : E, ‖ω‖ ≤ A → |P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω| ≤ Bm := fun ω hω => by
    have h1 := hmain ω
    have hl1 : Real.log (1 + ‖ω‖) ≤ Real.log (1 + A) := Real.log_le_log (by positivity) (by linarith)
    have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
    have : b n * Real.log (1 + ‖ω‖) ≤ Bb := (mul_le_mul_of_nonneg_left hl1 hb0).trans hbA
    linarith
  have hrE : ∀ ω : E, (P.p1CovC L Kd x Δ).rE n u P.η0 ω =
      Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1 := fun ω => by
    have := P.one_add_rE L Kd x Δ n u P.η0 ω; linarith
  have hBm0 : 0 ≤ Bm := le_trans (abs_nonneg _) hψA
  -- (1)
  have h1 : ∀ ω, P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω = P.g1T L Kd x Δ n u A ω + P.g2T L Δ n u A ω :=
    fun ω => by simp only [g1T]; ring
  -- measurability
  have hg2m : Measurable (P.g2T L Δ n u A) := by
    unfold g2T
    exact (Real.measurable_exp.comp (measurable_const.sub (measurable_const.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_norm.min measurable_const)))))).sub
      measurable_const
  have hg1m : Measurable (P.g1T L Kd x Δ n u A) := (P.measurable_rTr L Kd x Δ n u _ A).sub hg2m
  -- evenness
  have hg2e : ∀ ω, P.g2T L Δ n u A (-ω) = P.g2T L Δ n u A ω := fun ω => by simp only [g2T, norm_neg]
  have hrTe : ∀ ω, P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A (-ω) = P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω :=
    fun ω => by simp only [rTr, norm_neg, P.rE_even]
  have hg1e : ∀ ω, P.g1T L Kd x Δ n u A (-ω) = P.g1T L Kd x Δ n u A ω := fun ω => by
    simp only [g1T]; rw [hrTe, hg2e]
  -- weights
  have hBw : ∀ c, 0 ≤ P.BwT L Δ n u CF Bm c := fun c => by
    unfold BwT; split_ifs <;> positivity
  -- the power bound
  have hsum : ∀ ω : E, 0 ≤ ∑ c, P.BwT L Δ n u CF Bm c * (1 + ‖ω‖) ^ (-P.γT γ c) := fun ω =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hBw c) (by positivity)
  have hg1b : ∀ ω, |P.g1T L Kd x Δ n u A ω| ≤ ∑ c, P.BwT L Δ n u CF Bm c * (1 + ‖ω‖) ^ (-P.γT γ c) := by
    intro ω
    by_cases hω : ‖ω‖ ≤ A
    · have hr : P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω = (P.p1CovC L Kd x Δ).rE n u P.η0 ω := by
        simp only [rTr, ite_eq_left hω]
      have hmin : min ‖ω‖ A = ‖ω‖ := min_eq_left hω
      have e : P.g1T L Kd x Δ n u A ω = Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) -
          Real.exp (δ P.iτ - 2 * δ P.iβ * Real.log (1 + ‖ω‖)) := by
        simp only [g1T, hr, hrE, g2T, hmin]; ring
      rw [e]
      have hψω := hψ ω
      rw [hmin] at hψω
      refine (abs_exp_sub_exp_le_of_le ((le_abs_self _).trans (hφ ω hω)) ((le_abs_self _).trans hψω)).trans ?_
      have hlin := P.logratio_lin hN.conv hN.mem0 P.η0 (fun j => wP (γ j))
        (fun θ hθ => hN.Fβ θ hθ P.η0 hN.η0mem) (fun θ hθ => hN.Fj θ hθ P.η0 hN.η0mem) hθ ω
      have e2 : P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω - (δ P.iτ - 2 * δ P.iβ * Real.log (1 + ‖ω‖)) =
          P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω - (P.cptN L Δ n u P.iτ - P.ϑ0 P.iτ) +
            2 * (P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ) * Real.log (1 + ‖ω‖) := by
        simp only [δ, dlt]; ring
      rw [e2]
      refine (mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hcτ : c = P.iτ
      · subst hcτ; simp [BwT]
      · by_cases hcβ : c = P.iβ
        · subst hcβ
          have hg : P.γT γ P.iβ = 0 := by simp [γT]
          simp [BwT, hcτ, hg, dlt]
          try ring
        · have hg : P.γT γ c = γ c := by simp [γT, hcτ, hcβ]
          simp only [BwT, ite_eq_right hcτ, ite_eq_right hcβ, hg, wP]
          simp only [δ, dlt]; ring
    · have hr : P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω = P.cpT L Δ n u A := by
        simp only [rTr, ite_eq_right hω]
      have hmin : min ‖ω‖ A = A := min_eq_right (le_of_lt (not_le.1 hω))
      have e : P.g1T L Kd x Δ n u A ω = 0 := by
        unfold g1T; rw [hr]; simp only [cpT, g2T, hmin]; ring
      rw [e, abs_zero]; exact hsum ω
  -- the logarithmic oscillation
  have hBT : 0 ≤ P.BT L Δ n u Bm := by unfold BT; positivity
  have hosc : ∀ k ω, |P.g2T L Δ n u A ω - P.g2T L Δ n u A k| ≤ 2 * P.BT L Δ n u Bm * Real.sqrt (logW k ω) := by
    intro k ω
    rw [sqrt_logW_eq]
    have e : P.g2T L Δ n u A ω - P.g2T L Δ n u A k =
        Real.exp (δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖ω‖ A)) -
          Real.exp (δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖k‖ A)) := by simp only [g2T]; ring
    rw [e]
    refine (abs_exp_sub_exp_le_of_le ((le_abs_self _).trans (hψ ω)) ((le_abs_self _).trans (hψ k))).trans ?_
    have hd : |δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖ω‖ A) - (δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖k‖ A))|
        ≤ 2 * |δ P.iβ| * |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by
      have e2 : δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖ω‖ A) - (δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖k‖ A)) =
          -(2 * δ P.iβ) * (Real.log (1 + min ‖ω‖ A) - Real.log (1 + min ‖k‖ A)) := by ring
      rw [e2, abs_mul, abs_neg, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_log_min_sub_le (norm_nonneg _) (norm_nonneg _) hA) (by positivity)
    have hl := abs_nonneg (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))
    calc Real.exp Bm * |δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖ω‖ A) -
          (δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖k‖ A))| ≤
          Real.exp Bm * (2 * |δ P.iβ| * |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) :=
          mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
      _ ≤ 2 * P.BT L Δ n u Bm * (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) := by
          simp only [BT]
          have : 0 ≤ Real.exp Bm * |δ P.iβ| := by positivity
          nlinarith
  -- integrability
  have hrb : ∀ ω, |P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω| ≤ Real.exp Bm + 1 := by
    intro ω
    by_cases hω : ‖ω‖ ≤ A
    · simp only [rTr, ite_eq_left hω, hrE]
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_of_pos (Real.exp_pos _)]
      have := Real.exp_le_exp.2 ((le_abs_self _).trans (hφ ω hω))
      linarith
    · simp only [rTr, ite_eq_right hω, cpT]
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_of_pos (Real.exp_pos _)]
      have := Real.exp_le_exp.2 ((le_abs_self _).trans hψA)
      linarith
  have hint : Integrable (fun ω => P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω * P.f0 ω) := by
    have hf : Integrable (P.f0 : E → ℝ) := by
      have := P.integrable_exp P.ϑ0 P.η0
      exact this
    exact hf.bdd_mul (P.measurable_rTr L Kd x Δ n u _ A).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hrb ω)
  have hcp : |P.cpT L Δ n u A| ≤ Real.exp Bm + 1 := by
    simp only [cpT]
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_pos (Real.exp_pos _)]
    have := Real.exp_le_exp.2 ((le_abs_self _).trans hψA)
    linarith
  exact ⟨h1, hg1m, hg2m, hg1e, hg2e, hBw, hg1b, hBT, hosc, hint, hcp⟩

/-- **The remaining symbol-level data of (ID1) for `r^≤`** at scale `K` (after the decomposition `decomp_rTr`): an
envelope system `(r^≤ − c, m, o)` on `{ρ ≤ |k| ≤ K}` dominating the weights of the decomposition, with
`m ≤ C₀Σ_b|v_b|w_{γT_b} + A|v_β|Λ_K`, `o ≤ (1+|ω|)⁻¹(…)` on `|ω| ≤ 2K`, the band bound (`ass:nlbeta`(iv) at scale
`K`) and the identification bound `I ≤ ∫_{ρ≤|ω|≤K}(r^≤)²`. -/
def QuRemEnv (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (u : Fin q → ℝ) (A : ℝ) (γ : Fin q → ℝ) (CF Bm C₀ Ae C0' Cs cB CB ρ K I : ℝ) : Prop :=
  ∃ (c vβ : ℝ) (v : Fin q → ℝ) (m o : E → ℝ), Measurable m ∧ Measurable o ∧
    EnvSys {k : E | ρ ≤ ‖k‖ ∧ ‖k‖ ≤ K} (fun ω => P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω - c) m o Cs ∧
    (∀ k : E, ρ ≤ ‖k‖ → ‖k‖ ≤ K →
      C0' * (∑ b, P.BwT L Δ n u CF Bm b * (1 + ‖k‖) ^ (-P.γT γ b) + P.BT L Δ n u Bm) ≤ m k) ∧
    (∀ ω : E, ‖ω‖ ≤ 2 * K → m ω ≤ C₀ * ∑ b, |v b| * wP (P.γT γ b) ω + Ae * |vβ| * lamE K⁻¹ ω) ∧
    (∀ ω : E, ‖ω‖ ≤ 2 * K →
      o ω ≤ (1 + ‖ω‖)⁻¹ * (C₀ * ∑ b, |v b| * wP (P.γT γ b) ω + Ae * |vβ| * lamE K⁻¹ ω)) ∧
    cB * ((c ^ 2 + vβ ^ 2) * K ^ d + ∑ b, v b ^ 2 * bSqP d (P.γT γ b) K) ≤
      (∫ ω in (closedAnnulus ρ K : Set E), P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2) + CB ∧
    I ≤ ∫ ω in (closedAnnulus ρ K : Set E), P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2

/-- **`QuSymEnv` for `r^≤`**: the decomposition `decomp_rTr` (proved) plus the remaining data `QuRemEnv`. -/
theorem quSymEnv_rTr (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} (γ : Fin q → ℝ) {R CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) R CF BH) (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ}
    (hu : u ∈ P.calU L Δ Θc b n) {A Bb : ℝ} (hA : 0 ≤ A) (hbA : b n * Real.log (1 + A) ≤ Bb)
    {C₀ Ae C0' Cs cB CB ρ K I : ℝ}
    (hrem : P.QuRemEnv L Kd x Δ n u A γ CF ((1 + CF) * R + BH + 2 * Bb) C₀ Ae C0' Cs cB CB ρ K I) :
    QuSymEnv P.f0 (P.γT γ) C₀ Ae C0' Cs cB CB ρ K (P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A) I := by
  obtain ⟨h1, hg1m, hg2m, hg1e, hg2e, hBw, hg1b, hBT, hosc, hint, -⟩ :=
    P.decomp_rTr L Kd x Δ γ hN b hu hA hbA
  obtain ⟨c, vβ, v, m, o, hm, ho, henv, hlo, hmup, houp, hband, hid⟩ := hrem
  exact ⟨P.g1T L Kd x Δ n u A, P.g2T L Δ n u A, P.BwT L Δ n u CF ((1 + CF) * R + BH + 2 * Bb),
    P.BT L Δ n u ((1 + CF) * R + BH + 2 * Bb), c, vβ, v, m, o, h1, hg1m, hg2m, hg1e, hg2e, hBw, hg1b, hBT,
    hosc, hint, hm, ho, henv, hlo, hmup, houp, hband, hid⟩

lemma γT_bounds (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) (b : Fin q) :
    0 ≤ P.γT γ b ∧ 2 * P.γT γ b ≤ d := by
  unfold γT
  split_ifs
  · exact ⟨le_rfl, by simp⟩
  · exact hγ b

end NlBetaFamily

end MLEJets.NlBeta
