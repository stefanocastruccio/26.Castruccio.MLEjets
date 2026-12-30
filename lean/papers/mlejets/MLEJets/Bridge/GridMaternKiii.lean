import MLEJets.Bridge.GridMaternKiiiPrep
import MLEJets.Bridge.CumulantExp
import MLEJets.Bridge.GridCentNearSymb
/-!
# `ass:K`(iii) for the Matérn `(τ, β)` jet (`ex:globalmatern`, `1 ≤ d`)

Paper: `supp/part3.tex`, `ass:K`(iii), `ex:globalmatern` ("For (iii), on the near region `ℓ` is bounded, so
`(e^ℓ-1)² ≥ cℓ²`; and `ℓ(w/h) = (τᶜ-τᶜ₀) + (β-β₀){Λ̄(w) + O(·)}` ... as `1` and `Λ₀` are linearly independent,
`∫_{C_h}ℓ² ≥ ch^{-d}{(τᶜ-τᶜ₀)² + (β-β₀)²} - C ≥ c|Δ_h⁻¹(ϑᶜ-ϑᶜ₀)|² - C`").

With `x_q = a + |ω + 2πq/h|²` (`rhoH`), `S_b = ∑x_q^{-b}`, `ϑ = A_hv`, `δ = v - ϑᶜ₀`:
`f_{ϑ,h}/f_{ϑ₀,h} = e^ℓ`, `ℓ = (τ-τ₀) + log(S_β/S_{β₀})`, and the folded scores are `s_τ = 1`,
`s_β = ∑x^{-β₀}(-log x)/S_{β₀} + 2log(1/h)` (`centSym_nL`). The cumulant bound (`CumulantExp`) gives
`|ℓ - (δ_τ s_τ + δ_β s_β)| ≤ Kδ_β²` with `K` uniform over `C_h` and `h ≤ 1` (`rhoH_cum_bound`: a bounded weighted
second moment of the logs, `p_q ≤ (x_0/x_q)^{β₀}`, `x_q/x_0 ≳ |q|²`), and `|ℓ| ≤ M` on the near region.
Then `(e^ℓ-1)² ≥ e^{-2M}(ℓ_lin²/2 - K²δ_β⁴)`, `∫ℓ_lin² = (2/c_D)·uᵀ(ΔJΔ)u ≥ (2c/c_D)|u|²` (`nhG2`, `gram2_posDef`,
`P3_eig_of_tendsto`), and `|C_h|δ_β⁴ ≤ C|u|²/log²(1/h)` (`nhG_seq`, `J_ββ ≥ |C_h|/C`).

* **`ncentKiii`**: `centKiii (nL e) (nX0 τ₀ β₀) Θ h (centDelta Dd (nL e) (nX0 τ₀ β₀) h)` for every `Θ ⊆ nUb τ₀ β₀ T ε`
  with `d < 2(β₀-ε)`, `0 < hₙ ≤ 1`, `hₙ → 0`, `|D̄| > 0` (with `C₁ = 0`).

No `sorry`, no `axiom`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge MLEJets.Bridge.Cumulant

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-! ### Geometry of the folded frequencies on the cell -/

lemma norm_smul_le_pi_of_mem_cellH {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ω ∈ cellH d h) :
    ‖h • ω‖ ≤ π := by
  refine (pi_norm_le_iff_of_nonneg pi_pos.le).2 fun i => ?_
  have h1 : -π / h ≤ ω i := hω.1 i
  have h2 : ω i ≤ π / h := hω.2 i
  rw [div_le_iff₀ hh] at h1
  rw [le_div_iff₀ hh] at h2
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_comm h (ω i)]

/-- On `C_h`: `x_0 ≤ x_q`, `|ω|² ≤ dπ²/h²`, and `|ω+2πq/h|² ≥ (π|q|/h)²` for `q ≠ 0`. -/
lemma rhoH_cell {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ω ∈ cellH d h) :
    (∀ q, rhoH h ω 0 ≤ rhoH h ω q) ∧ rhoH h ω 0 ≤ h⁻¹ ^ 2 * (d * π ^ 2) ∧
      ∀ q, q ≠ 0 → h⁻¹ ^ 2 * (π * ‖intVec q‖) ^ 2 ≤ rhoH h ω q := by
  have hw := norm_smul_le_pi_of_mem_cellH hh hω
  have e : ∀ q, rhoH h ω q = h⁻¹ ^ 2 * rhoE (h • ω) q := fun q => by
    rw [← rhoH_inv_smul hh, inv_smul_smul₀ hh.ne']
  have hc : 0 ≤ h⁻¹ ^ 2 := by positivity
  refine ⟨fun q => ?_, ?_, fun q hq => ?_⟩
  · rw [e, e]; exact mul_le_mul_of_nonneg_left (rhoE_zero_le hw q) hc
  · rw [e]; exact mul_le_mul_of_nonneg_left (rhoE_zero_le_const hw) hc
  · rw [e]; exact mul_le_mul_of_nonneg_left (rhoE_ge hw hq) hc

lemma rhoH_nonneg (h : ℝ) (ω : Fin d → ℝ) (q : Fin d → ℤ) : 0 ≤ rhoH h ω q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `e^{-sY}(1+Y²) ≤ (1+4/σ²)e^{-(s-σ)Y}` for `Y ≥ 0`, `σ > 0`. -/
lemma exp_neg_mul_one_add_sq_le {s σ Y : ℝ} (hσ : 0 < σ) (hY : 0 ≤ Y) :
    Real.exp (-(s * Y)) * (1 + Y ^ 2) ≤ (1 + 4 / σ ^ 2) * Real.exp (-((s - σ) * Y)) := by
  have h1 : σ * Y / 2 + 1 ≤ Real.exp (σ * Y / 2) := Real.add_one_le_exp _
  have hY2 : Y ≤ 2 / σ * Real.exp (σ * Y / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; nlinarith
  have hsq : Real.exp (σ * Y / 2) ^ 2 = Real.exp (σ * Y) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hY3 : Y ^ 2 ≤ 4 / σ ^ 2 * Real.exp (σ * Y) := by
    have := pow_le_pow_left₀ hY hY2 2
    rw [mul_pow, hsq, div_pow] at this
    norm_num at this ⊢; linarith
  have h1' : 1 ≤ Real.exp (σ * Y) := Real.one_le_exp (by positivity)
  have h2 : 1 + Y ^ 2 ≤ (1 + 4 / σ ^ 2) * Real.exp (σ * Y) := by
    have : 0 ≤ 4 / σ ^ 2 := by positivity
    nlinarith
  have h3 : Real.exp (-(s * Y)) * Real.exp (σ * Y) = Real.exp (-((s - σ) * Y)) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-(s * Y)) * (1 + Y ^ 2) ≤ Real.exp (-(s * Y)) * ((1 + 4 / σ ^ 2) * Real.exp (σ * Y)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = (1 + 4 / σ ^ 2) * Real.exp (-((s - σ) * Y)) := by rw [← h3]; ring

/-- **The uniform weighted second moment of the logs** on `C_h`, `0 < h ≤ 1`: with `x_q = a + |ω+2πq/h|²`,
`∑_q (x_q/x_0)^{-s}(1 + log²(x_q/x_0)) ≤ K` for `2s > d`. -/
theorem rhoH_cum_bound {a s : ℝ} (ha : 0 < a) (hs : (d : ℝ) < 2 * s) :
    ∃ K, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ω ∈ cellH d h,
      Summable (fun q : Fin d → ℤ => Real.exp (-(s * Real.log ((a + rhoH h ω q) / (a + rhoH h ω 0)))) *
        (1 + Real.log ((a + rhoH h ω q) / (a + rhoH h ω 0)) ^ 2)) ∧
      ∑' q : Fin d → ℤ, Real.exp (-(s * Real.log ((a + rhoH h ω q) / (a + rhoH h ω 0)))) *
        (1 + Real.log ((a + rhoH h ω q) / (a + rhoH h ω 0)) ^ 2) ≤ K := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set σ := (2 * s - d) / 4 with hσdef
  have hσ : 0 < σ := by rw [hσdef]; linarith
  set s' := s - σ with hs'def
  have hs' : (d : ℝ) < 2 * s' := by rw [hs'def, hσdef]; linarith
  have hs'0 : 0 < s' := by linarith
  set A := a + d * π ^ 2 with hA
  have hA0 : 0 < A := by have := pi_pos; positivity
  set c := π ^ 2 / A with hc
  have hc0 : 0 < c := by have := pi_pos; positivity
  set C := 1 + 4 / σ ^ 2
  have hC : 0 ≤ C := by positivity
  have hS := summable_norm_intVec_rpow (d := d) hs'
  set T := ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(2 * s'))
  set G : (Fin d → ℤ) → ℝ := fun q => C * c ^ (-s') * ‖intVec q‖ ^ (-(2 * s')) + if q = 0 then 1 else 0
  have hG : Summable G := (hS.mul_left _).add (hasSum_ite_eq (0 : Fin d → ℤ) (1 : ℝ)).summable
  refine ⟨C * c ^ (-s') * T + 1, fun h hh hh1 ω hω => ?_⟩
  obtain ⟨hmin, h0le, hqge⟩ := rhoH_cell hh hω
  set x := fun q => a + rhoH h ω q with hx
  have hxp : ∀ q, 0 < x q := fun q => by have := rhoH_nonneg h ω q; simp only [x]; linarith
  set Y := fun q => Real.log (x q / x 0)
  have hY : ∀ q, 0 ≤ Y q := fun q =>
    Real.log_nonneg (by rw [le_div_iff₀ (hxp 0)]; simp only [x, one_mul]; linarith [hmin q])
  have hpt : ∀ q, Real.exp (-(s * Y q)) * (1 + Y q ^ 2) ≤ G q := by
    intro q
    have hb := exp_neg_mul_one_add_sq_le (s := s) hσ (hY q)
    have hT0 : 0 ≤ C * c ^ (-s') * ‖intVec q‖ ^ (-(2 * s')) := by positivity
    by_cases hq : q = 0
    · subst hq
      have hY0 : Y 0 = 0 := by
        show Real.log (x 0 / x 0) = 0
        rw [div_self (hxp 0).ne', Real.log_one]
      have hG0 : G 0 = C * c ^ (-s') * ‖intVec (0 : Fin d → ℤ)‖ ^ (-(2 * s')) + 1 := by
        simp only [G, ite_true]
      rw [hY0, hG0]
      have : Real.exp (-(s * 0)) * (1 + (0 : ℝ) ^ 2) = 1 := by simp
      rw [this]; linarith
    · have hG1 : G q = C * c ^ (-s') * ‖intVec q‖ ^ (-(2 * s')) := by
        simp only [G]; rw [ite_eq_right_iff.2 (fun h => absurd h hq), add_zero]
      rw [hG1]
      refine hb.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      -- `x_q/x_0 ≥ c|q|²`
      have hq1 := one_le_norm_intVec hq
      have hqpos : 0 < c * ‖intVec q‖ ^ 2 := by positivity
      have hratio : c * ‖intVec q‖ ^ 2 ≤ x q / x 0 := by
        rw [le_div_iff₀ (hxp 0)]
        have h1 := hqge q hq
        have hh2 : h ^ 2 ≤ 1 := by nlinarith
        have hih : 1 ≤ h⁻¹ ^ 2 := by rw [inv_pow]; exact one_le_inv₀ (by positivity) |>.2 hh2
        -- `c|q|²(a + h⁻²dπ²) ≤ h⁻²π²|q|² ≤ x_q`
        have hx0 : x 0 ≤ h⁻¹ ^ 2 * A := by
          simp only [x, hA]; nlinarith
        have : c * ‖intVec q‖ ^ 2 * (h⁻¹ ^ 2 * A) = h⁻¹ ^ 2 * (π * ‖intVec q‖) ^ 2 := by
          simp only [c]; field_simp
        have hxq : h⁻¹ ^ 2 * (π * ‖intVec q‖) ^ 2 ≤ x q := by
          simp only [x]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hx0 hqpos.le]
      have hlog : Real.log (c * ‖intVec q‖ ^ 2) ≤ Y q := Real.log_le_log hqpos hratio
      calc Real.exp (-((s - σ) * Y q)) ≤ Real.exp (-(s' * Real.log (c * ‖intVec q‖ ^ 2))) :=
            Real.exp_le_exp.2 (by rw [← hs'def]; nlinarith)
        _ = c ^ (-s') * ‖intVec q‖ ^ (-(2 * s')) := by
            rw [Real.log_mul hc0.ne' (by positivity), Real.log_pow, neg_mul_eq_neg_mul,
              mul_add, Real.exp_add, Real.rpow_def_of_pos hc0, Real.rpow_def_of_pos (by linarith)]
            congr 1 <;> congr 1 <;> push_cast <;> ring
  have hsum := Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.exp_pos _).le (by positivity)) hpt hG
  refine ⟨hsum, (hsum.tsum_le_tsum hpt hG).trans (le_of_eq ?_)⟩
  rw [Summable.tsum_add (hS.mul_left _) (hasSum_ite_eq (0 : Fin d → ℤ) (1 : ℝ)).summable, tsum_mul_left,
    tsum_ite_eq]

/-! ### The folded Matérn density and the ratio -/

lemma exp_nL_eq {e : P3Vec 1} (ha : 0 < e.ofLp 0) (x : Jet 0) (η : Fin d → ℝ) :
    Real.exp (nL (d := d) e x η) = Real.exp x.1 * (e.ofLp 0 + nsq η) ^ (-x.2.2) := by
  have hp : 0 < e.ofLp 0 + nsq η := by have := nsq_nonneg η; linarith
  rw [Real.rpow_def_of_pos hp, ← Real.exp_add]; unfold nL; ring_nf

lemma foldSum_exp_nL {e : P3Vec 1} (ha : 0 < e.ofLp 0) (h : ℝ) (x : Jet 0) (ω : Fin d → ℝ) :
    foldSum h (fun ξ => Real.exp (nL (d := d) e x ξ)) ω =
      Real.exp x.1 * ∑' q, (e.ofLp 0 + rhoH h ω q) ^ (-x.2.2) := by
  unfold foldSum
  simp_rw [exp_nL_eq ha, MaternInfoS.nsq_fold]
  rw [tsum_mul_left]

/-- `s_τ = 1`. -/
lemma centSym_nL_zero {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {h : ℝ} (hh : 0 < h)
    (ω : Fin d → ℝ) : centSym (nL (d := d) e) (nX0 τ₀ β₀) h 0 ω = 1 := by
  rw [centSym_nL ha hβ hh 0 ω]; simp [sSymb, emb]

/-- `s_β = ∑x^{-β₀}(-log x)/S_{β₀} + 2log(1/h)`. -/
lemma centSym_nL_one {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {h : ℝ} (hh : 0 < h)
    (ω : Fin d → ℝ) : centSym (nL (d := d) e) (nX0 τ₀ β₀) h 1 ω =
      (∑' q, (e.ofLp 0 + rhoH h ω q) ^ (-β₀) * (-Real.log (e.ofLp 0 + rhoH h ω q))) /
        (∑' q, (e.ofLp 0 + rhoH h ω q) ^ (-β₀)) + 2 * Real.log (1 / h) := by
  rw [centSym_nL ha hβ hh 1 ω]; simp [sSymb, emb]

/-- **Pointwise linearisation of the log spectral ratio** (`ex:globalmatern` (iii)): at `ω` with
`x_0 ≤ x_q` and weighted log-moment `≤ K` (exponent `s`), for `|β-β₀| ≤ β₀ - s`, the ratio is `e^ℓ` with
`|ℓ - (δ_τs_τ + δ_βs_β)| ≤ Kδ_β²` and `|ℓ - (τ-τ₀)| ≤ |δ_β|(|log x_0| + K) + Kδ_β²`. -/
theorem kiii_pointwise {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ s K : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    (hs : 0 ≤ s) {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hmin : ∀ q, rhoH h ω 0 ≤ rhoH h ω q)
    (hF : Summable (fun q : Fin d → ℤ =>
      Real.exp (-(s * Real.log ((e.ofLp 0 + rhoH h ω q) / (e.ofLp 0 + rhoH h ω 0)))) *
        (1 + Real.log ((e.ofLp 0 + rhoH h ω q) / (e.ofLp 0 + rhoH h ω 0)) ^ 2)))
    (hK : ∑' q : Fin d → ℤ, Real.exp (-(s * Real.log ((e.ofLp 0 + rhoH h ω q) / (e.ofLp 0 + rhoH h ω 0)))) *
        (1 + Real.log ((e.ofLp 0 + rhoH h ω q) / (e.ofLp 0 + rhoH h ω 0)) ^ 2) ≤ K)
    (v : P3Vec (0 + 2)) (hδ : |v 1 - β₀| ≤ β₀ - s) :
    ∃ ℓ : ℝ, foldSum h (fun ξ => Real.exp (nL (d := d) e (cent β₀ h v) ξ)) ω /
        foldSum h (fun ξ => Real.exp (nL (d := d) e (nX0 τ₀ β₀) ξ)) ω = Real.exp ℓ ∧
      |ℓ - ((v 0 - τ₀) * centSym (nL (d := d) e) (nX0 τ₀ β₀) h 0 ω +
        (v 1 - β₀) * centSym (nL (d := d) e) (nX0 τ₀ β₀) h 1 ω)| ≤ (v 1 - β₀) ^ 2 * K ∧
      |ℓ - ((cent β₀ h v).1 - τ₀)| ≤
        |v 1 - β₀| * (|Real.log (e.ofLp 0 + rhoH h ω 0)| + K) + (v 1 - β₀) ^ 2 * K := by
  set a := e.ofLp 0
  set x := fun q => a + rhoH h ω q with hxdef
  have hxp : ∀ q, 0 < x q := fun q => by have := rhoH_nonneg h ω q; simp only [x]; linarith
  have hmin' : ∀ q, x 0 ≤ x q := fun q => by simp only [x]; linarith [hmin q]
  set δ := v 1 - β₀ with hδdef
  obtain ⟨s1, s2, s3, hS0, hm, hD⟩ := rpow_cumulant_bound (x := x) hxp hmin' (b := β₀) (δ := δ) hs hδ hF hK
  have hb : β₀ + δ = v 1 := by rw [hδdef]; ring
  rw [hb] at s2 hD
  set Sb := ∑' q, x q ^ (-v 1)
  set S0 := ∑' q, x q ^ (-β₀)
  set m := (∑' q, x q ^ (-β₀) * (-Real.log (x q))) / S0
  have hSb : 0 < Sb := s2.tsum_pos (fun q => Real.rpow_nonneg (hxp q).le _) 0 (Real.rpow_pos_of_pos (hxp 0) _)
  have hβv : (cent β₀ h v).2.2 = v 1 := rfl
  have hτv : (cent β₀ h v).1 = v 0 + 2 * δ * Real.log (1 / h) := rfl
  refine ⟨((cent β₀ h v).1 - τ₀) + Real.log (Sb / S0), ?_, ?_, ?_⟩
  · rw [foldSum_exp_nL ha, foldSum_exp_nL ha, hβv]
    show Real.exp (cent β₀ h v).1 * Sb / (Real.exp τ₀ * S0) = _
    rw [Real.exp_add, Real.exp_log (div_pos hSb hS0), Real.exp_sub]
    field_simp
  · rw [centSym_nL_zero ha hβ hh, centSym_nL_one ha hβ hh, hτv]
    have e1 : v 0 + 2 * δ * Real.log (1 / h) - τ₀ + Real.log (Sb / S0) -
        ((v 0 - τ₀) * 1 + δ * (m + 2 * Real.log (1 / h))) = Real.log (Sb / S0) - δ * m := by ring
    rw [e1]; exact hD
  · rw [add_sub_cancel_left]
    have hm' : |m| ≤ |Real.log (x 0)| + K := by
      have := abs_sub_abs_le_abs_sub m (-Real.log (x 0))
      rw [sub_neg_eq_add, abs_neg] at this; linarith
    have h1 : |Real.log (Sb / S0)| ≤ |δ * m| + δ ^ 2 * K := by
      have := abs_sub_abs_le_abs_sub (Real.log (Sb / S0)) (δ * m); linarith
    rw [abs_mul] at h1
    have h2 : |δ| * |m| ≤ |δ| * (|Real.log (x 0)| + K) := mul_le_mul_of_nonneg_left hm' (abs_nonneg _)
    linarith

/-! ### `ass:K`(iii) -/

lemma measurable_exp_nL (e : P3Vec 1) (x : Jet 0) : Measurable fun ξ : Fin d → ℝ => Real.exp (nL (d := d) e x ξ) := by
  unfold nL
  exact (measurable_const.sub (measurable_const.mul (Real.measurable_log.comp
    (measurable_const.add (contDiff_nsq (n := 0)).continuous.measurable)))).exp

/-- `|log x_0| ≤ |log a| + |log(a + dπ²)| + 2log(1/h)` on `C_h`, `0 < h ≤ 1`. -/
lemma abs_log_x0_le {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (hh1 : h ≤ 1) {ω : Fin d → ℝ} (hω : ω ∈ cellH d h) :
    |Real.log (a + rhoH h ω 0)| ≤ |Real.log a| + |Real.log (a + d * π ^ 2)| + 2 * Real.log (1 / h) := by
  obtain ⟨-, h0le, -⟩ := rhoH_cell hh hω
  have hr := rhoH_nonneg h ω 0
  have hx : 0 < a + rhoH h ω 0 := by linarith
  have hA : 0 < a + d * π ^ 2 := by have := pi_pos; positivity
  have hih : 1 ≤ h⁻¹ ^ 2 := by
    rw [inv_pow]; exact (one_le_inv₀ (by positivity)).2 (by nlinarith)
  have hup : a + rhoH h ω 0 ≤ h⁻¹ ^ 2 * (a + d * π ^ 2) := by nlinarith
  have hl1 : Real.log a ≤ Real.log (a + rhoH h ω 0) := Real.log_le_log ha (by linarith)
  have hl2 : Real.log (a + rhoH h ω 0) ≤ 2 * Real.log (1 / h) + Real.log (a + d * π ^ 2) := by
    have := Real.log_le_log hx hup
    rw [Real.log_mul (by positivity) hA.ne', Real.log_pow, Real.log_inv] at this
    rw [one_div, Real.log_inv]; push_cast at this; linarith
  have hL : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hh |>.2 hh1)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log (a + d * π ^ 2))]
  · linarith [le_abs_self (Real.log (a + d * π ^ 2)), abs_nonneg (Real.log a)]

/-- `uᵀ(ΔJΔ)u = δᵀJδ` for `u = Δ⁻¹δ`. -/
lemma qf_norm_toLp {q : ℕ} {Δ : Fin q → ℝ} (hΔ : ∀ b, Δ b ≠ 0) (J : Matrix (Fin q) (Fin q) ℝ) (δ : Fin q → ℝ) :
    P3qf (P3norm Δ J) (WithLp.toLp 2 fun b => δ b / Δ b) = ∑ a, ∑ b, δ a * δ b * J a b := by
  simp only [P3qf, dotProduct, Matrix.mulVec, P3norm_apply, WithLp.ofLp_toLp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have := hΔ a; have := hΔ b
  field_simp

/-- `e^{-2M}(l²/2 - B) ≤ (e^ℓ-1)² ≤ (e^M+1)²` for `|ℓ| ≤ M`, `(ℓ-l)² ≤ B`. -/
lemma kiii_sq_bounds {ℓ l B M : ℝ} (hℓ : |ℓ| ≤ M) (hd : (ℓ - l) ^ 2 ≤ B) :
    Real.exp (-(2 * M)) / 2 * l ^ 2 - Real.exp (-(2 * M)) * B * 1 ≤ (Real.exp ℓ - 1) ^ 2 ∧
      (Real.exp ℓ - 1) ^ 2 ≤ (Real.exp M + 1) ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h1 := exp_sub_one_sq_ge hℓ
    have h2 : l ^ 2 / 2 - B ≤ ℓ ^ 2 := by nlinarith [sq_nonneg (ℓ + (ℓ - l))]
    have he := Real.exp_pos (-(2 * M))
    have h3 := mul_le_mul_of_nonneg_left h2 he.le
    nlinarith
  · have h1 : Real.exp ℓ ≤ Real.exp M := Real.exp_le_exp.2 ((le_abs_self ℓ).trans hℓ)
    have h2 := Real.exp_pos ℓ
    have h3 : 1 ≤ Real.exp M := Real.one_le_exp ((abs_nonneg ℓ).trans hℓ)
    nlinarith

set_option maxHeartbeats 800000 in
/-- **`ass:K`(iii) for the Matérn `(τ, β)` jet** (`ex:globalmatern` (iii)), `1 ≤ d`, on every `Θ ⊆ U_b`
(`d < 2(β₀-ε)`), along any `0 < hₙ ≤ 1`, `hₙ → 0`, with the norming `Δ_h = diag(J_h)^{-1/2}`; `C₁ = 0`. -/
theorem ncentKiii (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ T ε : ℝ} (hε : 0 < ε)
    (hεβ : (d : ℝ) < 2 * (β₀ - ε)) {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {Θ : Set (Jet 0)} (hΘU : Θ ⊆ nUb τ₀ β₀ T ε) :
    centKiii (nL (d := d) e) (nX0 τ₀ β₀) Θ h (centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h) := by
  intro C0 hC0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set a := e.ofLp 0 with hadef
  set s := β₀ - ε with hsdef
  have hs0 : 0 ≤ s := by linarith
  have hβ : (d : ℝ) < 2 * β₀ := by linarith
  obtain ⟨K, hKb⟩ := rhoH_cum_bound (d := d) ha hεβ
  have hK0 : 0 ≤ K := by
    have h0 : (0 : Fin d → ℝ) ∈ cellH d 1 :=
      ⟨fun i => by simp; positivity, fun i => by simp; positivity⟩
    obtain ⟨hs1, hs2⟩ := hKb 1 one_pos le_rfl 0 h0
    exact (tsum_nonneg fun q => mul_nonneg (Real.exp_pos _).le (by positivity)).trans hs2
  set V := (volume (closure Dd)).toReal with hV
  set cD := V / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := by have := pi_pos; positivity
  obtain ⟨c, Cu, hc, hev⟩ := P3_eig_of_tendsto (nhG2 hd ha (τ₀ := τ₀) hβ hDd0 hh htend) (gram2_posDef hd hβ)
  obtain ⟨Cg, hCg⟩ := nhG_seq hd ha (τ₀ := τ₀) hβ hDd0 hh hh1 htend
  obtain ⟨Kb, hKb0, hbd⟩ := centSym_bounds (nassE (τ₀ := τ₀) ha hβ) (nassF ha τ₀ β₀) (nU_isOpen β₀)
    (nX0_mem τ₀ β₀) (nL_logScale e)
  set Lc := |Real.log a| + |Real.log (a + d * π ^ 2)| with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  set M := T + C0 * (Lc + K) + 2 * C0 + C0 ^ 2 * K with hM
  set X := 2 * cD * C0 ^ 2 * K ^ 2 * |Cg| / c with hX
  have hX0 : 0 ≤ X := by positivity
  have hL := tendsto_log_inv_atTop hh htend
  refine ⟨Real.exp (-(2 * M)) * c / (2 * cD), 0, by positivity, ?_⟩
  filter_upwards [hev, hL.eventually_ge_atTop (1 + X)] with n hn hLn
  intro v hvΘ hvβ
  set hn' := h n
  have hhn := hh n
  have hhn1 := hh1 n
  set L := Real.log (1 / hn') with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  -- the symbols and their integrability
  set S : ℕ → Fin (0 + 2) → (Fin d → ℝ) → ℝ := fun n a => centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a with hS
  have hGm : MeasurableSet (gridCube (d := d) hn' 0) := by
    rw [MaternInfoS.gridCube_zero_eq_cellH]; exact measurableSet_Icc
  have hmem : ∀ b, MemLp (S n b) 2 (volume.restrict (gridCube (d := d) hn' 0)) := fun b => by
    have hm : Measurable (S n b) := measurable_centSym (nassF ha τ₀ β₀) (nU_isOpen β₀) (nX0_mem τ₀ β₀) hn' b
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine Integrable.mono' (integrableOn_gridCube (((continuous_centEnv (d := d) (p := 0)
      (γ := γ0) hhn b).pow 2).const_mul (Kb ^ 2)) _ _) (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show S n b ω ^ 2 ≤ Kb ^ 2 * centEnv γ0 (h n) b ω ^ 2
    rw [← mul_pow]
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg (mul_nonneg hKb0 (centEnv_nonneg _ _ _))]
      exact (hbd hn' hhn hhn1 b ω).1)
  -- the displacement
  have hvU := hΘU hvΘ
  obtain ⟨⟨hτlo, hτhi⟩, -, hβlo, hβhi⟩ := hvU
  set δ := v 1 - β₀ with hδdef
  have hδβ : (cent (nX0 τ₀ β₀).2.2 hn' v).2.2 = v 1 := rfl
  have hβlo' : β₀ - ε < v 1 := hβlo
  have hβhi' : v 1 < β₀ + ε := hβhi
  have hδε : |δ| ≤ β₀ - s := by
    rw [abs_le]; constructor <;> linarith
  have hδL : |δ| ≤ C0 / L := hvβ
  have hδC : |δ| ≤ C0 := hδL.trans (div_le_self (by linarith) hL1)
  have hδLm : |δ| * L ≤ C0 := by rwa [le_div_iff₀ hL0] at hδL
  have hτlo' : τ₀ - T < (cent β₀ hn' v).1 := hτlo
  have hτhi' : (cent β₀ hn' v).1 < τ₀ + T := hτhi
  have hτ : |(cent β₀ hn' v).1 - τ₀| ≤ T := by
    rw [abs_le]; constructor <;> linarith
  -- pointwise bounds
  set lin : (Fin d → ℝ) → ℝ := fun ω => (v 0 - τ₀) * S n 0 ω + δ * S n 1 ω with hlin
  set r : (Fin d → ℝ) → ℝ := fun ω => foldSum hn' (fun ξ => Real.exp (nL (d := d) e (cent β₀ hn' v) ξ)) ω /
    foldSum hn' (fun ξ => Real.exp (nL (d := d) e (nX0 τ₀ β₀) ξ)) ω with hr
  set B := (δ ^ 2 * K) ^ 2 with hB
  have hpt : ∀ ω ∈ gridCube (d := d) hn' 0,
      Real.exp (-(2 * M)) / 2 * lin ω ^ 2 - Real.exp (-(2 * M)) * B * 1 ≤ (r ω - 1) ^ 2 ∧
      (r ω - 1) ^ 2 ≤ (Real.exp M + 1) ^ 2 := by
    intro ω hω
    rw [MaternInfoS.gridCube_zero_eq_cellH] at hω
    obtain ⟨hmin, -, -⟩ := rhoH_cell hhn hω
    obtain ⟨hF, hK⟩ := hKb hn' hhn hhn1 ω hω
    obtain ⟨ℓ, hℓ, hlinℓ, hτℓ⟩ := kiii_pointwise (τ₀ := τ₀) ha hβ hs0 hhn hmin hF hK v hδε
    have hx0 := abs_log_x0_le ha hhn hhn1 hω
    have hℓM : |ℓ| ≤ M := by
      have h1 : |δ| * (|Real.log (a + rhoH hn' ω 0)| + K) ≤ C0 * (Lc + K) + 2 * C0 := by
        have : |δ| * (|Real.log (a + rhoH hn' ω 0)| + K) ≤ |δ| * (Lc + K) + 2 * (|δ| * L) := by
          have := mul_le_mul_of_nonneg_left hx0 (abs_nonneg δ); nlinarith
        have h2 : |δ| * (Lc + K) ≤ C0 * (Lc + K) := mul_le_mul_of_nonneg_right hδC (by positivity)
        linarith
      have h3 : δ ^ 2 * K ≤ C0 ^ 2 * K := by
        apply mul_le_mul_of_nonneg_right _ hK0
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδC 2
      have h4 := abs_sub_abs_le_abs_sub ℓ ((cent β₀ hn' v).1 - τ₀)
      rw [hM]; linarith
    have hrℓ : r ω = Real.exp ℓ := hℓ
    rw [hrℓ]
    exact kiii_sq_bounds hℓM (by rw [hB, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlinℓ 2)
  -- integrability
  have hlinmem : MemLp lin 2 (volume.restrict (gridCube (d := d) hn' 0)) :=
    ((hmem 0).const_mul (v 0 - τ₀)).add ((hmem 1).const_mul δ)
  have hlin2 : IntegrableOn (fun ω => lin ω ^ 2) (gridCube (d := d) hn' 0) := hlinmem.integrable_sq
  have hrmeas : Measurable r :=
    (measurable_foldSum (measurable_exp_nL e _) hn').div (measurable_foldSum (measurable_exp_nL e _) hn')
  have hrint : IntegrableOn (fun ω => (r ω - 1) ^ 2) (gridCube (d := d) hn' 0) := by
    refine Integrable.mono' (integrableOn_gridCube (continuous_const (y := (Real.exp M + 1) ^ 2)) _ _)
      ((hrmeas.sub_const 1).pow_const 2).aestronglyMeasurable (ae_restrict_of_forall_mem hGm fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (hpt ω hω).2
  have h1int : IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ)) (gridCube (d := d) hn' 0) :=
    integrableOn_gridCube continuous_const _ _
  have hfint : IntegrableOn (fun ω => Real.exp (-(2 * M)) / 2 * lin ω ^ 2 - Real.exp (-(2 * M)) * B * 1)
      (gridCube (d := d) hn' 0) := (hlin2.const_mul _).sub (h1int.const_mul _)
  have hmono := setIntegral_mono_on hfint hrint hGm fun ω hω => (hpt ω hω).1
  rw [integral_sub (hlin2.const_mul _) (h1int.const_mul _), integral_const_mul, integral_const_mul] at hmono
  set vol := ∫ _ in gridCube (d := d) hn' 0, (1 : ℝ) with hvol
  set I := ∫ ω in gridCube (d := d) hn' 0, lin ω ^ 2 with hI
  -- the quadratic form
  set Δn := fun b => centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n b with hΔn
  set J := fun b => cD / 2 * ∫ ω in gridCube (d := d) hn' 0, S n b ω * S n b ω with hJ
  have hJpos : ∀ b, 0 < J b := fun b =>
    mul_pos (by positivity) (integral_centSym_sq_pos_nL hd ha hβ hhn hhn1 b)
  have hΔJ : ∀ b, Δn b = J b ^ (-(1 : ℝ) / 2) := fun b => rfl
  have hΔpos : ∀ b, 0 < Δn b := fun b => by rw [hΔJ]; exact Real.rpow_pos_of_pos (hJpos b) _
  have hΔsq : ∀ b, Δn b ^ 2 * J b = 1 := fun b => by
    rw [hΔJ, ← Real.rpow_natCast, ← Real.rpow_mul (hJpos b).le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ (hJpos b).ne']
  set u : P3Vec (0 + 2) := WithLp.toLp 2 fun b => (v b - ofJet (nX0 τ₀ β₀) b) /
    centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n b with hu
  have hof0 : ofJet (nX0 τ₀ β₀) 0 = τ₀ := ofJet_tau _
  have hof1 : ofJet (nX0 τ₀ β₀) 1 = β₀ := ofJet_beta (nX0 τ₀ β₀)
  have hu0 : u 0 = (v 0 - τ₀) / Δn 0 := by simp [u, hof0, Δn]
  have hu1 : u 1 = δ / Δn 1 := by simp [u, hof1, Δn, δ]
  have hIS : I = p3SymSqS h S n (fun c => v c - ofJet (nX0 τ₀ β₀) c) := by
    simp only [I, p3SymSqS]
    refine congrArg _ (funext fun ω => ?_)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, lin, δ]
    rw [show ((ofJet (nX0 τ₀ β₀)).ofLp 0) = τ₀ from hof0, show ((ofJet (nX0 τ₀ β₀)).ofLp (Fin.succ 0)) = β₀ from hof1]
    rfl
  have hQ : P3qf (P3norm Δn (p3JmatS h S cD n)) u = cD / 2 * I := by
    rw [hu, qf_norm_toLp (fun b => (hΔpos b).ne'), hIS, p3SymSqS_expand hmem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [p3JmatS, Matrix.of_apply]; ring
  have hqf := (hn u).1
  rw [hQ] at hqf
  -- `|C_h|δ_β² ≤ |Cg|·|u|²`
  have hvolJ : vol ≤ Cg * J 1 := by
    refine le_trans ?_ (hCg n 1)
    refine setIntegral_mono_on h1int (integrableOn_gridCube ((continuous_centEnv (d := d) (p := 0)
      (γ := γ0) hhn 1).pow 2) _ _) hGm fun ω _ => ?_
    have h1 : 1 ≤ centEnv γ0 hn' 1 ω := by
      have := one_le_LambdaBar hn' (dualLattice (d := d) hn') ω
      rwa [← centEnv_beta (γ := γ0)] at this
    exact one_le_pow₀ h1
  have hu1sq : u 1 ^ 2 = δ ^ 2 * J 1 := by
    rw [hu1, div_pow, div_eq_iff (pow_ne_zero 2 (hΔpos 1).ne'), mul_assoc, mul_comm (J 1), hΔsq 1, mul_one]
  have hnorm : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (u 0)]
  have hvol0 : 0 ≤ vol := integral_nonneg fun _ => zero_le_one
  have hvolδ : vol * δ ^ 2 ≤ |Cg| * ‖u‖ ^ 2 := by
    have h1 : vol * δ ^ 2 ≤ Cg * J 1 * δ ^ 2 := mul_le_mul_of_nonneg_right hvolJ (sq_nonneg _)
    have h2 : Cg * J 1 * δ ^ 2 = Cg * u 1 ^ 2 := by rw [hu1sq]; ring
    have h3 : Cg * u 1 ^ 2 ≤ |Cg| * ‖u‖ ^ 2 :=
      mul_le_mul (le_abs_self _) hnorm (sq_nonneg _) (abs_nonneg _)
    linarith
  have hδ2 : δ ^ 2 ≤ (C0 / L) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδL 2
  have hBvol : B * vol ≤ (C0 / L) ^ 2 * K ^ 2 * (|Cg| * ‖u‖ ^ 2) := by
    have : B * vol = δ ^ 2 * K ^ 2 * (vol * δ ^ 2) := by rw [hB]; ring
    rw [this]
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    calc δ ^ 2 * K ^ 2 * (vol * δ ^ 2) ≤ (C0 / L) ^ 2 * K ^ 2 * (vol * δ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ2 hK2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hvolδ (by positivity)
  have hLX : X ≤ L ^ 2 := by nlinarith
  have hsmall : (C0 / L) ^ 2 * K ^ 2 * |Cg| ≤ c / (2 * cD) := by
    rw [div_pow, show C0 ^ 2 / L ^ 2 * K ^ 2 * |Cg| = (C0 ^ 2 * K ^ 2 * |Cg|) / L ^ 2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc C0 ^ 2 * K ^ 2 * |Cg| * (2 * cD) = c * X := by rw [hX]; field_simp
      _ ≤ c * L ^ 2 := mul_le_mul_of_nonneg_left hLX hc.le
  have hfin : B * vol ≤ c / (2 * cD) * ‖u‖ ^ 2 := by
    refine hBvol.trans ?_
    have := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u‖)
    linarith
  have hIlow : 2 * c / cD * ‖u‖ ^ 2 ≤ I := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcD]; nlinarith
  have he := Real.exp_pos (-(2 * M))
  show Real.exp (-(2 * M)) * c / (2 * cD) * ‖u‖ ^ 2 - 0 ≤ ∫ ω in gridCube (d := d) hn' 0, (r ω - 1) ^ 2
  refine le_trans ?_ hmono
  have e1 : Real.exp (-(2 * M)) / 2 * (2 * c / cD * ‖u‖ ^ 2) - Real.exp (-(2 * M)) * B * vol ≥
      Real.exp (-(2 * M)) * c / (2 * cD) * ‖u‖ ^ 2 := by
    have : Real.exp (-(2 * M)) / 2 * (2 * c / cD * ‖u‖ ^ 2) =
        Real.exp (-(2 * M)) * (c / cD * ‖u‖ ^ 2) := by ring
    rw [this, mul_assoc (Real.exp _) B]
    have h2 : Real.exp (-(2 * M)) * (B * vol) ≤ Real.exp (-(2 * M)) * (c / (2 * cD) * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hfin he.le
    have h3 : Real.exp (-(2 * M)) * c / (2 * cD) * ‖u‖ ^ 2 =
        Real.exp (-(2 * M)) * (c / cD * ‖u‖ ^ 2) - Real.exp (-(2 * M)) * (c / (2 * cD) * ‖u‖ ^ 2) := by
      field_simp; ring
    linarith
  have h4 : Real.exp (-(2 * M)) / 2 * (2 * c / cD * ‖u‖ ^ 2) ≤ Real.exp (-(2 * M)) / 2 * I :=
    mul_le_mul_of_nonneg_left hIlow (by positivity)
  linarith

end MLEJets.Bridge.MaternNuisD3
